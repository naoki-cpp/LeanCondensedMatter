import Lean
import LeanCondensedMatter
import Lean.Meta.Tactic.Apply

open Lean Elab Command Meta

namespace LeanCondensedMatter.TheoremReplacementAudit

structure Candidate where
  name : Name
  moduleName : Name
  theoremInfo : TheoremVal

structure PreparedCandidate where
  candidate : Candidate
  binderCount : Nat
  resultHead : Option Name
  argumentHeads : Array (Option Name)

structure ReplacementCandidate where
  name : String
  moduleName : String

structure AuditEntry where
  target : String
  moduleName : String
  proofDependencies : Array String
  probedCandidateCount : Nat
  projectDiscoveryShapeMatches : Nat
  projectDiscoveryProbedCandidateCount : Nat
  definitionallyEquivalentTo : Array String
  replacementCandidates : Array ReplacementCandidate
  mathlibProofDependencies : Array String
  mathlibProbedCandidateCount : Nat
  mathlibDiscoveryShapeMatches : Nat
  mathlibDiscoveryProbedCandidateCount : Nat
  mathlibDefinitionallyEquivalentTo : Array String
  mathlibReplacementCandidates : Array ReplacementCandidate

private def maxReplacementCandidatesPerTarget : Nat := 4

/-- Bound the extra proof search for each target; proof dependencies remain unbounded. -/
private def maxDiscoveryProbesPerTarget : Nat := 3

private def projectModule? (moduleName : Name) : Bool :=
  moduleName.toString.startsWith "LeanCondensedMatter"

private def mathlibModule? (moduleName : Name) : Bool :=
  moduleName.toString.startsWith "Mathlib"

-- The header already stores imports in ModuleIdx order. Read that array
-- directly: moduleNames maps over every import and must not be reconstructed.
private def declarationModule? (env : Environment) (declName : Name) : Option Name := do
  let moduleIdx ← env.const2ModIdx.get? declName
  let imported ← env.header.modules[moduleIdx.toNat]?
  return imported.module

private def privateDeclarationName? (declName : Name) : Bool :=
  declName.toString.startsWith "_private."

private def containsSubstring (text pattern : String) : Bool :=
  (text.find? pattern).isSome

private def extensionTheoremName? (declName : Name) : Bool :=
  let name := declName.toString
  name.endsWith ".ext" || containsSubstring name ".ext_" || containsSubstring name "_ext_"

private def collectCandidates : CommandElabM (Array Candidate) := do
  let env ← getEnv
  env.constants.foldM (init := (#[] : Array Candidate)) fun acc declName info => do
    let .thmInfo theoremInfo := info | return acc
    let some moduleName := declarationModule? env declName | return acc
    unless projectModule? moduleName do return acc
    -- Match TheoremCatalog.collectInputs: theorem-valued structure projections are
    -- assumptions of their structure, not independently proved audit targets.
    if env.isProjectionFn declName then return acc
    unless (← findDeclarationRanges? declName).isSome do return acc
    return acc.push { name := declName, moduleName, theoremInfo }

/-- Classify direct theorem dependencies in one traversal of the proof.
`Expr.foldConsts` visits each constant name once, preserving first-visit order. -/
private def directTheoremDependencyNames
    (env : Environment) (projectTheorems : NameMap PreparedCandidate) (declName : Name)
    (value : Expr) : Array Name × Array Name :=
  value.foldConsts (#[], #[]) fun dependency acc =>
    let (project, mathlib) := acc
    if dependency == declName then acc
    else if (projectTheorems.find? dependency).isSome then
      (project.push dependency, mathlib)
    else
      match env.find? dependency, declarationModule? env dependency with
      | some (.thmInfo _), some moduleName =>
          if mathlibModule? moduleName then (project, mathlib.push dependency) else acc
      | _, _ => acc

private def theoremCandidate? (env : Environment) (declName : Name) : Option Candidate := do
  let some (.thmInfo theoremInfo) := env.find? declName | none
  let some moduleName := declarationModule? env declName | none
  return { name := declName, moduleName, theoremInfo }

/-- Peel the explicit theorem telescope without reduction. This is only a cheap search filter. -/
private partial def resultShape (binderCount : Nat) : Expr → Nat × Expr
  | .forallE _ _ body _ => resultShape (binderCount + 1) body
  | .mdata _ body => resultShape binderCount body
  | result => (binderCount, result)

private def prepareCandidate (candidate : Candidate) : PreparedCandidate :=
  let (binderCount, result) := resultShape 0 candidate.theoremInfo.type
  let arguments := result.getAppArgs
  {
    candidate
    binderCount
    resultHead := result.getAppFn.constName?
    argumentHeads := arguments.map fun argument => argument.getAppFn.constName?
  }



-- Structural keys avoid repeatedly rendering Lean names as strings.
private abbrev ExactKey := Option Name × Array (Option Name)
private abbrev CoarseKey := Name × Nat × Name

/-- Prioritize identical result sketches before relaxed structural matches. -/
private def discoveryExactKey (candidate : PreparedCandidate) : ExactKey :=
  (candidate.resultHead, candidate.argumentHeads)

private def discoveryCoarseKey (candidate : PreparedCandidate) : Option CoarseKey := do
  let head ← candidate.resultHead
  let first ← candidate.argumentHeads[0]?.getD none
  return (head, candidate.argumentHeads.size, first)

private structure DiscoveryIndex where
  exact : Std.HashMap ExactKey (Array PreparedCandidate) := {}
  coarse : Std.HashMap CoarseKey (Array PreparedCandidate) := {}
  indexedCount : Nat := 0

private def DiscoveryIndex.insert (index : DiscoveryIndex) (candidate : PreparedCandidate) :
    DiscoveryIndex := Id.run do
  if candidate.resultHead.isNone || !(candidate.argumentHeads.any Option.isSome) then return index
  let exactKey := discoveryExactKey candidate
  let exact := index.exact.insert exactKey
    ((index.exact.getD exactKey #[]).push candidate)
  let coarse := match discoveryCoarseKey candidate with
    | none => index.coarse
    | some key => index.coarse.insert key ((index.coarse.getD key #[]).push candidate)
  return { exact, coarse, indexedCount := index.indexedCount + 1 }

/-- Index all imported Mathlib theorems, not just the theorems named in project proofs.
The index is constructed once, instead of scanning every Mathlib theorem for every target. -/
private def collectMathlibDiscoveryIndex : CommandElabM DiscoveryIndex := do
  let env ← getEnv
  env.constants.foldM (init := ({} : DiscoveryIndex)) fun index name info => do
    let .thmInfo theoremInfo := info | return index
    let some moduleName := declarationModule? env name | return index
    unless mathlibModule? moduleName do return index
    if privateDeclarationName? name || extensionTheoremName? name ||
        env.isProjectionFn name then return index
    return index.insert (prepareCandidate { name, moduleName, theoremInfo })

/-- Only search modules already imported by the target, never its own module or a
downstream or unrelated module. Read the actual compiled import graph. -/
private def upstreamModules (env : Environment) (moduleName : Name) : NameSet := Id.run do
  let mut seen : NameSet := {}
  let mut pending := #[moduleName]
  while !pending.isEmpty do
    let some name := pending.back? | break
    pending := pending.pop
    if seen.contains name then continue
    seen := seen.insert name
    let some idx := env.getModuleIdx? name | continue
    let some data := env.header.moduleData[idx.toNat]? | continue
    for imp in data.imports do
      pending := pending.push imp.module
  return seen.erase moduleName

private def argumentHeadAgreement (source target : PreparedCandidate) : Nat := Id.run do
  let mut count := 0
  for i in [:min source.argumentHeads.size target.argumentHeads.size] do
    if let some head := source.argumentHeads[i]! then
      if target.argumentHeads[i]! == some head then
        count := count + 1
  return count

private def binderDistance (a b : Nat) : Nat :=
  if a ≤ b then b - a else a - b

private def discoveryBefore (target source₁ source₂ : PreparedCandidate) : Bool :=
  let agreement₁ := argumentHeadAgreement source₁ target
  let agreement₂ := argumentHeadAgreement source₂ target
  if agreement₁ != agreement₂ then agreement₁ > agreement₂
  else
    let distance₁ := binderDistance source₁.binderCount target.binderCount
    let distance₂ := binderDistance source₂.binderCount target.binderCount
    if distance₁ != distance₂ then distance₁ < distance₂
    else source₁.candidate.name.toString < source₂.candidate.name.toString

/-- Maintain only the highest-ranked candidates while scanning a bucket.
Avoid sorting and allocating every matching equation from Mathlib for each target. -/
private def selectBestDiscovered (target : PreparedCandidate)
    (directDependencies : NameSet) (candidates : Array PreparedCandidate)
    (limit : Nat) (accept : PreparedCandidate → Bool) : Array PreparedCandidate := Id.run do
  if limit == 0 then return #[]
  let before := discoveryBefore target
  let mut best : Array PreparedCandidate := #[]
  for candidate in candidates do
    if directDependencies.contains candidate.candidate.name || !accept candidate then
      continue
    -- The array is sorted and contains distinct theorem names. Once full,
    -- a candidate not ranked before its last element cannot enter the top k.
    if best.size == limit then
      let some last := best.back? | continue
      unless before candidate last do continue
      best := best.pop
    best := (best.push candidate).qsort before
  return best

-- Cache rankings only for identical result sketches and binder counts. The Boolean
-- distinguishes the exact bucket from the coarse bucket with exact matches removed.
private abbrev DiscoveryCache :=
  Std.HashMap (Bool × ExactKey × Nat) (Array PreparedCandidate)

/-- Cache the unexcluded top candidates, not a target-specific exclusion result.
If any needed prefix member is excluded, rescan with the actual exclusions.
Otherwise the prefix is exactly the result of the original bounded selection. -/
private def selectCachedDiscovered (cache : DiscoveryCache) (target : PreparedCandidate)
    (coarse : Bool) (excluded : NameSet) (candidates : Array PreparedCandidate)
    (limit : Nat) (accept eligible : PreparedCandidate → Bool) :
    Array PreparedCandidate × DiscoveryCache := Id.run do
  let key := (coarse, discoveryExactKey target, target.binderCount)
  let (ranked, cache) := match cache.get? key with
    | some ranked => (ranked, cache)
    | none =>
      let ranked := selectBestDiscovered target NameSet.empty candidates
        maxDiscoveryProbesPerTarget accept
      (ranked, cache.insert key ranked)
  let selected := ranked.extract 0 limit
  if selected.any (fun candidate => excluded.contains candidate.candidate.name ||
      !eligible candidate) then
    return (selectBestDiscovered target excluded candidates limit
      (fun candidate => accept candidate && eligible candidate), cache)
  return (selected, cache)

/-- Return the bounded, highest-ranked candidate set and the number of structural matches.
Exact fingerprints are preferred, and the broad fallback is only probed when slots remain.
Direct proof dependencies are excluded because they are probed separately below. -/
private def discoverCandidates (index : DiscoveryIndex) (cache : DiscoveryCache)
    (target : PreparedCandidate) (directDependencies : Array Name)
    (eligible : PreparedCandidate → Bool := fun _ => true) :
    Array PreparedCandidate × Nat × DiscoveryCache := Id.run do
  unless target.resultHead.isSome && target.argumentHeads.any Option.isSome do
    return (#[], 0, cache)
  let exactKey := discoveryExactKey target
  let exactCandidates := index.exact.getD exactKey #[]
  let coarseKey := discoveryCoarseKey target
  let coarseCandidates := match coarseKey with
    | none => #[]
    | some key => index.coarse.getD key #[]
  let shapeMatches := if coarseKey.isSome then coarseCandidates.size else exactCandidates.size
  let excluded := directDependencies.foldl (init := NameSet.empty) fun names name => names.insert name
  let (selectedExact, cache) := selectCachedDiscovered cache target false excluded exactCandidates
    maxDiscoveryProbesPerTarget (fun _ => true) eligible
  let slots := maxDiscoveryProbesPerTarget - selectedExact.size
  if slots == 0 then return (selectedExact, shapeMatches, cache)
  let (selectedCoarse, cache) := selectCachedDiscovered cache target true excluded coarseCandidates
    slots (fun candidate => discoveryExactKey candidate != exactKey) eligible
  return (selectedExact ++ selectedCoarse, shapeMatches, cache)

private def compatibleResultShape (source target : PreparedCandidate) : Bool :=
  source.resultHead == target.resultHead &&
    source.argumentHeads.size == target.argumentHeads.size

private def dependencySources (target : PreparedCandidate)
    (dependencies : Array Name) (lookup : Name → Option PreparedCandidate) :
    Array PreparedCandidate :=
  dependencies.filterMap fun name => do
    if privateDeclarationName? name || extensionTheoremName? name then none
    else
      let source ← lookup name
      if compatibleResultShape source target then some source else none

private def statementDefEq (left right : Candidate) : MetaM Bool :=
  withoutModifyingState do
    withTransparency .reducible do
      let leftConst ← mkConstWithFreshMVarLevels left.name
      let rightConst ← mkConstWithFreshMVarLevels right.name
      isDefEq (← inferType leftConst) (← inferType rightConst)

private def tryCloseGoalWithLocal (goal : MVarId) (locals : Array Expr) : MetaM Bool := do
  let target ← goal.getType'
  for localExpr in locals do
    let saved ← saveState
    if ← isDefEq (← inferType localExpr) target then
      goal.assign localExpr
      return true
    saved.restore
  return false

private def tryCloseGoalWithInstance (goal : MVarId) : MetaM Bool := do
  let target ← goal.getType'
  unless (← isClass? target).isSome do return false
  let saved ← saveState
  try
    let instanceExpr ← synthInstance target
    goal.assign instanceExpr
    return true
  catch _ =>
    saved.restore
    return false

private def closeReplacementSubgoals
    (goals : List MVarId) (locals : Array Expr) : MetaM Bool := do
  let rec loop (pending : List MVarId) : Nat → MetaM Bool
    | 0 => return false
    | fuel + 1 => do
        let pending ← pending.filterM fun goal => return !(← goal.isAssigned)
        if pending.isEmpty then return true
        let mut remaining := []
        let mut progress := false
        for goal in pending do
          if ← tryCloseGoalWithLocal goal locals then
            progress := true
          else if ← tryCloseGoalWithInstance goal then
            progress := true
          else
            remaining := goal :: remaining
        if !progress then return false
        loop remaining.reverse fuel
  loop goals (goals.length + 1)

/-- Check whether a source theorem discharges the target by direct specialization.
For upstream discovery, also check the generated proof's constant references: instance
synthesis in the audit's full environment must not introduce a downstream dependency. -/
private def replacementCloses (source target : Candidate)
    (allowed : Option (Name → Bool) := none) : MetaM Bool :=
  withoutModifyingState do
    withTransparency .reducible do
      let targetConst ← mkConstWithFreshMVarLevels target.name
      let targetType ← inferType targetConst
      forallTelescopeReducing targetType fun locals targetResult => do
        let goal ← mkFreshExprSyntheticOpaqueMVar targetResult
        try
          let subgoals ← goal.mvarId!.applyConst source.name { allowSynthFailures := true }
          unless ← closeReplacementSubgoals subgoals locals do return false
          let some allows := allowed | return true
          let proof ← instantiateMVars goal
          return !proof.hasExprMVar && proof.foldConsts true (fun name ok => ok && allows name)
        catch _ =>
          return false

private def auditTarget
    (target : PreparedCandidate)
    (sources : Array PreparedCandidate) (allowed : Option (Name → Bool) := none) :
    MetaM (Array String × Array ReplacementCandidate) := do
  let mut defEq := #[]
  let mut replacements := #[]
  for source in sources do
    let equivalent ←
      if source.binderCount == target.binderCount &&
          source.argumentHeads == target.argumentHeads then
        statementDefEq source.candidate target.candidate
      else
        pure false
    if equivalent then
      defEq := defEq.push source.candidate.name.toString
    else if replacements.size < maxReplacementCandidatesPerTarget &&
        (← replacementCloses source.candidate target.candidate allowed) then
      replacements := replacements.push {
        name := source.candidate.name.toString
        moduleName := source.candidate.moduleName.toString
      }
  return (
    defEq.qsort fun left right => left < right,
    replacements.qsort fun left right => left.name < right.name)

private def collectAuditEntries
    (prepared : Array PreparedCandidate) (mathlibIndex projectIndex : DiscoveryIndex) :
    CommandElabM (Array AuditEntry) := do
  let env ← getEnv
  let byName : NameMap PreparedCandidate :=
    prepared.foldl (init := {}) fun map candidate => map.insert candidate.candidate.name candidate
  let mut discoveryCache : DiscoveryCache := {}
  let mut projectCache : DiscoveryCache := {}
  let mut currentModule : Option Name := none
  let mut upstream : NameSet := {}
  let mut entries := #[]
  let mut discoveryMs := 0
  let mut verificationMs := 0
  -- Group targets so only one module's transitive import closure is kept at a time.
  for target in prepared.qsort (fun a b =>
      a.candidate.moduleName.toString < b.candidate.moduleName.toString) do
    let discoveryStart ← IO.monoMsNow
    if currentModule != some target.candidate.moduleName then
      currentModule := some target.candidate.moduleName
      upstream := upstreamModules env target.candidate.moduleName
    let imported := upstream
    let allowed := fun name => (declarationModule? env name).any imported.contains
    let (dependencyNames, mathlibDependencyNames) := directTheoremDependencyNames
      env byName target.candidate.name target.candidate.theoremInfo.value
    let sources := dependencySources target dependencyNames fun name => byName.find? name
    let mathlibDependencySources := dependencySources target mathlibDependencyNames fun name =>
      (theoremCandidate? env name).map prepareCandidate
    let (discovered, shapeMatches, updatedCache) :=
      discoverCandidates mathlibIndex discoveryCache target mathlibDependencyNames
    discoveryCache := updatedCache
    let (projectDiscovered, projectShapeMatches, updatedProjectCache) :=
      discoverCandidates projectIndex projectCache target dependencyNames
        (fun source => imported.contains source.candidate.moduleName)
    projectCache := updatedProjectCache
    let mathlibSources := mathlibDependencySources ++ discovered
    let verificationStart ← IO.monoMsNow
    discoveryMs := discoveryMs + (verificationStart - discoveryStart)
    let (defEq, replacements) ←
      if sources.isEmpty then
        pure (#[], #[])
      else
        liftTermElabM <| liftMetaM <| auditTarget target sources
    let (discoveredDefEq, discoveredReplacements) ←
      if projectDiscovered.isEmpty then
        pure (#[], #[])
      else
        liftTermElabM <| liftMetaM <| auditTarget target projectDiscovered (some allowed)
    let (mathlibDefEq, mathlibReplacements) ←
      if mathlibSources.isEmpty then
        pure (#[], #[])
      else
        liftTermElabM <| liftMetaM <| auditTarget target mathlibSources
    let verificationEnd ← IO.monoMsNow
    verificationMs := verificationMs + (verificationEnd - verificationStart)
    entries := entries.push {
      target := target.candidate.name.toString
      moduleName := target.candidate.moduleName.toString
      proofDependencies := (dependencyNames.map Name.toString).qsort fun left right => left < right
      probedCandidateCount := sources.size + projectDiscovered.size
      projectDiscoveryShapeMatches := projectShapeMatches
      projectDiscoveryProbedCandidateCount := projectDiscovered.size
      definitionallyEquivalentTo := (defEq ++ discoveredDefEq).qsort (· < ·)
      replacementCandidates := (replacements ++ discoveredReplacements).qsort
        (fun a b => a.name < b.name)
      mathlibProofDependencies :=
        (mathlibDependencyNames.map Name.toString).qsort fun left right => left < right
      mathlibProbedCandidateCount := mathlibSources.size
      mathlibDiscoveryShapeMatches := shapeMatches
      mathlibDiscoveryProbedCandidateCount := discovered.size
      mathlibDefinitionallyEquivalentTo := mathlibDefEq
      mathlibReplacementCandidates := mathlibReplacements
    }
  logInfo m!"Replacement phases: dependency and candidate selection {discoveryMs} ms; proof verification {verificationMs} ms."
  return entries.qsort fun left right => left.target < right.target

private def jsonReplacement (candidate : ReplacementCandidate) : Json :=
  .mkObj [
    ("name", .str candidate.name),
    ("module", .str candidate.moduleName)
  ]

private def jsonEntry (entry : AuditEntry) : Json :=
  .mkObj [
    ("target", .str entry.target),
    ("module", .str entry.moduleName),
    ("proofDependencies", .arr <| entry.proofDependencies.map Json.str),
    ("probedCandidateCount", .num entry.probedCandidateCount),
    ("projectDiscoveryShapeMatches", .num entry.projectDiscoveryShapeMatches),
    ("projectDiscoveryProbedCandidateCount", .num entry.projectDiscoveryProbedCandidateCount),
    ("definitionallyEquivalentTo", .arr <| entry.definitionallyEquivalentTo.map Json.str),
    ("replacementCandidates", .arr <| entry.replacementCandidates.map jsonReplacement),
    ("mathlibProofDependencies", .arr <| entry.mathlibProofDependencies.map Json.str),
    ("mathlibProbedCandidateCount", .num entry.mathlibProbedCandidateCount),
    ("mathlibDiscoveryShapeMatches", .num entry.mathlibDiscoveryShapeMatches),
    ("mathlibDiscoveryProbedCandidateCount", .num entry.mathlibDiscoveryProbedCandidateCount),
    ("mathlibDefinitionallyEquivalentTo",
      .arr <| entry.mathlibDefinitionallyEquivalentTo.map Json.str),
    ("mathlibReplacementCandidates",
      .arr <| entry.mathlibReplacementCandidates.map jsonReplacement)
  ]

private def json (entries : Array AuditEntry) : Json :=
  .arr <| entries.map jsonEntry

run_cmd do
  let start ← IO.monoMsNow
  let candidates ← collectCandidates
  let prepared := candidates.map prepareCandidate
  let count := prepared.size
  let collected ← IO.monoMsNow
  let mathlibIndex ← collectMathlibDiscoveryIndex
  let projectIndex := prepared.foldl (init := ({} : DiscoveryIndex)) fun index candidate =>
    if privateDeclarationName? candidate.candidate.name ||
        extensionTheoremName? candidate.candidate.name then index
    else index.insert candidate
  let indexed ← IO.monoMsNow
  let entries ← collectAuditEntries prepared mathlibIndex projectIndex
  let analyzed ← IO.monoMsNow
  logInfo m!"Replacement audit: {count} project candidates in {collected - start} ms; discovery indexes {indexed - collected} ms; probing {analyzed - indexed} ms."
  let totalProjectProbed := entries.foldl (init := 0) fun n e => n + e.probedCandidateCount
  let totalProjectDiscoveredProbed :=
    entries.foldl (init := 0) fun n e => n + e.projectDiscoveryProbedCandidateCount
  let totalMathlibProbed := entries.foldl (init := 0) fun n e => n + e.mathlibProbedCandidateCount
  let totalMathlibDiscoveredProbed :=
    entries.foldl (init := 0) fun n e => n + e.mathlibDiscoveryProbedCandidateCount
  let defEqTargets := entries.filter fun entry => !entry.definitionallyEquivalentTo.isEmpty
  let replacementTargets := entries.filter fun entry => !entry.replacementCandidates.isEmpty
  let replacementEdges := replacementTargets.foldl (init := 0) fun count entry =>
    count + entry.replacementCandidates.size
  let mathlibDefEqTargets :=
    entries.filter fun entry => !entry.mathlibDefinitionallyEquivalentTo.isEmpty
  let mathlibReplacementTargets :=
    entries.filter fun entry => !entry.mathlibReplacementCandidates.isEmpty
  let mathlibReplacementEdges := mathlibReplacementTargets.foldl (init := 0) fun count entry =>
    count + entry.mathlibReplacementCandidates.size
  let outputDir : System.FilePath := "docs" / "generated"
  liftIO <| IO.FS.createDirAll outputDir
  liftIO <| IO.FS.writeFile (outputDir / "theorem-replacements.json") (json entries).pretty
  logInfo m!"Generated proof-guided replacement audit for {entries.size} declarations; indexed {mathlibIndex.indexedCount} Mathlib and {projectIndex.indexedCount} project theorems; probed {totalProjectProbed} project pairs ({totalProjectDiscoveredProbed} newly discovered) and {totalMathlibProbed} Mathlib candidate pairs ({totalMathlibDiscoveredProbed} newly discovered); {defEqTargets.size} targets have definitionally equivalent project candidates; {replacementTargets.size} targets have verified project replacements ({replacementEdges} edges); {mathlibDefEqTargets.size} targets have definitionally equivalent Mathlib candidates; {mathlibReplacementTargets.size} targets have verified Mathlib replacements ({mathlibReplacementEdges} edges)"
end LeanCondensedMatter.TheoremReplacementAudit
