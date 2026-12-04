import Lean
import LeanCondensedMatter
import Lean.Meta.Tactic.LibrarySearch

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
  resourceLimitedPhases : Array String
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
private def maxDiscoveryProbesPerTarget : Nat := 4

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

/-- Check whether a proof dependency discharges the target by direct specialization. -/
private def replacementCloses (source target : Candidate) : MetaM Bool :=
  withoutModifyingState do
    withTransparency .reducible do
      let targetConst ← mkConstWithFreshMVarLevels target.name
      let targetType ← inferType targetConst
      forallTelescopeReducing targetType fun locals targetResult => do
        let goal ← mkFreshExprSyntheticOpaqueMVar targetResult
        try
          let subgoals ← goal.mvarId!.applyConst source.name { allowSynthFailures := true }
          closeReplacementSubgoals subgoals locals
        catch _ =>
          return false

private def auditTarget
    (target : PreparedCandidate)
    (sources : Array PreparedCandidate) :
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
        (← replacementCloses source.candidate target.candidate) then
      replacements := replacements.push {
        name := source.candidate.name.toString
        moduleName := source.candidate.moduleName.toString
      }
  return (
    defEq.qsort fun left right => left < right,
    replacements.qsort fun left right => left.name < right.name)

private structure DiscoveryResult where
  matchCount : Nat := 0
  probes : Nat := 0
  equivalent : Array String := #[]
  replacements : Array ReplacementCandidate := #[]

/-- Verify the actual candidate orientation, including symmetry and Iff projections.
Check the instantiated proof, not just its leading theorem: instance synthesis may
otherwise select constants from outside the target module's import closure. -/
private def nativeCandidateCloses (root : Expr) (locals : Array Expr)
    (allowed : Name → Bool) (candidate : LibrarySearch.Candidate) : MetaM Bool :=
  withoutModifyingState do
    let ((goal, mctx), (name, modifier)) := candidate
    setMCtx mctx
    try
      let thm ← LibrarySearch.mkLibrarySearchLemma name modifier
      let subgoals ← goal.apply thm { allowSynthFailures := true }
      unless ← closeReplacementSubgoals subgoals locals do return false
      let proof ← instantiateMVars root
      return !proof.hasExprMVar && proof.foldConsts true (fun name ok => ok && allowed name)
    catch _ =>
      return false

/-- One native discrimination-tree query serves both project and Mathlib discovery.
Each category has an independent verification budget, so Mathlib cannot crowd out
project candidates. Direct proof dependencies are audited separately. -/
private def discoverReplacements (target : Candidate)
    (projectTheorems : NameMap PreparedCandidate) (upstream : NameSet)
    (dependencies mathlibDependencies : Array Name) :
    MetaM (DiscoveryResult × DiscoveryResult) :=
  withoutModifyingState do
    let env ← getEnv
    let allowed := fun name => (declarationModule? env name).any upstream.contains
    let excluded := (dependencies ++ mathlibDependencies).foldl
      (init := NameSet.empty.insert target.name) fun names name => names.insert name
    let targetConst ← mkConstWithFreshMVarLevels target.name
    forallTelescopeReducing (← inferType targetConst) fun locals result => do
      let root ← mkFreshExprSyntheticOpaqueMVar result
      let candidates ← LibrarySearch.librarySearchSymm LibrarySearch.libSearchFindDecls root.mvarId!
      let mut project : DiscoveryResult := {}
      let mut mathlib : DiscoveryResult := {}
      let mut found : NameSet := {}
      for candidate in candidates do
        let (name, _) := candidate.2
        if excluded.contains name || privateDeclarationName? name ||
            extensionTheoremName? name || env.isProjectionFn name || !allowed name then
          continue
        let isProject := (projectTheorems.find? name).isSome
        let some source := theoremCandidate? env name | continue
        unless isProject || mathlibModule? source.moduleName do continue
        let mut stats := if isProject then project else mathlib
        stats := { stats with matchCount := stats.matchCount + 1 }
        if stats.probes < maxDiscoveryProbesPerTarget && !found.contains name then
          stats := { stats with probes := stats.probes + 1 }
          if ← withTransparency .reducible <| nativeCandidateCloses root locals allowed candidate then
            found := found.insert name
            if ← statementDefEq source target then
              stats := { stats with equivalent := stats.equivalent.push name.toString }
            else
              stats := { stats with replacements := stats.replacements.push {
                name := name.toString, moduleName := source.moduleName.toString } }
        if isProject then
          project := stats
        else
          mathlib := stats
      return (project, mathlib)

/-- Each liftTermElabM starts a fresh Core heartbeat budget. Resource failures in
one phase must not abort the advisory catalog or hide unrelated exceptions. -/
private def boundedAudit (target : Name) (phase : String) (fallback : α)
    (action : MetaM α) : CommandElabM (α × Bool) := do
  try
    let result ← liftTermElabM <| liftMetaM action
    return (result, false)
  catch ex =>
    unless ex.isRuntime do throw ex
    let reason := if ex.isMaxHeartbeat then "heartbeat limit" else "recursion limit"
    logInfo m!"Replacement audit skipped {target} ({phase}): {reason}."
    return (fallback, true)

private def collectAuditEntries
    (prepared : Array PreparedCandidate) :
    CommandElabM (Array AuditEntry) := do
  let env ← getEnv
  let byName : NameMap PreparedCandidate :=
    prepared.foldl (init := {}) fun map candidate => map.insert candidate.candidate.name candidate
  let mut currentModule : Option Name := none
  let mut upstream : NameSet := {}
  let mut entries := #[]
  let mut discoveryMs := 0
  let mut dependencyMs := 0
  -- Group targets so only one module's transitive import closure is kept at a time.
  for target in prepared.qsort (fun a b =>
      a.candidate.moduleName.toString < b.candidate.moduleName.toString) do
    let discoveryStart ← IO.monoMsNow
    if currentModule != some target.candidate.moduleName then
      currentModule := some target.candidate.moduleName
      upstream := upstreamModules env target.candidate.moduleName
    let (dependencyNames, mathlibDependencyNames) := directTheoremDependencyNames
      env byName target.candidate.name target.candidate.theoremInfo.value
    let sources := dependencySources target dependencyNames fun name => byName.find? name
    let mathlibDependencySources := dependencySources target mathlibDependencyNames fun name =>
      (theoremCandidate? env name).map prepareCandidate
    let ((defEq, replacements), projectLimited) ←
      boundedAudit target.candidate.name "project dependencies" (#[], #[])
        (auditTarget target sources)
    let ((mathlibDefEq, mathlibReplacements), mathlibLimited) ←
      boundedAudit target.candidate.name "Mathlib dependencies" (#[], #[])
        (auditTarget target mathlibDependencySources)
    let dependencyEnd ← IO.monoMsNow
    dependencyMs := dependencyMs + (dependencyEnd - discoveryStart)
    let ((projectDiscovery, mathlibDiscovery), discoveryLimited) ←
      boundedAudit target.candidate.name "native discovery" ({}, {})
        (discoverReplacements target.candidate byName upstream dependencyNames mathlibDependencyNames)
    discoveryMs := discoveryMs + ((← IO.monoMsNow) - dependencyEnd)
    let resourceLimitedPhases :=
      (#[(projectLimited, "projectDependencies"), (mathlibLimited, "mathlibDependencies"),
         (discoveryLimited, "nativeDiscovery")]).filterMap fun (limited, phase) =>
        if limited then some phase else none
    entries := entries.push {
      target := target.candidate.name.toString
      moduleName := target.candidate.moduleName.toString
      proofDependencies := (dependencyNames.map Name.toString).qsort fun left right => left < right
      resourceLimitedPhases := resourceLimitedPhases
      probedCandidateCount := (if projectLimited then 0 else sources.size) + projectDiscovery.probes
      projectDiscoveryShapeMatches := projectDiscovery.matchCount
      projectDiscoveryProbedCandidateCount := projectDiscovery.probes
      definitionallyEquivalentTo := (defEq ++ projectDiscovery.equivalent).qsort (· < ·)
      replacementCandidates := (replacements ++ projectDiscovery.replacements).qsort
        (fun a b => a.name < b.name)
      mathlibProofDependencies :=
        (mathlibDependencyNames.map Name.toString).qsort fun left right => left < right
      mathlibProbedCandidateCount := (if mathlibLimited then 0 else mathlibDependencySources.size) +
        mathlibDiscovery.probes
      mathlibDiscoveryShapeMatches := mathlibDiscovery.matchCount
      mathlibDiscoveryProbedCandidateCount := mathlibDiscovery.probes
      mathlibDefinitionallyEquivalentTo := (mathlibDefEq ++ mathlibDiscovery.equivalent).qsort (· < ·)
      mathlibReplacementCandidates := (mathlibReplacements ++ mathlibDiscovery.replacements).qsort
        (fun a b => a.name < b.name)
    }
  logInfo m!"Replacement phases: proof dependencies {dependencyMs} ms; native discovery and verification {discoveryMs} ms."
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
    ("resourceLimitedPhases", .arr <| entry.resourceLimitedPhases.map Json.str),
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
  -- Initialize the shared imported-declaration tree once, outside any target's
  -- search budget. The raw Core heartbeat counter uses units of 1/1000 heartbeat.
  liftTermElabM <| liftMetaM <| mapCoreM (fun action =>
    withReader (fun ctx : Core.Context => { ctx with maxHeartbeats := 1000000000 }) action) do
    let _ ← LibrarySearch.libSearchFindDecls (mkConst ``True)
    pure ()
  let initialized ← IO.monoMsNow
  let entries ← collectAuditEntries prepared
  let analyzed ← IO.monoMsNow
  let limited := entries.filter fun entry => !entry.resourceLimitedPhases.isEmpty
  let limitedPhases := limited.foldl (init := 0) fun n entry => n + entry.resourceLimitedPhases.size
  logInfo m!"Replacement audit: {count} project candidates in {collected - start} ms; native index initialization {initialized - collected} ms; auditing {analyzed - initialized} ms; {limited.size} resource-limited targets ({limitedPhases} phases)."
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
  logInfo m!"Generated proof-guided replacement audit for {entries.size} declarations; using native library search; probed {totalProjectProbed} project pairs ({totalProjectDiscoveredProbed} newly discovered) and {totalMathlibProbed} Mathlib candidate pairs ({totalMathlibDiscoveredProbed} newly discovered); {defEqTargets.size} targets have definitionally equivalent project candidates; {replacementTargets.size} targets have verified project replacements ({replacementEdges} edges); {mathlibDefEqTargets.size} targets have definitionally equivalent Mathlib candidates; {mathlibReplacementTargets.size} targets have verified Mathlib replacements ({mathlibReplacementEdges} edges)"
end LeanCondensedMatter.TheoremReplacementAudit
