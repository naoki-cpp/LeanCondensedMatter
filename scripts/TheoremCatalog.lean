import Lean
import LeanCondensedMatter
import Lean.Util.CollectAxioms

open Lean Elab Command Meta

namespace LeanCondensedMatter.TheoremCatalog

structure AxiomProvenance where
  axioms : Array String
  standardAxioms : Array String
  projectAxioms : Array String
  externalAxioms : Array String
  sorryAxioms : Array String
  deriving ToJson

structure HypothesisProvenance where
  index : Nat
  name : String
  implicit : Bool
  usedByType : Bool
  usedByProof : Option Bool
  physicalAnnotation : Option String
  deriving ToJson

structure Candidate where
  name : Name
  moduleName : Name
  theoremInfo : TheoremVal

structure Entry where
  declName : Name
  name : String
  moduleName : String
  statement : String
  docString : Option String
  dependencies : Array String
  axiomProvenance : AxiomProvenance
  hypotheses : Array HypothesisProvenance
  simpLemma : Bool
  directWrapperOf : Option String
  directWrapperTargetModule : Option String
  crossModuleDirectWrapper : Bool

structure CatalogEntry where
  name : String
  moduleName : String
  statement : String
  docString : Option String
  dependencies : Array String
  dependents : Array String
  compiledConsumers : Array String
  compiledConsumerCount : Nat
  singleCompiledConsumer : Bool
  soleCompiledConsumerPrivate : Bool
  simpLemma : Bool
  terminal : Bool
  axiomProvenance : AxiomProvenance
  hypotheses : Array HypothesisProvenance
  directWrapperOf : Option String
  directWrapperTargetModule : Option String
  crossModuleDirectWrapper : Bool
  completedMention : Bool
  retainedMention : Bool
  retainedRationale : Option String
  retainedNeedsReview : Bool

private def projectModule? (moduleName : Name) : Bool :=
  moduleName.getRoot == `LeanCondensedMatter

-- The header already stores imports in ModuleIdx order. Read that array
-- directly: moduleNames maps over every import and must not be reconstructed.
private def declarationModule? (env : Environment) (declName : Name) : Option Name := do
  let moduleIdx ← env.const2ModIdx.get? declName
  let imported ← env.header.modules[moduleIdx.toNat]?
  return imported.module

private structure Inputs where
  candidates : Array Candidate := #[]
  theoremNames : NameSet := {}
  otherConsumers : Array (Name × Expr) := #[]
  sourceNames : Array String := #[]

/-- Collect source-backed audit inputs in one environment scan. Theorem-valued
projections are consumers, not independently proved audit targets. Completed
rows can also cite definitions; they count when resolving declaration names. -/
private def collectInputs : CommandElabM Inputs := do
  let env ← getEnv
  env.constants.foldM (init := ({} : Inputs)) fun acc declName info => do
    let some moduleName := declarationModule? env declName | return acc
    unless projectModule? moduleName do return acc
    let sourceBacked := (← findDeclarationRangesCore? declName).isSome
    unless sourceBacked || (← findDeclarationRanges? declName).isSome do return acc
    let acc := if sourceBacked then
      { acc with sourceNames := acc.sourceNames.push declName.toString } else acc
    match info with
    | .thmInfo theoremInfo =>
      if env.isProjectionFn declName then
        return { acc with otherConsumers := acc.otherConsumers.push (declName, theoremInfo.value) }
      else
        return { acc with candidates := acc.candidates.push { name := declName, moduleName, theoremInfo },
                          theoremNames := acc.theoremNames.insert declName }
    | .defnInfo v => return { acc with otherConsumers := acc.otherConsumers.push (declName, v.value) }
    | .opaqueInfo v => return { acc with otherConsumers := acc.otherConsumers.push (declName, v.value) }
    | _ => return acc

private def directProjectTheoremDependencyNames
    (projectTheorems : NameSet) (declName : Name) (value : Expr) : Array Name :=
  value.foldConsts #[] fun dependency dependencies =>
    if dependency != declName && projectTheorems.contains dependency &&
        !dependencies.contains dependency then
      dependencies.push dependency
    else
      dependencies

/-- Remove only packaging that preserves the direct-application shape. `let` bindings are not
substituted: a theorem that constructs proof terms internally should not be classified as a thin
specialization. -/
private partial def stripDirectWrapperPackaging : Expr → Expr
  | .lam _ _ body _ => stripDirectWrapperPackaging body
  | .mdata _ body => stripDirectWrapperPackaging body
  | value => value

private def privateDeclarationName? (declName : Name) : Bool :=
  declName.toString.startsWith "_private."

private def privateDeclarationString? (declName : String) : Bool :=
  declName.startsWith "_private."

private def simpLemma? (simpTheorems : SimpTheorems) (declName : Name) : Bool :=
  simpTheorems.isLemma (.decl declName true false) ||
    simpTheorems.isLemma (.decl declName true true) ||
    simpTheorems.isLemma (.decl declName false false) ||
    simpTheorems.isLemma (.decl declName false true)

/-- Restrict direct-wrapper candidates to applications assembled from variables, non-theorem
constants, projections, and other simple specialization arguments. A project theorem occurring in
an argument is evidence of substantive proof construction rather than bare specialization. -/
private partial def simpleSpecializationArg (projectTheorems : NameSet) : Expr → Bool
  | .bvar _ => true
  | .fvar _ => true
  | .sort _ => true
  | .const name _ => !projectTheorems.contains name
  | .lit _ => true
  | .app fn arg =>
      simpleSpecializationArg projectTheorems fn && simpleSpecializationArg projectTheorems arg
  | .proj _ _ value => simpleSpecializationArg projectTheorems value
  | .mdata _ value => simpleSpecializationArg projectTheorems value
  | _ => false

private def containsSubstring (text pattern : String) : Bool :=
  (text.find? pattern).isSome

/-- Extensionality lemmas are proof mechanisms, not evidence that the result is merely a
specialization of the extensionality theorem. -/
private def extensionTheoremString? (name : String) : Bool :=
  name.endsWith ".ext" || containsSubstring name ".ext_" || containsSubstring name "_ext_"

private def extensionTheoremName? (declName : Name) : Bool :=
  extensionTheoremString? declName.toString

private def directWrapperTarget?
    (projectTheorems : NameSet) (declName : Name) (value : Expr) : Option Name := do
  let body := stripDirectWrapperPackaging value
  let wrapped ← body.getAppFn.constName?
  if wrapped == declName || !projectTheorems.contains wrapped || privateDeclarationName? wrapped ||
      extensionTheoremName? wrapped then
    none
  else if body.getAppArgs.all (simpleSpecializationArg projectTheorems) then
    some wrapped
  else
    none

private def sortedNameStrings (names : Array Name) : Array String :=
  (names.map fun name => name.toString).qsort fun left right => left < right

private def standardAxiom? (name : Name) : Bool :=
  name == ``propext || name == ``Classical.choice || name == ``Quot.sound

/-- Keep global axioms separate from local theorem parameters. Classify project
axioms by their compiled owner module, not by declaration spelling or source ranges. -/
private def classifyAxioms (env : Environment) (axioms : Array Name) : AxiomProvenance := Id.run do
  let mut standard := #[]
  let mut project := #[]
  let mut external := #[]
  let mut sorryUses := #[]
  for axiomName in axioms do
    if standardAxiom? axiomName then
      standard := standard.push axiomName
    else if axiomName == ``sorryAx then
      sorryUses := sorryUses.push axiomName
    else if ((declarationModule? env axiomName).map projectModule?).getD false then
      project := project.push axiomName
    else
      external := external.push axiomName
  return ⟨sortedNameStrings axioms, sortedNameStrings standard, sortedNameStrings project,
    sortedNameStrings external, sortedNameStrings sorryUses⟩

/-- Read an explicit source annotation, never infer physics from a binder name or type. -/
private def physicalHypothesisAnnotations (docString : Option String) : Array (String × String) := Id.run do
  let mut result := #[]
  for line in (docString.getD "").splitOn "\n" do
    if let ["Physical hypothesis ", name, reason] := line.trimAscii.toString.splitOn "`" then
      if let some text := reason.dropPrefix? ": " then
        unless text.isEmpty do
          result := result.push (name, text.toString)
  return result

/-- Report syntactic occurrences, not logical necessity. As in the unused-hypotheses
audit, match leading binders by position; an eta-reduced proof tail is unknown. -/
private def collectHypotheses (info : TheoremVal) (annotations : Array (String × String)) :
    MetaM (Array HypothesisProvenance) :=
  forallTelescope info.type fun parameters conclusion =>
    lambdaTelescope info.value fun proofArgs proofBody => do
      let proofVars := (collectFVars {} proofBody).fvarSet
      let mut typeVars := collectFVars {} conclusion
      let mut hypotheses := #[]
      for offset in List.range parameters.size do
        let i := parameters.size - 1 - offset
        let parameter := parameters[i]!
        let decl ← parameter.fvarId!.getDecl
        if ← isProp decl.type then
          let name := decl.userName.toString
          let annotations := annotations.filter (fun (key, _) => key == name)
          hypotheses := hypotheses.push {
            index := i, name, implicit := decl.binderInfo != .default,
            usedByType := typeVars.fvarSet.contains parameter.fvarId!,
            usedByProof := proofArgs[i]?.map fun arg => proofVars.contains arg.fvarId!
            physicalAnnotation := if annotations.size == 1 then annotations[0]?.map Prod.snd else none
          }
        typeVars := collectFVars typeVars decl.type
      -- Do not attach an annotation to two shadowed binders with the same name.
      return hypotheses.reverse.map fun hypothesis =>
        if hypothesis.physicalAnnotation.isSome &&
            (hypotheses.filter (·.name == hypothesis.name)).size != 1 then
          { hypothesis with physicalAnnotation := none }
        else hypothesis

private def withAxiomProvenance (row : Json) (provenance : AxiomProvenance) : Json :=
  (toJson provenance).getObj?.toOption.getD {} |>.toList.foldl
    (fun row (key, value) => row.setObjVal! key value) row

private def addConsumer
    (consumers : NameMap (Array String)) (dependency : Name) (consumer : String) :
    NameMap (Array String) :=
  let existing := (consumers.find? dependency).getD #[]
  let updated := if existing.contains consumer then existing else existing.push consumer
  consumers.insert dependency updated

private def collectEntries
    (candidates : Array Candidate) (projectTheorems : NameSet) :
    CommandElabM (Array Entry × NameMap (Array String)) := do
  let env ← getEnv
  let simpTheorems := simpExtension.getState env
  let mut entries := #[]
  let mut theoremDependents : NameMap (Array String) := {}
  for candidate in candidates do
    let statement ← liftTermElabM do
      return (← ppExpr candidate.theoremInfo.type).pretty
    let docString ← liftIO <| findDocString? env candidate.name
    let dependencyNames := directProjectTheoremDependencyNames
      projectTheorems candidate.name candidate.theoremInfo.value
    let directWrapperTarget :=
      directWrapperTarget? projectTheorems candidate.name candidate.theoremInfo.value
    let directWrapperOf := directWrapperTarget.map fun name => name.toString
    let directWrapperTargetModule :=
      directWrapperTarget.bind fun name =>
        (declarationModule? env name).map fun moduleName => moduleName.toString
    let crossModuleDirectWrapper :=
      match directWrapperTargetModule with
      | some targetModule => targetModule != candidate.moduleName.toString
      | none => false
    for dependency in dependencyNames do
      theoremDependents := addConsumer theoremDependents dependency candidate.name.toString
    let collectedAxioms ← Lean.collectAxioms candidate.name
    let annotations := physicalHypothesisAnnotations docString
    let hypotheses ← liftTermElabM <| collectHypotheses candidate.theoremInfo annotations
    for (name, _) in annotations do
      unless hypotheses.any (fun hypothesis => hypothesis.name == name && hypothesis.physicalAnnotation.isSome) do
        logInfo m!"Unmatched physical hypothesis annotation: {candidate.name}.{name}"
    entries := entries.push {
      declName := candidate.name
      name := candidate.name.toString
      moduleName := candidate.moduleName.toString
      statement
      docString
      dependencies := sortedNameStrings dependencyNames
      axiomProvenance := classifyAxioms env collectedAxioms
      hypotheses
      simpLemma := simpLemma? simpTheorems candidate.name
      directWrapperOf
      directWrapperTargetModule
      crossModuleDirectWrapper
    }
  return (entries.qsort (fun left right => left.name < right.name), theoremDependents)

/-- Reuse the edges already collected from audited theorem proofs and extend
them with references from the remaining source-backed consumers. -/
private def collectCompiledConsumers
    (projectTheorems : NameSet) (theoremDependents : NameMap (Array String))
    (otherConsumers : Array (Name × Expr)) : NameMap (Array String) := Id.run do
  let mut consumers := theoremDependents
  for (declName, value) in otherConsumers do
    let dependencyNames := directProjectTheoremDependencyNames projectTheorems declName value
    for dependency in dependencyNames do
      consumers := addConsumer consumers dependency declName.toString
  return consumers

private def declarationBaseName (declName : String) : String :=
  (declName.splitOn ".").getLastD declName

/-- Only the declaration column of the completed table denotes a disposition. -/
private def completedDeclarationNames (text : String) : Array String := Id.run do
  let header := "| Target | Track | Lean declaration(s) | Source |"
  let rows := (text.splitOn "\n").dropWhile (· != header) |>.drop 2
  let mut result := #[]
  for row in rows.takeWhile (·.startsWith "|") do
    if let ["", _, _, decls, _, ""] := row.splitOn "|" then
      for field in decls.splitOn "," do
        if let ["", name, ""] := field.trimAscii.toString.splitOn "`" then
          result := result.push name
  return result

/-- Keep the reviewed prose, including wrapped paragraphs, attached only to the
leading declaration token; backticked names inside the prose are not dispositions. -/
private def retainedDeclarationNotes (text : String) : Array (String × String) := Id.run do
  let rows := (text.splitOn "\n").dropWhile (· != "## Retained declarations") |>.drop 1
  let mut notes := #[]
  let mut pending : Option (String × String) := none
  for row in rows.takeWhile (!·.startsWith "## ") do
    if let "- " :: name :: rest :: tail := row.splitOn "`" then
      if let some note := pending then notes := notes.push note
      pending := some (name, String.intercalate "`" (rest :: tail))
    else if row.startsWith "  " && !row.trimAscii.isEmpty then
      if let some (name, note) := pending then
        pending := some (name, note ++ " " ++ row.trimAscii.toString)
    else if !row.trimAscii.isEmpty then
      if let some note := pending then notes := notes.push note
      pending := none
  if let some note := pending then notes := notes.push note
  return notes.map fun (name, note) => (name, (note.trimAscii.toString.dropPrefix "—").trimAscii.toString)

private structure NameIndex where
  fullNames : Std.HashSet String := {}
  byBase : Std.HashMap String (Array String) := {}

private def nameIndex (names : Array String) : NameIndex :=
  names.foldl (init := {}) fun idx name =>
    let base := declarationBaseName name
    { fullNames := idx.fullNames.insert name,
      byBase := idx.byBase.insert base ((idx.byBase[base]?).getD #[] |>.push name) }

private structure Dispositions where
  names : Std.HashSet String := {}
  resolvedTokens : Std.HashMap String String := {}
  diagnostics : Array String := #[]

/-- Qualified misses are never reinterpreted as a different namespace. Candidates
are suggestions, not selections. An exact root-level name beats a basename. -/
private def resolveDispositions (idx : NameIndex) (tokens : Array String)
    (eligible : String → Bool := fun _ => true) : Dispositions := Id.run do
  let mut result : Dispositions := {}
  for token in tokens.toList.mergeSort.eraseDups do
    let candidates := ((idx.byBase[declarationBaseName token]?).getD #[]).qsort (· < ·)
    let resolved := if idx.fullNames.contains token then some token else
      if token == declarationBaseName token && candidates.size == 1 then candidates[0]? else none
    match resolved with
    | some name =>
      if eligible name then
        result := { result with
          names := result.names.insert name
          resolvedTokens := result.resolvedTokens.insert token name }
        continue
    | none => pure ()
    let status := if resolved.isSome then "outside theorem audit" else
      if token == declarationBaseName token && candidates.size > 1 then "ambiguous" else "missing"
    let display := if candidates.isEmpty then "none" else
      String.intercalate ", " <| candidates.toList.map fun name => s!"`{name}`"
    let message := s!"- `{token}` — {status}; candidates: {display}\n"
    result := { result with diagnostics := result.diagnostics.push message }
  return result

/-- Attach rationale only through the same accepted name resolution. Duplicated
spellings of a declaration must not silently pick one of several rationales. -/
private def resolvedRationales (retained : Dispositions) (notes : Array (String × String)) :
    Std.HashMap String String := Id.run do
  let mut byName : Std.HashMap String String := {}
  let mut seen : Std.HashSet String := {}
  for (token, note) in notes do
    if let some name := retained.resolvedTokens[token]? then
      if seen.contains name then
        byName := byName.erase name
      else unless note.isEmpty do
        byName := byName.insert name note
      seen := seen.insert name
  return byName

private def sortedConsumers
    (consumers : NameMap (Array String)) (declName : Name) : Array String :=
  ((consumers.find? declName).getD #[]).qsort fun left right => left < right

private def annotateEntries
    (entries : Array Entry)
    (theoremDependents compiledConsumers : NameMap (Array String))
    (completed retained : Dispositions) (retainedRationales : Std.HashMap String String) :
    Array CatalogEntry :=
  entries.map fun entry =>
    let dependents := sortedConsumers theoremDependents entry.declName
    let compiledConsumers := sortedConsumers compiledConsumers entry.declName
    let compiledConsumerCount := compiledConsumers.size
    let singleCompiledConsumer := compiledConsumerCount == 1
    let soleCompiledConsumerPrivate :=
      match compiledConsumers.toList with
      | [consumer] => privateDeclarationString? consumer
      | _ => false
    let terminal := dependents.isEmpty
    let retainedMention := retained.names.contains entry.name
    let retainedNeedsReview :=
      retainedMention && (terminal || compiledConsumers.isEmpty || singleCompiledConsumer ||
        entry.directWrapperOf.isSome)
    {
      name := entry.name
      moduleName := entry.moduleName
      statement := entry.statement
      docString := entry.docString
      dependencies := entry.dependencies
      dependents
      compiledConsumers
      compiledConsumerCount
      singleCompiledConsumer
      soleCompiledConsumerPrivate
      simpLemma := entry.simpLemma
      terminal
      axiomProvenance := entry.axiomProvenance
      hypotheses := entry.hypotheses
      directWrapperOf := entry.directWrapperOf
      directWrapperTargetModule := entry.directWrapperTargetModule
      crossModuleDirectWrapper := entry.crossModuleDirectWrapper
      completedMention := terminal && completed.names.contains entry.name
      retainedMention
      retainedRationale := retainedRationales[entry.name]?
      retainedNeedsReview
    }

private def dependencyEdgeCount (entries : Array CatalogEntry) : Nat :=
  entries.foldl (init := 0) fun count entry => count + entry.dependencies.size

private def terminalEntries (entries : Array CatalogEntry) : Array CatalogEntry :=
  entries.filter fun entry => entry.terminal

private def singleCompiledConsumerEntries (entries : Array CatalogEntry) : Array CatalogEntry :=
  entries.filter fun entry => entry.singleCompiledConsumer

private def privateSingleConsumerReviewEntries (entries : Array CatalogEntry) : Array CatalogEntry :=
  entries.filter fun entry =>
    !extensionTheoremString? entry.name && !entry.retainedMention && !entry.simpLemma &&
      !privateDeclarationString? entry.name &&
      entry.soleCompiledConsumerPrivate

private def directWrapperEntries (entries : Array CatalogEntry) : Array CatalogEntry :=
  entries.filter fun entry => entry.directWrapperOf.isSome

private def soleCompiledConsumer? (entry : CatalogEntry) : Option String :=
  match entry.compiledConsumers.toList with
  | [consumer] => some consumer
  | _ => none

private def catalogEntry? (entries : Array CatalogEntry) (name : String) : Option CatalogEntry :=
  let rec search (lower upper : Nat) : Nat → Option CatalogEntry
    | 0 => none
    | fuel + 1 =>
        if lower < upper then
          let middle := (lower + upper) / 2
          if hmiddle : middle < entries.size then
            let entry := entries[middle]
            if entry.name == name then
              some entry
            else if entry.name < name then
              search (middle + 1) upper fuel
            else
              search lower middle fuel
          else
            none
        else
          none
  search 0 entries.size entries.size

private def retainedStructuralAuditSignal (entry : CatalogEntry) : Bool :=
  entry.terminal || entry.compiledConsumers.isEmpty || entry.singleCompiledConsumer ||
    entry.directWrapperOf.isSome

private def retainedWithoutCurrentAuditSignal
    (entries : Array CatalogEntry) : Array CatalogEntry :=
  entries.filter fun entry =>
    entry.retainedMention && !retainedStructuralAuditSignal entry

private def sortedStringContains (names : Array String) (target : String) : Bool :=
  let rec search (lower upper : Nat) : Nat → Bool
    | 0 => false
    | fuel + 1 =>
        if lower < upper then
          let middle := (lower + upper) / 2
          if hmiddle : middle < names.size then
            let current := names[middle]
            if current == target then
              true
            else if current < target then
              search (middle + 1) upper fuel
            else
              search lower middle fuel
          else
            false
        else
          false
  search 0 names.size names.size

private def singleConsumerTheoremTargets (entries : Array CatalogEntry) : Array String :=
  let targets := entries.foldl (init := (#[] : Array String)) fun targets entry =>
    match soleCompiledConsumer? entry with
    | some consumer =>
        if entry.dependents.contains consumer then targets.push consumer else targets
    | none => targets
  targets.qsort fun left right => left < right

private def followSingleConsumerChain
    (entries : Array CatalogEntry) (start : String) : Array String :=
  let rec loop (current : String) (chain : Array String) : Nat → Array String
    | 0 => chain
    | fuel + 1 =>
        match catalogEntry? entries current with
        | none => chain
        | some entry =>
            match soleCompiledConsumer? entry with
            | none => chain
            | some consumer =>
                if chain.contains consumer then
                  chain
                else
                  let nextChain := chain.push consumer
                  match catalogEntry? entries consumer with
                  | none => nextChain
                  | some _ => loop consumer nextChain fuel
  loop start #[start] entries.size

private def singleConsumerChainForEntry
    (entries : Array CatalogEntry) (singleConsumerTheoremTargets : Array String)
    (entry : CatalogEntry) : Array String :=
  match soleCompiledConsumer? entry with
  | none => #[]
  | some _ =>
      if sortedStringContains singleConsumerTheoremTargets entry.name then
        #[]
      else
        let chain := followSingleConsumerChain entries entry.name
        if chain.size > 2 then chain else #[]

private def singleConsumerChains (entries : Array CatalogEntry) : Array (Array String) :=
  let predecessorTargets := singleConsumerTheoremTargets entries
  entries.foldl (init := (#[] : Array (Array String))) fun chains entry =>
    let chain := singleConsumerChainForEntry entries predecessorTargets entry
    if chain.isEmpty then chains else chains.push chain

private def chainText (chain : Array String) : String :=
  chain.foldl (init := "") fun text name =>
    if text == "" then s!"`{name}`" else text ++ s!" → `{name}`"

/-- The report and the Explorer share these advisory dispositions. Raw structural
signals remain available even when an entry is retained or completed. -/
private def reviewQueues (entry : CatalogEntry) : Array String := Id.run do
  let unresolved := !extensionTheoremString? entry.name && !entry.retainedMention
  let terminal := unresolved && entry.terminal && !entry.completedMention
  let single := unresolved && entry.singleCompiledConsumer
  let wrapper := unresolved && entry.directWrapperOf.isSome
  return (#[
    (terminal, "terminal"),
    (terminal && entry.compiledConsumers.isEmpty, "priorityTerminal"),
    (single, "singleConsumer"),
    (single && !privateDeclarationString? entry.name && !entry.simpLemma, "publicSingleConsumer"),
    (wrapper, "directWrapper"),
    (wrapper && entry.crossModuleDirectWrapper, "crossModuleWrapper"),
    (entry.retainedNeedsReview, "retainedReaudit")
  ].filterMap fun (enabled, name) => if enabled then some name else none)

/-- Render the report and its CI summary from the same review queues. -/
private def catalogReport
    (entries : Array CatalogEntry) (chains : Array (Array String)) (completed retained : Dispositions) :
    String × Array String := Id.run do
  let retainedEntries := entries.filter fun entry => entry.retainedMention
  let retainedWithoutSignal := retainedWithoutCurrentAuditSignal entries
  let retainedReviewQueue := entries.filter fun entry => (reviewQueues entry).contains "retainedReaudit"
  let terminals := terminalEntries entries
  let completedTerminals := terminals.filter fun entry => entry.completedMention
  let retainedTerminals := terminals.filter fun entry => entry.retainedMention
  let reviewQueue := entries.filter fun entry => (reviewQueues entry).contains "terminal"
  let priorityReviewQueue := entries.filter fun entry => (reviewQueues entry).contains "priorityTerminal"
  let singleConsumerEntries := singleCompiledConsumerEntries entries
  let retainedSingleConsumers :=
    singleConsumerEntries.filter fun entry => entry.retainedMention
  let singleConsumerReviewQueue := entries.filter fun entry => (reviewQueues entry).contains "singleConsumer"
  let privateSingleConsumerReviewQueue := privateSingleConsumerReviewEntries entries
  let directWrappers := directWrapperEntries entries
  let retainedDirectWrappers :=
    directWrappers.filter fun entry => entry.retainedMention
  let directWrapperReviewQueue := entries.filter fun entry => (reviewQueues entry).contains "directWrapper"
  let crossModuleDirectWrappers :=
    directWrappers.filter fun entry => entry.crossModuleDirectWrapper
  let crossModuleDirectWrapperReviewQueue :=
    entries.filter fun entry => (reviewQueues entry).contains "crossModuleWrapper"
  let terminalsWithCompiledConsumers :=
    terminals.filter fun entry => !entry.compiledConsumers.isEmpty
  let projectAxiomEntries := entries.filter fun entry => !entry.axiomProvenance.projectAxioms.isEmpty
  let externalAxiomEntries := entries.filter fun entry => !entry.axiomProvenance.externalAxioms.isEmpty
  let mut output := "# LeanCondensedMatter theorem catalog\n\n"
  output := output ++ "This file is generated from source-declared theorems in LeanCondensedMatter modules. Do not edit it manually.\n\n"
  output := output ++ "The JSON catalog records theorem attributes on one entry per declaration: direct theorem dependencies/dependents, compiled project-declaration consumers, kernel axiom provenance, simp status, terminal status, retained/completed annotations, and conservative direct-wrapper metadata. Dependencies and consumers are distinct declaration-level graph edges: repeated references from one compiled declaration are counted once. Compiled consumers scan source-declared project theorem, definition, and opaque-declaration values.\n\n"
  output := output ++ s!"Theorems: {entries.size}\n\n"
  output := output ++ s!"Dependency edges: {dependencyEdgeCount entries}\n\n"
  output := output ++ s!"Retained audit declarations: {retainedEntries.size}\n\n"
  output := output ++ s!"Unresolved completed/retained declaration names: {completed.diagnostics.size}/{retained.diagnostics.size}\n\n"
  output := output ++ s!"Retained declarations without a current structural audit signal: {retainedWithoutSignal.size}\n\n"
  output := output ++ s!"Retained re-audit queue: {retainedReviewQueue.size}\n\n"
  output := output ++ s!"Terminal theorems: {terminals.size}\n\n"
  output := output ++ s!"Terminal theorems mentioned in completed.md: {completedTerminals.size}\n\n"
  output := output ++ s!"Terminal theorems documented as retained: {retainedTerminals.size}\n\n"
  output := output ++ s!"Terminal theorems with compiled project consumers: {terminalsWithCompiledConsumers.size}\n\n"
  output := output ++ s!"Terminal theorem review queue: {reviewQueue.size}\n\n"
  output := output ++ s!"Priority terminal review queue with no compiled project consumers: {priorityReviewQueue.size}\n\n"
  output := output ++ s!"Single-consumer theorems documented as retained: {retainedSingleConsumers.size}\n\n"
  output := output ++ s!"Single-consumer theorem review queue: {singleConsumerReviewQueue.size}\n\n"
  output := output ++ s!"Priority public non-simp theorems with a sole private compiled consumer: {privateSingleConsumerReviewQueue.size}\n\n"
  output := output ++ s!"Direct-wrapper candidates: {directWrappers.size}\n\n"
  output := output ++ s!"Direct-wrapper candidates documented as retained: {retainedDirectWrappers.size}\n\n"
  output := output ++ s!"Direct-wrapper review queue: {directWrapperReviewQueue.size}\n\n"
  output := output ++ s!"Cross-module direct-wrapper candidates: {crossModuleDirectWrappers.size}\n\n"
  output := output ++ s!"Cross-module direct-wrapper review queue: {crossModuleDirectWrapperReviewQueue.size}\n\n"
  output := output ++ s!"Multi-step single-consumer chains: {chains.size}\n\n"
  output := output ++ s!"Theorems depending on project axioms: {projectAxiomEntries.size}\n\n"
  output := output ++ s!"Theorems depending on external nonstandard axioms: {externalAxiomEntries.size}\n\n"
  output := output ++ "Here a terminal theorem means a theorem with no direct project-theorem dependents: no other source-declared project theorem in the catalog retains it in its compiled proof term. This is the endpoint side of the theorem proof graph, not the prerequisite-free side.\n\n"
  output := output ++ "`compiledConsumers` is broader: it records source-declared project theorems, definitions, and opaque declarations whose compiled values retain a reference to the theorem. `compiledConsumerCount` and `singleCompiledConsumer` are derived from that same array, so usage status is an attribute of the theorem rather than a separately maintained candidate set. `soleCompiledConsumerPrivate` additionally records whether the unique compiled consumer, when one exists, is a private declaration. It is still not a source-level use analysis: simplification, unfolding, and definitional reduction can erase an explicit source reference before compilation. Therefore a theorem with no compiled consumer is only a higher-priority review candidate, never automatic evidence that the theorem is unused.\n\n"
  output := output ++ "`axioms` records transitive kernel axiom dependencies from `Lean.collectAxioms`. `standardAxioms` classifies `propext`, `Classical.choice`, and `Quot.sound`; `projectAxioms` records axioms owned by a LeanCondensedMatter module; `externalAxioms` records other axioms; `sorryAxioms` isolates `sorryAx`. Separately, `hypotheses` records syntactic occurrences of proposition binders in the conclusion or later binder types and in the stored proof. A null proof occurrence means the corresponding leading lambda is not exposed. `physicalAnnotation` is populated only by an exact, unambiguous source docstring entry, not inferred from theorem text. It documents a model assumption without establishing its scientific validity.\n\n"
  output := output ++ "`simpLemma` records membership in Lean's active default simp extension, including simp attributes applied separately from the theorem declaration. The priority private-consumer queue excludes simp lemmas because public canonical evaluation/normalization rules can remain useful API even when their only currently retained compiled consumer is private. This exclusion is a ranking heuristic, not a claim that every simp theorem should be retained.\n\n"
  output := output ++ "`directWrapperOf` is a conservative proof-term attribute: after removing only lambda/metadata packaging, the theorem body must be a direct application of another non-private source-declared project theorem and all application arguments must have a simple specialization shape without references to other project theorems. Extensionality lemmas are excluded because they are commonly proof mechanisms for genuinely new results. `directWrapperTargetModule` and `crossModuleDirectWrapper` record where that target lives. These attributes are advisory and do not imply that a domain-specific specialization lacks independent API value.\n\n"
  output := output ++ "`retainedMention` records a semantic review disposition from `docs/theorem-catalog-retained.md`. Retained declarations keep all structural attributes in the full catalog, but are omitted from terminal, single-consumer, private-consumer, and direct-wrapper review queues so the queues contain unresolved audit work rather than repeatedly surfacing reviewed API. Generated extension theorems are also omitted from unresolved review queues because they are structural API. The retained consistency audit separately reports listed names that no longer resolve to catalog theorems and retained entries that no longer carry any of the structural signals that justify this disposition (terminal, zero/single compiled consumer, or direct wrapper). `retainedNeedsReview` separately marks retained declarations that still carry at least one such structural signal; they remain suppressed from ordinary unresolved queues but are surfaced in the retained re-audit queue for renewed semantic review. These findings are advisory cleanup and review prompts.\n\n"
  output := output ++ "A single-consumer theorem has exactly one distinct compiled project-declaration consumer. Multi-step chains follow that unique edge through theorem consumers until the chain reaches a theorem without exactly one compiled consumer, or a non-theorem definition/opaque endpoint. Only chains with at least two single-consumer edges are listed separately. These highlight public wrappers and proof-routing stages that may be candidates for inlining, privatization, or deletion; source search and semantic review remain required before changing the API. Retained declarations can still appear in these chains because the chains describe graph structure rather than review status.\n\n"
  output := output ++ "A mention in `docs/completed.md` is evidence that a terminal endpoint is an intentional completed result. A mention in `docs/theorem-catalog-retained.md` is evidence that a declaration surfaced by one or more audit signals was semantically reviewed and intentionally retained. Terminal declarations with neither disposition remain review candidates, except for generated extension declarations that are structural API: compare the remaining statements and modules with `docs/roadmap.md` and the detailed roadmaps to decide whether they are roadmap intermediates that still need a consumer, intentional local endpoints, or unnecessary public theorems.\n\n"
  output := output ++ "## Retained catalog consistency\n\n"
  output := output ++ "This advisory queue checks whether semantic dispositions in `docs/theorem-catalog-retained.md` still correspond to current theorem-catalog structure. It does not reopen retained declarations merely because their original signal remains present; that belongs to the separate retained re-audit queue.\n\n"
  for (label, disposition) in [("completed", completed), ("retained", retained)] do
    output := output ++ s!"### Unresolved {label} declaration names\n\n"
    output := output ++ (if disposition.diagnostics.isEmpty then "- None.\n"
                         else String.join disposition.diagnostics.toList) ++ "\n"
  output := output ++ "\n### Retained declarations without a current structural audit signal\n\n"
  if retainedWithoutSignal.isEmpty then
    output := output ++ "- None.\n"
  else
    for entry in retainedWithoutSignal do
      output := output ++ s!"- `{entry.name}` — module `{entry.moduleName}`; compiled consumers: {entry.compiledConsumerCount}; terminal: {entry.terminal}; direct wrapper: {entry.directWrapperOf.isSome}\n"
  output := output ++ "\n## Retained re-audit queue\n\n"
  output := output ++ "These declarations were previously retained after semantic review but still carry at least one current structural audit signal. They remain excluded from ordinary unresolved queues; this separate advisory queue makes the continuing structural pressure visible for renewed semantic review.\n\n"
  if retainedReviewQueue.isEmpty then
    output := output ++ "- None.\n"
  else
    for entry in retainedReviewQueue do
      let rationale := (entry.retainedRationale.map (fun note => s!"; retained rationale: {note}")).getD ""
      output := output ++ s!"- `{entry.name}` — module `{entry.moduleName}`; compiled consumers: {entry.compiledConsumerCount}; terminal: {entry.terminal}; direct wrapper: {entry.directWrapperOf.isSome}; cross-module wrapper: {entry.crossModuleDirectWrapper}; simp: {entry.simpLemma}{rationale}\n"
  output := output ++ "\n## Project axiom provenance\n\n"
  output := output ++ "Each row lists the LeanCondensedMatter-owned axioms transitively used by a theorem. Standard logical axioms remain available in the JSON entry but are omitted here.\n\n"
  for entry in projectAxiomEntries do
    output := output ++ s!"- `{entry.name}` — "
    output := entry.axiomProvenance.projectAxioms.foldl (init := output) fun output axiomName =>
      output ++ s!"`{axiomName}` "
    output := output ++ "\n"
  output := output ++ "\n## Direct-wrapper review queue\n\n"
  output := output ++ "Each row is an unresolved direct-wrapper candidate with its relevant audit attributes shown together. Declarations recorded in `docs/theorem-catalog-retained.md` remain in the full catalog but are omitted from this queue.\n\n"
  for entry in directWrapperReviewQueue do
    let target := entry.directWrapperOf.getD "<unknown>"
    let targetModule := entry.directWrapperTargetModule.getD "<unknown>"
    output := output ++ s!"- `{entry.name}` → `{target}` — module `{entry.moduleName}`; target module: `{targetModule}`; compiled consumers: {entry.compiledConsumerCount}; single consumer: {entry.singleCompiledConsumer}; terminal: {entry.terminal}; cross-module: {entry.crossModuleDirectWrapper}\n"
  output := output ++ "\n## Priority private-consumer theorem review queue\n\n"
  output := output ++ "Each row is a public, non-simp, unresolved theorem whose sole compiled project-declaration consumer is private. This is a high-priority semantic-audit pool for public proof-routing helpers; it remains advisory because the theorem may still express an independently useful API result.\n\n"
  for entry in privateSingleConsumerReviewQueue do
    for consumer in entry.compiledConsumers do
      output := output ++ s!"- `{entry.name}` → `{consumer}` — module `{entry.moduleName}`; theorem dependents: {entry.dependents.size}; direct prerequisites: {entry.dependencies.size}; direct wrapper: {entry.directWrapperOf.isSome}\n"
  output := output ++ "\n## Multi-step single-consumer chains\n\n"
  output := output ++ "Each chain is maximal from a theorem with no single-consumer theorem predecessor. The final declaration may be a theorem, definition, or opaque declaration.\n\n"
  for chain in chains do
    output := output ++ s!"- {chainText chain}\n"
  output := output ++ "\n## Single-consumer theorem review queue\n\n"
  output := output ++ "Each row is `theorem → sole compiled consumer`. A consumer may be a theorem, definition, or opaque declaration. Declarations recorded in `docs/theorem-catalog-retained.md` are omitted from this queue.\n\n"
  for entry in singleConsumerReviewQueue do
    for consumer in entry.compiledConsumers do
      output := output ++ s!"- `{entry.name}` → `{consumer}` — module `{entry.moduleName}`; theorem dependents: {entry.dependents.size}; direct prerequisites: {entry.dependencies.size}; direct wrapper: {entry.directWrapperOf.isSome}\n"
  output := output ++ "\n## Priority terminal theorem review queue\n\n"
  output := output ++ "These terminal theorems are neither documented as completed nor retained and have no compiled project-declaration consumer. Generated extension theorems are omitted because they are structural API, not unresolved audit work. Source search is still required before removal.\n\n"
  for entry in priorityReviewQueue do
    output := output ++ s!"- `{entry.name}` — module `{entry.moduleName}`; direct prerequisites: {entry.dependencies.size}; direct wrapper: {entry.directWrapperOf.isSome}\n"
  output := output ++ "\n## Full terminal theorem review queue\n\n"
  for entry in reviewQueue do
    output := output ++ s!"- `{entry.name}` — module `{entry.moduleName}`; direct prerequisites: {entry.dependencies.size}; compiled consumers: {entry.compiledConsumerCount}; direct wrapper: {entry.directWrapperOf.isSome}\n"
  output := output ++ "\n"
  for entry in entries do
    output := output ++ s!"## `{entry.name}`\n\n"
    output := output ++ s!"Module: `{entry.moduleName}`\n\n"
    output := output ++ s!"```lean\n{entry.statement}\n```\n\n"
    if let some docString := entry.docString then
      output := output ++ docString.trimAscii.toString ++ "\n\n"
    if let some rationale := entry.retainedRationale then
      output := output ++ s!"Retained rationale: {rationale}\n\n"
  return (output, #[
    s!"Disposition consistency: {completed.diagnostics.size} unresolved completed and {retained.diagnostics.size} unresolved retained name(s); {retainedWithoutSignal.size} retained declaration(s) without a current structural audit signal",
    s!"Retained re-audit queue: {retainedReviewQueue.size} declaration(s)",
    s!"Generated theorem catalog with {entries.size} declarations, {dependencyEdgeCount entries} dependency edges, and {terminals.size} terminal theorems ({retainedEntries.size} retained audit declarations; {completedTerminals.size} terminal theorems mentioned in completed.md; {retainedTerminals.size} retained terminal theorems; {terminalsWithCompiledConsumers.size} terminal theorems with compiled project consumers; {priorityReviewQueue.size} priority terminal review candidates; {retainedSingleConsumers.size} retained single-consumer theorems; {singleConsumerReviewQueue.size} single-consumer review candidates; {privateSingleConsumerReviewQueue.size} priority public non-simp theorems with sole private compiled consumers; {projectAxiomEntries.size} theorems depending on project axioms; {externalAxiomEntries.size} theorems depending on external nonstandard axioms; {directWrappers.size} direct-wrapper candidates; {retainedDirectWrappers.size} retained direct-wrapper candidates; {directWrapperReviewQueue.size} direct-wrapper review candidates; {crossModuleDirectWrappers.size} cross-module direct-wrapper candidates; {crossModuleDirectWrapperReviewQueue.size} cross-module direct-wrapper review candidates; {chains.size} multi-step single-consumer chains)"
  ])

private def json (entries : Array CatalogEntry) (chains : Array (Array String)) : Json :=
  let byHead := chains.foldl (init := ({} : Std.HashMap String (Array String))) fun paths chain =>
    match chain[0]? with
    | some head => paths.insert head chain
    | none => paths
  .arr <| entries.map fun entry =>
    let chain := (byHead[entry.name]?).getD #[]
    let queues := if chain.isEmpty then reviewQueues entry else (reviewQueues entry).push "consumerChain"
    withAxiomProvenance (.mkObj [
      ("name", .str entry.name),
      ("module", .str entry.moduleName),
      ("statement", .str entry.statement),
      ("docString", entry.docString.map Json.str |>.getD .null),
      ("dependencies", .arr <| entry.dependencies.map Json.str),
      ("dependents", .arr <| entry.dependents.map Json.str),
      ("compiledConsumers", .arr <| entry.compiledConsumers.map Json.str),
      ("compiledConsumerCount", .num entry.compiledConsumerCount),
      ("singleCompiledConsumer", .bool entry.singleCompiledConsumer),
      ("soleCompiledConsumerPrivate", .bool entry.soleCompiledConsumerPrivate),
      ("simpLemma", .bool entry.simpLemma),
      ("terminal", .bool entry.terminal),
      ("hypotheses", toJson entry.hypotheses),
      ("directWrapperOf", entry.directWrapperOf.map Json.str |>.getD .null),
      ("directWrapperTargetModule", entry.directWrapperTargetModule.map Json.str |>.getD .null),
      ("crossModuleDirectWrapper", .bool entry.crossModuleDirectWrapper),
      ("completedMention", .bool entry.completedMention),
      ("retainedMention", .bool entry.retainedMention),
      ("retainedNeedsReview", .bool entry.retainedNeedsReview),
      ("retainedRationale", toJson entry.retainedRationale),
      ("singleConsumerChain", toJson chain),
      ("reviewQueues", toJson queues)
    ]) entry.axiomProvenance

/-- Follow only actual structure projections, not arbitrary expressions mentioning an instance. -/
private partial def presentationInstanceRoot (value : Expr) : MetaM (Option String) := do
  match value with
  | .fvar id => return some id.name.toString
  | .mdata _ body | .proj _ _ body => presentationInstanceRoot body
  | .app .. =>
      let some name := value.getAppFn.constName? | return none
      let some projection ← Lean.getProjectionFnInfo? name | return none
      let arguments := value.getAppArgs
      if arguments.size != projection.numParams + 1 then return none
      let some major := arguments[projection.numParams]? | return none
      presentationInstanceRoot major
  | _ => return none

private def presentationInstanceRoots (value : Expr) : MetaM (Array String) := do
  let mut result := #[]
  let mut fnType ← inferType value.getAppFn
  for argument in value.getAppArgs do
    let .forallE _ _ body binderInfo ← whnf fnType | return #[]
    if binderInfo == .instImplicit then
      if let some root ← presentationInstanceRoot argument then
        result := result.push root
    fnType := body.instantiate1 argument
  return result

private def presentationText (value : Expr) : MetaM String := do
  return (← ppExpr value).pretty

private def presentationTypeName (value : Expr) : MetaM String := do
  return ((← inferType value).getAppFn.constName?).map Name.toString |>.getD ""

/-- Serialize presentation expressions, including reviewed definition bodies but never theorem
proofs or opaque values. Implicit application arguments are omitted; each tree has a fixed node
budget. Scoped lambda export is opt-in for the reviewed bodies. -/
private partial def presentationExpression (value : Expr) (includeLambdas : Bool := false) : StateT Nat MetaM Json := do
  let fallback : MetaM Json := do
    return Json.mkObj [("kind", .str "text"), ("text", .str (← presentationText value))]
  let remaining ← get
  if remaining == 0 then return ← liftM fallback
  set (remaining - 1)
  match value with
  | .mdata _ body => presentationExpression body includeLambdas
  | .lam binderName domain body binderInfo =>
      if !includeLambdas then return ← liftM fallback
      let domainTree ← presentationExpression domain includeLambdas
      let budget ← get
      let (node, rest) ← liftM <| withLocalDecl binderName binderInfo domain fun parameter => do
        let (bodyTree, rest) ← (presentationExpression (body.instantiate1 parameter) includeLambdas).run budget
        let binder := Json.mkObj [("id", .str parameter.fvarId!.name.toString),
          ("name", .str (← presentationText parameter)), ("type", domainTree)]
        return (Json.mkObj [("kind", .str "lambda"), ("binder", binder), ("body", bodyTree)], rest)
      set rest
      return node
  | .forallE _ domain body binderInfo =>
      if binderInfo != .default || body.hasLooseBVars then return ← liftM fallback
      return .mkObj [("kind", .str "arrow"),
        ("domain", ← presentationExpression domain includeLambdas),
        ("codomain", ← presentationExpression body includeLambdas)]
  | .fvar id =>
      return .mkObj [("kind", .str "var"), ("id", .str id.name.toString),
        ("name", .str (← liftM <| presentationText value))]
  | .const name _ =>
      return .mkObj [("kind", .str "const"), ("name", .str name.toString)]
  | .sort level =>
      return .mkObj [("kind", .str "sort"), ("isProp", .bool (level == .zero))]
  | .app .. =>
      let fn := value.getAppFn
      -- The numeral index of OfNat.ofNat is implicit. Keep Lean's literal text
      -- instead of serializing all numerals as the same zero-argument application.
      if fn.constName? == some `OfNat.ofNat then
        let literal ← liftM <| presentationText value
        if literal == "0" then
          let ty ← liftM <| inferType value
          return .mkObj [("kind", .str "text"), ("text", .str literal),
            ("valueType", ← presentationExpression ty includeLambdas)]
        return ← liftM fallback
      -- The explicit argument to trace is a proof of IsTraceClass T.
      -- Recover T from the elaborated proposition, not from the proof syntax.
      let traceTarget ← if fn.constName? == some `ContinuousLinearMap.IsTraceClass.trace then do
        let proofType ← liftM <| inferType value.getAppArgs.back!
        if proofType.getAppFn.constName? == some `ContinuousLinearMap.IsTraceClass then
          presentationExpression proofType.getAppArgs.back! includeLambdas
        else pure Json.null
      else pure Json.null
      let mut fnType ← liftM <| inferType fn
      let mut arguments := #[]
      for argument in value.getAppArgs do
        let .forallE _ _ body binderInfo ← liftM <| whnf fnType
          | return ← liftM fallback
        if binderInfo == .default then
          arguments := arguments.push (← presentationExpression argument includeLambdas)
        fnType := body.instantiate1 argument
      let mut fields := [("kind", .str "app"), ("fn", ← presentationExpression fn includeLambdas),
        ("args", .arr arguments),
        ("argumentType", .str (← liftM <| presentationTypeName (value.getAppArgs.back!))),
        ("resultType", .str (← liftM <| presentationTypeName value))]
      if fn.constName? == some `Metric.sphere then
        fields := fields ++ [("ambientType", ← presentationExpression value.getAppArgs[0]! includeLambdas)]
      if traceTarget != Json.null then
        fields := fields ++ [("traceTarget", traceTarget)]
      if fn.constName? == some `LinearMap.id then
        let ty ← liftM <| inferType value
        fields := fields ++ [("valueType", ← presentationExpression ty includeLambdas)]
      return .mkObj fields
  | _ => return ← liftM fallback

private def presentationTree (value : Expr) : MetaM Json :=
  (presentationExpression value).run' 128

/-- A small reviewed presentation selection, independent of theorem retention and audit policy.
Use exact names; a new body needs semantic review before joining this list. -/
private def reviewedDefinitionBody (name : Name) : Bool :=
  name == `QuantumTheory.Transport.IsSelfEnergy ||
  name == `QuantumTheory.Transport.spectralParameterOfRegulator ||
  name == `QuantumTheory.ConservationLaw.heisenbergScale ||
  name == `Finpartition.partitionProduct ||
  name == `Finpartition.weightedPartitionSum

/-- Open the definition's leading lambdas using the very same local variables as its type.
Do not unfold called definitions or expose theorem/opaque values. A nonmatching telescope
falls back to the existing source-backed presentation. -/
private def definitionBodyPresentation (name : Name) (info : ConstantInfo)
    (parameters : Array Expr) : MetaM Json := do
  if !reviewedDefinitionBody name then return Json.null
  let .defnInfo definition := info | return Json.null
  let mut body := definition.value
  for parameter in parameters do
    let .lam _ _ rest _ := body | return Json.null
    body := rest.instantiate1 parameter
  let tree ← (presentationExpression body true).run' 128
  return tree.setObjVal! "text" (.str (← presentationText body))

private def structuredStatement (name : Name) (info : ConstantInfo) : MetaM Json := do
  forallTelescope info.type fun parameters conclusion => do
    let mut binders := #[]
    for parameter in parameters do
      let declaration ← parameter.fvarId!.getDecl
      let role ← if declaration.binderInfo == .instImplicit then pure "instance"
        else if ← isProp declaration.type then pure "assumption"
        else pure (match declaration.type with
          | .sort (.succ _) => "type"
          | .sort (.param _) => "type"
          | .sort (.max _ _) => "type"
          | .sort (.imax _ _) => "type"
          | _ => "variable")
      binders := binders.push <| .mkObj [
        ("id", .str parameter.fvarId!.name.toString),
        ("name", .str (← presentationText parameter)), ("role", .str role),
        ("implicit", .bool (declaration.binderInfo != .default)),
        ("type", ← presentationTree declaration.type),
        ("typeText", .str (← presentationText declaration.type)),
        ("instanceRoots", .arr ((← presentationInstanceRoots declaration.type).map Json.str))]
    let mut fields := #[]
    if let some structureInfo := getStructureInfo? (← getEnv) name then
      let structureType := mkAppN (mkConst name (info.levelParams.map Level.param)) parameters
      fields ← withLocalDeclD `self structureType fun self => do
        let mut result := #[]
        for fieldName in structureInfo.fieldNames do
          let projection ← mkProjection self fieldName
          let fieldType ← inferType projection
          result := result.push <| .mkObj [
            ("name", .str fieldName.toString),
            ("type", ← presentationTree fieldType),
            ("typeText", .str (← presentationText fieldType))]
        return result
    let result := Json.mkObj [("version", .num 1), ("binders", .arr binders),
      ("conclusion", (← presentationTree conclusion).setObjVal! "text" (.str (← presentationText conclusion))),
      ("fields", .arr fields)]
    let body ← try
      definitionBodyPresentation name info parameters
    catch _ =>
      pure Json.null
    return match body with
    | .null => result
    | _ => result.setObjVal! "definitionBody" body

private structure ArgumentUsage where
  count : Nat := 0
  uniform : Option String := none
  deriving Inhabited

private structure DeclarationUsage where
  applications : Nat := 0
  bareReferences : Nat := 0
  kernelProjections : Nat := 0
  sampleCallers : Array Name := #[]
  arguments : Array ArgumentUsage := #[]

/-- Only cheap syntactic observations. A numeral or constant name is not a
claim of equality of elaborated values (types and instances may differ). -/
private def argumentPattern (argument : Expr) : Option String :=
  match argument.consumeMData with
  | .const name _ => some s!"constant:{name}"
  | .lit (.natVal n) => some s!"nat:{n}"
  | .lit (.strVal _) => none
  | e =>
    if e.getAppFn.constName? == some ``OfNat.ofNat then
      match e.getAppArgs[1]? with
      | some (Expr.lit (Literal.natVal n)) => some s!"numeral:{n}"
      | _ => none
    else none

private def recordApplication (usage : DeclarationUsage) (args : Array Expr) :
    DeclarationUsage := Id.run do
  let mut positions := usage.arguments
  for i in [:args.size] do
    let previous := positions[i]?.getD {}
    let pattern := argumentPattern args[i]!
    let uniform := if previous.count == 0 || previous.uniform == pattern then pattern else none
    let next : ArgumentUsage := { count := previous.count + 1, uniform }
    positions := if i < positions.size then positions.set! i next else positions.push next
  return { usage with applications := usage.applications + 1, arguments := positions }

private structure UsageScan where
  seen : Std.HashSet Expr := {}
  usages : NameMap DeclarationUsage := {}

private def recordUsage (caller : Name) (names : NameSet) (callee : Name)
    (update : DeclarationUsage → DeclarationUsage) : StateM UsageScan Unit := do
  if caller != callee && names.contains callee then
    modify fun s =>
      let usage := update ((s.usages.find? callee).getD {})
      let sampleCallers := if usage.sampleCallers.size < 3 &&
          !usage.sampleCallers.contains caller then usage.sampleCallers.push caller
        else usage.sampleCallers
      { s with usages := s.usages.insert callee { usage with sampleCallers } }

/-- Visit distinct syntactic subexpressions of one source declaration. Peel the
whole application spine so its prefixes are not counted as separate calls.
Count kernel projections against their named structure field, when available. -/
private partial def scanUsage (env : Environment) (names : NameSet) (caller : Name)
    (expr : Expr) : StateM UsageScan Unit := do
  if (← get).seen.contains expr then return
  modify fun s => { s with seen := s.seen.insert expr }
  match expr with
  | .app .. =>
    let fn := expr.getAppFn
    let args := expr.getAppArgs
    if let .const name _ := fn then
      recordUsage caller names name (recordApplication · args)
    else
      scanUsage env names caller fn
    for arg in args do scanUsage env names caller arg
  | .const name _ =>
    recordUsage caller names name fun u => { u with bareReferences := u.bareReferences + 1 }
  | .proj structName index value =>
    if let some projection := (getStructureInfo? env structName).bind (·.getProjFn? index) then
      recordUsage caller names projection fun u => { u with kernelProjections := u.kernelProjections + 1 }
    scanUsage env names caller value
  | _ =>
    let _ ← expr.traverseChildren fun child => do
      scanUsage env names caller child
      pure child
    pure ()

/-- Review signals only; omitted positions are mixed, unobserved, or observed
once. Positions include implicit and instance arguments and are zero-based. -/
private def usageJson (usage : DeclarationUsage) : Json := Id.run do
  let mut uniformArguments := #[]
  for i in [:usage.arguments.size] do
    let arg := usage.arguments[i]!
    if arg.count >= 2 && arg.count == usage.applications && usage.bareReferences == 0 then
      if let some pattern := arg.uniform then
        uniformArguments := uniformArguments.push <| Json.mkObj [
          ("index", .num i), ("pattern", .str pattern), ("observations", .num arg.count)]
  return .mkObj [
    ("applications", .num usage.applications), ("bareReferences", .num usage.bareReferences),
    ("kernelProjections", .num usage.kernelProjections),
    ("sampleCallers", .arr <| (sortedNameStrings usage.sampleCallers).map Json.str),
    ("uniformArguments", .arr uniformArguments)]

/-- The declaration graph includes every compiled project constant. Source ranges are queried
directly: Lean's convenience range lookup inherits ranges for generated recursors. -/
private def declarationGraph (audit : Json) (cachedPresentations : Json := Json.mkObj []) :
    CommandElabM Json := do
  let env ← getEnv
  let start ← IO.monoMsNow
  let constants : Array (Name × ConstantInfo × Name) ←
    env.constants.foldM (init := #[]) fun constants name info => do
      let some moduleName := declarationModule? env name | return constants
      unless projectModule? moduleName do return constants
      return constants.push (name, info, moduleName)
  let count := constants.size
  let collected ← IO.monoMsNow
  logInfo m!"Declaration graph: collected {count} constants in {collected - start} ms."
  let names := constants.foldl (init := NameSet.empty) fun names (name, _, _) => names.insert name
  let mut rows : Array (Name × Json) := #[]
  let mut usages : NameMap DeclarationUsage := {}
  let mut usageMs := 0
  let mut consumers : NameMap (Array String) := {}
  let auditRows := audit.getArr?.toOption.getD #[]
  let auditByName := auditRows.foldl (init := ({} : NameMap Json)) fun result row =>
    match (row.getObjValAs? String "name").toOption with
    | some name => result.insert name.toName row
    | none => result
  for (name, info, moduleName) in constants do
    let ranges ← findDeclarationRangesCore? name
    let kind := match info with
      | .thmInfo _ => "theorem"
      | .defnInfo value => if value.hints.isAbbrev then "abbrev" else "def"
      | .opaqueInfo _ => "opaque"
      | .axiomInfo _ => "axiom"
      | .inductInfo _ => "inductive"
      | .ctorInfo _ => "constructor"
      | .recInfo _ => "recursor"
      | .quotInfo _ => "quotient"
    let value? := match info with
      | .thmInfo value => some value.value
      | .defnInfo value => some value.value
      | .opaqueInfo value => some value.value
      | _ => none
    -- Source-backed callers only: generated implementation helpers remain in
    -- the dependency graph but do not inflate these advisory observations.
    if ranges.isSome then
      let usageStart ← IO.monoMsNow
      let scan : StateM UsageScan Unit := do
        scanUsage env names name info.type
        if let some value := value? then scanUsage env names name value
      let (_, scanned) := scan.run { usages }
      usages := scanned.usages
      usageMs := usageMs + ((← IO.monoMsNow) - usageStart)
    let typeDependencies := directProjectTheoremDependencyNames names name info.type
    let valueDependencies := value?.map (directProjectTheoremDependencyNames names name) |>.getD #[]
    let dependencies := typeDependencies.foldl (init := valueDependencies) fun result dep =>
      if result.contains dep then result else result.push dep
    for dependency in dependencies do
      consumers := addConsumer consumers dependency name.toString
    let baseFields ← match auditByName.find? name with
      | some row => pure row
      | none =>
        let axioms ← Lean.collectAxioms name
        pure <| withAxiomProvenance (.mkObj []) (classifyAxioms env axioms)
    -- Audit rows already contain the pretty-printed theorem type. Reuse it rather than
    -- delaborating every theorem a second time for the declaration graph.
    let statement ← match (baseFields.getObjValAs? String "statement").toOption with
      | some statement => pure statement
      | none => liftTermElabM do return (← ppExpr info.type).pretty
    let docString ← liftIO <| findDocString? env name
    let presentation ← liftTermElabM do
      if ranges.isNone then return Json.null
      if let .ok cached := cachedPresentations.getObjVal? name.toString then
        return cached
      try
        structuredStatement name info
      catch _ =>
        pure Json.null
    let sourceFile := moduleName.toString.replace "." "/" ++ ".lean"
    let sourceLine := ranges.map fun r => r.selectionRange.pos.line
    let fields : List (String × Json) := [
      ("name", .str name.toString), ("module", .str moduleName.toString),
      ("kind", .str kind), ("generated", .bool ranges.isNone),
      ("projection", .bool (env.isProjectionFn name)),
      ("statement", .str statement), ("docString", docString.map Json.str |>.getD .null),
      ("structuredStatement", presentation),
      ("sourceFile", .str sourceFile),
      ("declarationStartLine", ranges.map (fun r => Json.num r.range.pos.line) |>.getD .null),
      ("sourceLine", sourceLine.map (fun n => Json.num n) |>.getD .null),
      ("sourceColumn", ranges.map (fun r => Json.num r.selectionRange.pos.column) |>.getD .null),
      ("sourceEndLine", ranges.map (fun r => Json.num r.range.endPos.line) |>.getD .null),
      ("sourceEndColumn", ranges.map (fun r => Json.num r.range.endPos.column) |>.getD .null),
      ("typeDependencies", .arr <| (sortedNameStrings typeDependencies).map Json.str),
      ("valueDependencies", .arr <| (sortedNameStrings valueDependencies).map Json.str),
      ("dependencies", .arr <| (sortedNameStrings dependencies).map Json.str)]
    let row := fields.foldl (init := baseFields) fun row (key, value) =>
      row.setObjVal! key value
    rows := rows.push (name, row)
  rows := rows.qsort fun a b => a.1.toString < b.1.toString
  logInfo m!"Declaration graph: compiled argument and projection usage {usageMs} ms."
  return .arr <| rows.map fun (name, row) =>
    (row.setObjVal! "dependents" (.arr <| (sortedConsumers consumers name).map Json.str))
      |>.setObjVal! "compiledUsage" (usageJson ((usages.find? name).getD {}))

run_cmd do
  let mode ← liftIO <| IO.getEnv "LCM_CATALOG_MODE"
  if mode == some "declarations" then
    let outputDir : System.FilePath := "docs" / "generated"
    let auditText ← liftIO <| IO.FS.readFile (outputDir / "theorems.json")
    let audit ← match Json.parse auditText with
      | .ok audit => pure audit
      | .error error => throwError "Invalid theorem audit JSON: {error}"
    let cachePath ← liftIO <| IO.getEnv "LCM_PRESENTATION_CACHE"
    let cachedPresentations ← match cachePath with
      | none => pure (Json.mkObj [])
      | some path =>
          let text ← liftIO <| IO.FS.readFile path
          match Json.parse text with
          | .ok cache => pure cache
          | .error error => throwError "Invalid presentation cache JSON: {error}"
    let declarations ← declarationGraph audit cachedPresentations
    liftIO <| IO.FS.writeFile (outputDir / "declarations.json") declarations.pretty
    logInfo m!"Generated declaration graph with {(declarations.getArr?.toOption.getD #[]).size} declarations"
    return
  let start ← IO.monoMsNow
  let inputs ← collectInputs
  let collected ← IO.monoMsNow
  let (entries, theoremDependents) ← collectEntries inputs.candidates inputs.theoremNames
  let analyzed ← IO.monoMsNow
  logInfo m!"Theorem catalog: collection {collected - start} ms; entry analysis {analyzed - collected} ms."
  let compiledConsumers := collectCompiledConsumers inputs.theoremNames theoremDependents inputs.otherConsumers
  let completed ← liftIO <| IO.FS.readFile ("docs" / "completed.md")
  let retained ← liftIO <| IO.FS.readFile ("docs" / "theorem-catalog-retained.md")
  let idx := nameIndex inputs.sourceNames
  let completed := resolveDispositions idx (completedDeclarationNames completed)
  let retainedNotes := retainedDeclarationNotes retained
  let retained := resolveDispositions idx (retainedNotes.map Prod.fst)
    (fun name => inputs.theoremNames.contains name.toName)
  let catalog := annotateEntries entries theoremDependents compiledConsumers completed retained
    (resolvedRationales retained retainedNotes)
  let chains := singleConsumerChains catalog
  let (report, summary) := catalogReport catalog chains completed retained
  let compiledAudit := json catalog chains
  let outputDir : System.FilePath := "docs" / "generated"
  liftIO <| IO.FS.createDirAll outputDir
  liftIO <| IO.FS.writeFile (outputDir / "theorems.md") report
  liftIO <| IO.FS.writeFile (outputDir / "theorems.json") compiledAudit.pretty
  if mode != some "audit" then
    let declarations ← declarationGraph compiledAudit
    liftIO <| IO.FS.writeFile (outputDir / "declarations.json") declarations.pretty
  for message in summary do
    logInfo m!"{message}"

end LeanCondensedMatter.TheoremCatalog
