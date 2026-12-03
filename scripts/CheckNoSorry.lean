import LeanCondensedMatter
import Lean.Util.CollectAxioms
import Lean.Elab.Command

open Lean Meta Elab

elab "assert_project_no_sorry" : command =>
  Command.runTermElabM fun _ => do
    let start ← IO.monoMsNow
    let env ← getEnv
    -- Select by defining module, not by declaration namespace. Mathlib's
    -- allNamesByModule excludes internal names and names beginning with "Lean",
    -- which is inappropriate for a project-wide sorry check.
    -- Compute module membership once; allImportedModuleNames reconstructs the
    -- full module-name array on every call.
    let projectModules := env.allImportedModuleNames.map fun name =>
      name.getRoot == Name.mkSimple "LeanCondensedMatter"
    let names : Array Name ← env.constants.foldM (init := #[]) fun names name _ => do
      let some idx := env.getModuleIdxFor? name | return names
      if projectModules[idx.toNat]?.getD false then
        return names.push name
      return names
    let collected ← IO.monoMsNow
    let mut offenders : Array Name := #[]
    -- Lean 4.35's collector already uses exported axiom summaries when available.
    -- Keep its kernel-aware traversal rather than introducing a second collector.
    for name in names do
      let axioms ← Lean.collectAxioms name
      if axioms.contains ``sorryAx then
        offenders := offenders.push name
    let finished ← IO.monoMsNow
    logInfo m!"Sorry check: {names.size} project declarations; collection {collected - start} ms; axiom lookup {finished - collected} ms."
    unless offenders.isEmpty do
      for name in offenders do
        logError m!"{.ofConstName name} depends on sorryAx"
      throwError "found {offenders.size} LeanCondensedMatter declarations depending on sorryAx"
    logInfo "All imported LeanCondensedMatter declarations are sorry-free."

assert_project_no_sorry
