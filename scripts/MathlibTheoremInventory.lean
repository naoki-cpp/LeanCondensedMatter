import Mathlib

open Lean Elab Command

/-!
A compiled inventory of public Mathlib theorem names and structural type hashes.
Run under the baseline Mathlib toolchain, not the current project's toolchain.
The hashes are a conservative discovery hint, not a semantic equivalence test.
-/

run_cmd do
  let env ← getEnv
  let rows ← env.constants.foldM (init := (#[] : Array String)) fun rows name info => do
    let .thmInfo theoremInfo := info | return rows
    let some idx := env.const2ModIdx.get? name | return rows
    let some imported := env.header.modules[idx.toNat]? | return rows
    unless imported.module.toString.startsWith "Mathlib" do return rows
    if name.toString.startsWith "_private." || env.isProjectionFn name then return rows
    return rows.push s!"{name}\t{theoremInfo.type.hash}"
  let some output ← IO.getEnv "MATHLIB_INVENTORY_OUTPUT" |
    throwError "Set MATHLIB_INVENTORY_OUTPUT to the inventory path."
  if rows.isEmpty then throwError "Empty Mathlib theorem inventory."
  liftIO <| IO.FS.writeFile output
    (String.intercalate "\n" (rows.qsort (· < ·)).toList ++ "\n")
  logInfo m!"Recorded {rows.size} Mathlib theorems."
