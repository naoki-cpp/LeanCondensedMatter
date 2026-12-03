import Lean
import LeanCondensedMatter

open Lean Elab Command

namespace LeanCondensedMatter.CheckDuplicates

inductive Kind where
  | theorem
  | definition
  deriving BEq

structure Entry where
  name : Name
  kind : Kind
  levelParams : List Name
  type : Expr
  value : Option Expr := none

private def scopedInstanceRegistered? (env : Environment) (declName : Name) : Bool :=
  let state := Meta.instanceExtension.ext.getState env
  let rec visit (components : List Name) (namespaceName : Name) : Bool :=
    match components with
    | [] => false
    | component :: rest =>
        let namespaceName := namespaceName ++ component
        let here :=
          match state.scopedEntries.map.find? namespaceName with
          | none => false
          | some entries => entries.toArray.any fun entry => entry.globalName? == some declName
        here || visit rest namespaceName
  visit declName.getPrefix.components .anonymous

private def localInstanceDeclaration? (env : Environment) (declName : Name) : Bool :=
  if getReducibilityStatusCore env declName != .instanceReducible then
    false
  else
    let globallyRegistered :=
      (Meta.instanceExtension.getState env).instanceNames.find? declName |>.isSome
    !globallyRegistered && !scopedInstanceRegistered? env declName

private def collectEntries : CommandElabM (Array Entry) := do
  let env ← getEnv
  -- EnvironmentHeader.moduleNames maps over every imported module on each call.
  -- Build the module-membership table once, rather than once per constant.
  let projectModules := env.allImportedModuleNames.map fun name =>
    name.getRoot == Name.mkSimple "LeanCondensedMatter"
  let owners := env.const2ModIdx
  env.constants.foldM (init := #[]) fun entries declName info => do
    let some idx := owners.get? declName | return entries
    unless projectModules[idx.toNat]?.getD false do return entries
    -- Keep only user-facing source declarations. Lean's own predicate removes private/internal
    -- names, macro-generated declarations, reserved names, auxiliary recursors, and similar
    -- automatically generated declarations.
    if ← liftCoreM <| isAutoDeclOrPrivate_Internal declName then return entries
    -- A `local instance` leaves behind its declaration and instance-reducible status in the
    -- imported environment, but its local instance entry itself is deliberately not exported.
    -- Exclude those file-local typeclass helpers while retaining global and scoped instances.
    if localInstanceDeclaration? env declName then return entries
    unless (← findDeclarationRanges? declName).isSome do return entries
    match info with
    | .thmInfo theoremInfo =>
        return entries.push {
          name := declName
          kind := .theorem
          levelParams := theoremInfo.levelParams
          type := theoremInfo.type
        }
    | .defnInfo definitionInfo =>
        return entries.push {
          name := declName
          kind := .definition
          levelParams := definitionInfo.levelParams
          type := definitionInfo.type
          value := some definitionInfo.value
        }
    | .opaqueInfo opaqueInfo =>
        return entries.push {
          name := declName
          kind := .definition
          levelParams := opaqueInfo.levelParams
          type := opaqueInfo.type
          value := some opaqueInfo.value
        }
    | _ => return entries

private def canonicalLevels : List Name → Nat → List Level
  | [], _ => []
  | _ :: rest, i =>
      .param (Name.mkSimple ("_dup_u_" ++ toString i)) :: canonicalLevels rest (i + 1)

-- Lean's Expr BEq is Expr.eqv (alpha equivalence, ignoring binder annotations).
-- Expr's Hashable instance is designed for this equality, as used by Lean.ExprMap.
-- HashMap still compares keys on collisions; a hash match alone never reports a duplicate.
private def canonicalKey (entry : Entry) : Bool × Expr × Option Expr :=
  let levels := canonicalLevels entry.levelParams 0
  (entry.kind == .theorem,
    entry.type.instantiateLevelParams entry.levelParams levels,
    entry.value.map fun value => value.instantiateLevelParams entry.levelParams levels)

private structure Duplicate where
  kind : Kind
  left : Name
  right : Name

private def findDuplicates (entries : Array Entry) : Array Duplicate := Id.run do
  let mut seen : Std.HashMap (Bool × Expr × Option Expr) Name := {}
  let mut duplicates : Array Duplicate := #[]
  for entry in entries do
    let key := canonicalKey entry
    if let some prior := seen[key]? then
      duplicates := duplicates.push {
        kind := entry.kind
        left := prior
        right := entry.name
      }
    seen := seen.insert key entry.name
  return duplicates

-- Exercise alpha equivalence, universe normalization, definition bodies and kind separation.
#guard
  let mkEntry (name binder level : Name) (bi : BinderInfo) : Entry :=
    { name := name, kind := .theorem, levelParams := [level],
      type := .forallE binder (.sort (.param level)) (.bvar 0) bi }
  (findDuplicates #[mkEntry `a `x `u .default, mkEntry `b `y `v .implicit,
    mkEntry `c `z `w .default]).size == 2

#guard
  let mkEntry (name : Name) (kind : Kind) (value : Option Expr) : Entry :=
    { name := name, kind := kind, levelParams := [], type := .sort .zero, value := value }
  let a : Option Expr := some (.const `a [])
  let b : Option Expr := some (.const `b [])
  (findDuplicates #[mkEntry `d1 .definition a, mkEntry `d2 .definition b,
    mkEntry `d3 .definition a, mkEntry `t1 .theorem none,
    mkEntry `d4 .definition none]).size == 1

private def kindLabel : Kind → String
  | .theorem => "theorem"
  | .definition => "definition"

elab "assert_project_no_duplicate_declarations" : command => do
  let start ← IO.monoMsNow
  let entries ← collectEntries
  let collected ← IO.monoMsNow
  let duplicates := findDuplicates entries
  let duplicateCount := duplicates.size
  let finished ← IO.monoMsNow
  logInfo m!"Duplicate check: collection {collected - start} ms; matching {finished - collected} ms."
  unless duplicateCount == 0 do
    for duplicate in duplicates do
      logError m!"duplicate {kindLabel duplicate.kind}: {.ofConstName duplicate.left} and {.ofConstName duplicate.right}"
    throwError "found {duplicates.size} exact duplicate LeanCondensedMatter declaration pairs"
  logInfo m!"Checked {entries.size} user-facing source declarations; no exact duplicate theorem or definition pairs found."

assert_project_no_duplicate_declarations

end LeanCondensedMatter.CheckDuplicates
