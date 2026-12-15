import Lean
import LeanCondensedMatter
import Lean.Util.FoldConsts

open Lean Elab Command Meta

namespace LeanCondensedMatter.OperatorNormalFormAudit

/-!
Advisory audit of elaborated source declarations. Do not unfold called definitions,
rewrite theorem proofs, or ban heterogeneous compositions. Report candidates before
making the policy a required check. Identity checks are limited to direct algebraic
contexts; a general identity morphism is not itself a violation. Homogeneity is checked with
reducible transparency: the advisory audit does not unfold ordinary definitions merely to decide
whether two operator spaces admit the same algebraic notation.
-/

private def mapType (e : Expr) : Bool :=
  e.getAppFn.constName? == some `LinearMap ||
  e.getAppFn.constName? == some `ContinuousLinearMap

private def composition (e : Expr) : Bool :=
  e.getAppFn.constName? == some `LinearMap.comp ||
  e.getAppFn.constName? == some `ContinuousLinearMap.comp

private def adjoint (e : Expr) : Bool :=
  e.getAppFn.constName? == some `LinearMap.adjoint ||
  e.getAppFn.constName? == some `ContinuousLinearMap.adjoint

private def identity (e : Expr) : Bool :=
  e.getAppFn.constName? == some `LinearMap.id ||
  e.getAppFn.constName? == some `ContinuousLinearMap.id

private def algebraicOperation (e : Expr) : Bool :=
  #[`HMul.hMul, `Mul.mul, `HPow.hPow, `Pow.pow, `Star.star].any
    fun name => e.getAppFn.constName? == some name

private def candidateConstants : Array Name := #[
  `LinearMap.comp, `ContinuousLinearMap.comp,
  `LinearMap.adjoint, `ContinuousLinearMap.adjoint,
  `LinearMap.id, `ContinuousLinearMap.id]

private def hasCandidate (e : Expr) : Bool :=
  e.getUsedConstants.any fun name => candidateConstants.contains name

private def homogeneousComposition (e : Expr) : MetaM Bool := withCurrHeartbeats do
  let args := e.getAppArgs
  if args.size < 2 then return false
  let resultType ← withReducible do whnf (← inferType e)
  unless mapType resultType do return false
  let leftType ← withReducible do whnf (← inferType args[args.size - 2]!)
  unless mapType leftType do return false
  unless ← withReducible (isDefEq leftType resultType) do return false
  let rightType ← withReducible do whnf (← inferType args.back!)
  unless mapType rightType do return false
  unless ← withReducible (isDefEq rightType resultType) do return false
  -- A homogeneous semilinear composition need not carry the usual operator product.
  return (← synthInstance? (← mkAppM ``Mul #[resultType])).isSome

private def homogeneousAdjoint (e : Expr) : MetaM Bool := withCurrHeartbeats do
  -- Mathlib's adjoints are bundled equivalences, not bare function applications.
  -- Their two map-space parameters encode the source and target of the equivalence.
  let ty ← withReducible do whnf (← inferType e)
  let spaces := ty.getAppArgs.filter mapType
  unless spaces.size == 2 do return false
  unless ← withReducible (isDefEq spaces[0]! spaces[1]!) do return false
  return (← synthInstance? (← mkAppM ``Star #[spaces[0]!])).isSome

private def identityInAlgebraicContext (e : Expr) : Bool :=
  let args := e.getAppArgs
  if algebraicOperation e then args.any identity
  else if e.getAppFn.constName? == some `Eq && args.size == 3 then
    (identity args[1]! && algebraicOperation args[2]!) ||
    (identity args[2]! && algebraicOperation args[1]!)
  else false

-- Open all binders before type inference. Traverse each application spine once,
-- and do not reduce terms or the bodies of referenced constants.
private partial def scan (e : Expr) : MetaM (Array String) := do
  match e with
  | .app .. =>
      let mut findings := #[]
      if composition e && (← homogeneousComposition e) then
        findings := findings.push "homogeneous composition: prefer *"
      if adjoint e && (← homogeneousAdjoint e) then
        findings := findings.push "homogeneous adjoint: prefer star"
      if identityInAlgebraicContext e then
        findings := findings.push "identity in algebraic context: consider 1"
      findings := findings ++ (← scan e.getAppFn)
      for arg in e.getAppArgs do
        findings := findings ++ (← scan arg)
      return findings
  | .forallE name domain body bi | .lam name domain body bi =>
      let domainFindings ← scan domain
      withLocalDecl name bi domain fun param => do
        return domainFindings ++ (← scan (body.instantiate1 param))
  | .letE name type value body _ =>
      let outer ← scan type
      let valueFindings ← scan value
      withLetDecl name type value fun param => do
        return outer ++ valueFindings ++ (← scan (body.instantiate1 param))
  | .mdata _ body | .proj _ _ body => scan body
  | _ => return #[]

private def inspect (e : Expr) : MetaM (Array String) := do
  unless hasCandidate e do return #[]
  let findings ← scan e
  return findings.foldl (fun acc item => if acc.contains item then acc else acc.push item) #[]

section Tests

variable {H K : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

omit [CompleteSpace H] in
private theorem selfComp (A B : H →L[ℂ] H) : A.comp B = A * B := rfl

omit [CompleteSpace H] [CompleteSpace K] in
private theorem mixedComp (A : H →L[ℂ] K) (B : K →L[ℂ] H) :
    A.comp B = A.comp B := rfl

private theorem selfAdjoint (A : H →L[ℂ] H) : A.adjoint = star A := rfl

private theorem mixedAdjoint (A : H →L[ℂ] K) : A.adjoint = A.adjoint := rfl

omit [CompleteSpace H] in
private theorem algebraicIdentity (A : H →L[ℂ] H) :
    A * ContinuousLinearMap.id ℂ H = A * 1 := rfl

omit [CompleteSpace H] in
private theorem morphismIdentity :
    ContinuousLinearMap.id ℂ H = ContinuousLinearMap.id ℂ H := rfl

private theorem standardForms (A B : H →L[ℂ] H) :
    star (A * B) = star B * star A := star_mul A B

private noncomputable def bodyComp (A B : H →L[ℂ] H) : H →L[ℂ] H := A.comp B

private def submoduleComp (p : Submodule ℂ H) (A : H →ₗ[ℂ] H) : p →ₗ[ℂ] H :=
  A.comp p.subtype

run_cmd do
  for (name, expected) in #[
    (``selfComp, #["homogeneous composition: prefer *"]),
    (``mixedComp, #[]),
    (``selfAdjoint, #["homogeneous adjoint: prefer star"]),
    (``mixedAdjoint, #[]),
    (``algebraicIdentity, #["identity in algebraic context: consider 1"]),
    (``morphismIdentity, #[]),
    (``standardForms, #[])] do
    let info ← getConstInfo name
    let actual ← liftTermElabM <| inspect info.type
    unless actual == expected do
      throwError "operator normal-form regression: {name}, expected {expected}, got {actual}"
  let .defnInfo info ← getConstInfo ``bodyComp
    | throwError "missing body audit fixture"
  let actual ← liftTermElabM <| inspect info.value
  unless actual == #["homogeneous composition: prefer *"] do
    throwError "operator normal-form definition-body regression: {actual}"
  let .defnInfo restricted ← getConstInfo ``submoduleComp
    | throwError "missing submodule composition audit fixture"
  let actual ← liftTermElabM <| inspect restricted.value
  unless actual.isEmpty do
    throwError "operator normal-form submodule composition regression: {actual}"

end Tests

private def report : CommandElabM Unit := do
  let env ← getEnv
  let projectModules := env.allImportedModuleNames.map fun name =>
    name.getRoot == Name.mkSimple "LeanCondensedMatter"
  let owners := env.const2ModIdx
  let mut scanned : Nat := 0
  let mut findings : Array String := #[]
  for (name, info) in env.constants.toList do
    let some idx := owners.get? name | continue
    unless projectModules[idx.toNat]?.getD false do continue
    if ← liftCoreM <| isAutoDeclOrPrivate_Internal name then continue
    unless (← findDeclarationRanges? name).isSome do continue
    let body? := match info with
      | .defnInfo d =>
        if getReducibilityStatusCore env name == .instanceReducible then none else some d.value
      | _ => none
    scanned := scanned + 1
    -- Each declaration is an independent audit unit, not one proof shared by the repository.
    -- Keep the ordinary heartbeat limit for each unit even as the library grows.
    if hasCandidate info.type then
      let typeFindings ← liftTermElabM <| withCurrHeartbeats <| inspect info.type
      for finding in typeFindings do
        findings := findings.push s!"{name} [type]: {finding}"
    if let some body := body? then
      if hasCandidate body then
        let bodyFindings ← liftTermElabM <| withCurrHeartbeats <| inspect body
        for finding in bodyFindings do
          findings := findings.push s!"{name} [definition]: {finding}"
  if scanned == 0 then
    throwError "operator normal-form audit did not scan any project declarations"
  for finding in findings.qsort (fun a b => decide (a < b)) do
    logInfo m!"operator normal form candidate: {finding}"
  logInfo m!"Operator normal-form audit (advisory): {findings.size} findings across {scanned} source declarations."

run_cmd report

end LeanCondensedMatter.OperatorNormalFormAudit
