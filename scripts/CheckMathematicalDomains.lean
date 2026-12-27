import Lean
import Lean.Util.FoldConsts
import LeanCondensedMatter

open Lean Elab Command

namespace LeanCondensedMatter.DomainAudit

private def numeral? (e : Expr) : Option Nat :=
  let e := e.consumeMData
  if e.isAppOfArity `OfNat.ofNat 3 then e.appFn!.appArg!.rawNatLit?
  else e.rawNatLit?

private def natSub (e : Expr) : Bool :=
  e.isAppOfArity `Nat.sub 2 ||
    (e.isAppOfArity `HSub.hSub 6 && e.getAppArgs[0]!.isConstOf `Nat &&
      e.getAppArgs[1]!.isConstOf `Nat && e.getAppArgs[2]!.isConstOf `Nat) ||
    (e.isAppOfArity `Sub.sub 4 && e.getAppArgs[0]!.isConstOf `Nat)

private def negativeLiteral (e : Expr) : Bool :=
  e.isAppOfArity `Neg.neg 3 && (numeral? e.appArg!).getD 0 > 0

private def wrappedFin (e : Expr) : Bool := Id.run do
  unless e.isAppOfArity `OfNat.ofNat 3 do return false
  let ty := e.getAppArgs[0]!
  unless ty.isAppOfArity `Fin 1 do return false
  let some bound := numeral? ty.appArg! | return false
  let some value := numeral? e | return false
  return decide (bound ≤ value)

private def literalViolation (e : Expr) : Bool :=
  if wrappedFin e then true
  else if e.isAppOfArity `Int.toNat 1 || e.isAppOfArity `Real.sqrt 1 then
    negativeLiteral e.appArg!
  else if e.isAppOfArity `ENNReal.toReal 1 then e.appArg!.isAppOf `Top.top
  else if natSub e then
    match numeral? e.appFn!.appArg!, numeral? e.appArg! with
    | some a, some b => a < b
    | _, _ => false
  else
    (e.isAppOfArity `HDiv.hDiv 6 || e.isAppOfArity `Div.div 4 ||
      e.isAppOfArity `Nat.div 2 || e.isAppOfArity `Inv.inv 3 ||
      e.isAppOfArity `Nat.mod 2 || e.isAppOfArity `HMod.hMod 6 ||
      e.isAppOfArity `Real.log 1 || e.isAppOfArity `Nat.pred 1) &&
      numeral? e.appArg! == some 0

private def reviewOperation (e : Expr) : Bool :=
  natSub e ||
  (e.isAppOfArity `HDiv.hDiv 6 && e.getAppArgs[0]!.isConstOf `Nat) ||
  (e.isAppOfArity `Inv.inv 3 && e.getAppArgs[0]!.isAppOf `Matrix) ||
  (e.isAppOfArity `HPow.hPow 6 && numeral? e.appFn!.appArg! == some 0 &&
    numeral? e.appArg! == some 0) ||
  (e.isAppOfArity `Real.log 1 && e.appArg!.isAppOf `Neg.neg) ||
  (e.isAppOfArity `Filter.Tendsto 5 && e.appFn!.appArg!.isAppOf `Bot.bot)

-- A proof can legitimately use a fallback in a contradiction argument.
private def review (e : Expr) : Array Name :=
  e.foldConsts #[] fun n acc =>
    if #[`Nat.sub_eq_zero_of_le, `Nat.zero_sub, `Nat.zero_sub_one, `Nat.pred_zero, `div_zero, `inv_zero,
         `Module.finrank, `Nat.card, `Int.toNat, `Nat.div, `Function.invFun, `Filter.limUnder,
         `Filter.tendsto_bot, `Real.log_neg_eq_log, `Real.log_abs, `ENNReal.toReal,
         `Real.log_zero, `Real.sqrt_eq_zero_of_nonpos, `ENNReal.toReal_top,
         `tsum_eq_zero_of_not_summable, `MeasureTheory.integral_undef,
         `deriv_zero_of_not_differentiableAt, `getElem!, `List.get!, `Array.get!].contains n
    then acc.push n else acc

section Tests

private def underflow : Nat := 0 - 1
private def signed : Int := 0 - 1
private def ordinary : Nat := 3 - 1
private def symbolic (n : Nat) := n - 1
private def zeroDiv (n : Nat) := n / 0
private def wrapped : Fin 3 := 3
private def inRange : Fin 3 := 2
private def clipped := Int.toNat (-2)
private def nonnegative := Int.toNat 2
private def zeroMod (n : Nat) := n % 0
private def quotient (n : Nat) := n / 2
private def zeroPower := (0 : Nat) ^ 0
private theorem boundary (n : Nat) : 0 - n = 0 := Nat.zero_sub n

run_cmd do
  for (name, expected) in #[
      (``underflow, true), (``signed, false), (``ordinary, false),
      (``symbolic, false), (``zeroDiv, true), (``wrapped, true), (``inRange, false),
      (``clipped, true), (``nonnegative, false), (``zeroMod, true),
      (``quotient, false), (``zeroPower, false)] do
    let .defnInfo d ← getConstInfo name | throwError "missing fixture {name}"
    unless (d.value.find? literalViolation).isSome == expected do
      throwError "unexpected domain classification for {name}"
  for name in #[``quotient, ``zeroPower, ``symbolic] do
    let .defnInfo d ← getConstInfo name | throwError "missing fixture {name}"
    unless (d.value.find? reviewOperation).isSome do
      throwError "missing domain review for {name}"
  let .thmInfo t ← getConstInfo ``boundary | throwError "missing theorem fixture"
  unless (review t.value).contains `Nat.zero_sub && (t.type.find? natSub).isSome do
    throwError "missed natural subtraction or its proof dependency"

end Tests

run_cmd do
  let env ← getEnv
  let modules := env.allImportedModuleNames.map fun n => n.getRoot == `LeanCondensedMatter
  let mut count : Nat := 0
  for (name, info) in env.constants.toList do
    let some idx := env.const2ModIdx.get? name | continue
    unless modules[idx.toNat]?.getD false do continue
    let some loc ← findDeclarationRanges? name | continue
    count := count + 1
    let mut terms := #[("type", info.type)]
    match info with
    | .defnInfo d => terms := terms.push ("definition", d.value)
    | .opaqueInfo d => terms := terms.push ("opaque", d.value)
    | .thmInfo t => terms := terms.push ("proof", t.value)
    | _ => pure ()
    let site := s!"{env.header.moduleNames[idx.toNat]!}:{loc.range.pos.line} {name}"
    for (part, term) in terms do
      if let some bad := term.find? literalViolation then
        if part == "proof" then
          logInfo m!"{site} [proof] review literal outside domain: {bad}"
        else
          logError m!"{site} [{part}] literal outside domain: {bad}"
      else if part != "proof" then
        if let some op := term.find? reviewOperation then
          logInfo m!"{site} [{part}] review domain of {op.getAppFn}"
      let deps := review term
      unless deps.isEmpty do
        logInfo m!"{site} [{part}] review domain dependencies: {deps}"
  if count == 0 then throwError "no project declarations scanned"
  logInfo m!"Mathematical domains: scanned {count} declarations."

end LeanCondensedMatter.DomainAudit
