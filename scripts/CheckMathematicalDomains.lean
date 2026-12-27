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

-- A zero-context hunk gives the new line interval. A pure deletion at line n
-- affects a declaration only when the gap between n and n+1 lies inside it.
private def overlaps (first last start count : Nat) : Bool :=
  if count == 0 then first ≤ start && start < last
  else start ≤ last && first < start + count

private def edited (patch : String) (first last : Nat) : IO Bool := do
  for line in patch.splitOn "\n" do
    unless line.startsWith "@@ " do continue
    let some field := (line.splitOn " ")[2]? | throw <| IO.userError line
    let fields := (field.drop 1).toString.splitOn ","
    let some start := fields.head?.bind String.toNat? | throw <| IO.userError line
    let some count := (fields[1]?.getD "1").toNat? | throw <| IO.userError line
    if overlaps first last start count then return true
  return false

private def justified (doc : String) : Bool :=
  (doc.splitOn "\n").any fun line =>
    let line := line.trimAscii.toString
    let marker := "Domain justification:"
    line.startsWith marker && !(line.drop marker.length).trimAscii.isEmpty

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
  unless (← edited "@@ -1 +5 @@\n@@ -7,2 +9,0 @@" 5 6) &&
      (← edited "@@ -7,2 +9,0 @@" 8 10) &&
      !(← edited "@@ -7,2 +9,0 @@" 8 9) &&
      !(← edited "@@ -4 +1,4 @@" 5 8) &&
      justified "Domain justification: h proves the bound." &&
      !justified "Domain justification:   " do
    throwError "domain review scope regression"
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
  let base ← IO.getEnv "DOMAIN_BASE"
  let mut patches : Std.HashMap String String := {}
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
    let mut findings : Array String := #[]
    for (part, term) in terms do
      if let some bad := term.find? literalViolation then
        if part == "proof" then
          findings := findings.push s!"proof uses out-of-domain {bad.getAppFn.constName?.getD .anonymous}"
        else
          logError m!"{site} [{part}] literal outside domain: {bad}"
      else if part != "proof" then
        if let some op := term.find? reviewOperation then
          findings := findings.push s!"{part} uses {op.getAppFn.constName?.getD .anonymous}"
      let deps := review term
      unless deps.isEmpty do
        findings := findings.push s!"{part} dependencies {deps}"
    if findings.isEmpty then continue
    let msg := s!"{site}: {String.intercalate "; " findings.toList}"
    if let some base := base then
      let path := (env.header.moduleNames[idx.toNat]!.toString.replace "." "/") ++ ".lean"
      unless patches.contains path do
        let patch ← IO.Process.run {cmd := "git", args := #["diff", "--no-color", "--no-renames",
          "--no-ext-diff", "--no-textconv", "-U0", base, "--", path]}
        patches := patches.insert path patch
      unless ← edited patches[path]! loc.range.pos.line loc.range.endPos.line do
        logInfo m!"Unchanged domain candidate: {msg}"
        continue
    if justified ((← findDocString? env name).getD "") then
      logInfo m!"Documented domain candidate: {msg}"
    else
      logError m!"{msg}. Prove the domain condition and explain it in the declaration docstring with 'Domain justification: …'."
  if count == 0 then throwError "no project declarations scanned"
  logInfo m!"Mathematical domains: scanned {count} declarations."

end LeanCondensedMatter.DomainAudit
