import Lean
import Lean.Util.FoldConsts
import Mathlib.Analysis.SpecialFunctions.Log.Summable
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.FieldSimp.Lemmas
import LeanCondensedMatter

open Lean Elab Command Meta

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
  (e.isAppOfArity `HPow.hPow 6 && numeral? e.appFn!.appArg! == some 0 &&
    numeral? e.appArg! == some 0) ||
  (e.isAppOfArity `Real.log 1 && e.appArg!.isAppOf `Neg.neg) ||
  (e.isAppOfArity `Filter.Tendsto 5 && e.appFn!.appArg!.isAppOf `Bot.bot)

-- A direct reference to a fallback lemma is an error throughout the library.
private def forbiddenDependency (n : Name) : Bool :=
  #[`Nat.sub_eq_zero_of_le, `Real.log_neg_eq_log, `Real.log_abs,
    `tsum_eq_zero_of_not_summable, `Function.invFun, `Filter.limUnder,
    `Nat.zero_sub, `Nat.zero_sub_one, `Nat.pred_zero, `div_zero, `inv_zero,
    `Filter.tendsto_bot, `Real.log_zero, `Real.sqrt_eq_zero_of_nonpos,
    `ENNReal.toReal_top, `MeasureTheory.integral_undef, `Matrix.nonsing_inv_apply_not_isUnit,
    `tprod_eq_one_of_not_multipliable, `intervalIntegral.integral_undef,
    `MeasureTheory.integral_of_not_completeSpace, `fderiv_zero_of_not_differentiableAt,
    `deriv_zero_of_not_differentiableAt, `getElem!, `List.get!, `Array.get!].contains n

private def review (e : Expr) : Array Name :=
  e.foldConsts #[] fun n acc => if forbiddenDependency n then acc.push n else acc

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

-- Use referenced theorems and proof fields of structures already present.
-- A projection must mention the accessed field in its conclusion.
private def analyticResult (t : Expr) : Bool :=
  #[`Summable, `Multipliable, `MeasureTheory.Integrable, `IntervalIntegrable,
    `DifferentiableAt].contains (t.getAppFn.constName?.getD .anonymous)

private def boundResult (t : Expr) : Bool :=
  analyticResult t ||
  #[`LE.le, `Nat.le, `Ne, `LT.lt, `Even, `Dvd.dvd, `IsUnit, `Module.Finite].contains (t.getAppFn.constName?.getD .anonymous)

private def boundLemmas (env : Environment) (e : Expr) : Array Name :=
  e.foldConsts #[] fun n acc =>
    match env.find? n with
    | some (.thmInfo t) => if boundResult t.type.getForallBody then acc.push n else acc
    | _ => Id.run do
      let some s := env.getProjectionStructureName? n | return acc
      let some info := getStructureInfo? env s | return acc
      let mut out := acc
      for field in info.fieldNames do
        let some proj := getProjFnForField? env s field | continue
        let some c := env.find? proj | continue
        let r := c.type.getForallBody
        if boundResult r && (r.find? (·.isConstOf n)).isSome then out := out.push proj
      return out

private theorem nfEmptyNe {K : Type*} [GroupWithZero K] :
    Mathlib.Tactic.FieldSimp.NF.eval (M := K) [] ≠ 0 := by
  rw [← Mathlib.Tactic.FieldSimp.NF.one_eq_eval K]
  exact one_ne_zero

private theorem diffNe {K : Type*} [Field K] {x y : K} (h : x ≠ y) : x - y ≠ 0 :=
  sub_ne_zero.mpr h

private theorem reversedDiffNe {K : Type*} [Field K] {x y : K} (h : y ≠ x) : x - y ≠ 0 :=
  sub_ne_zero.mpr h.symm

open QuantumTheory.Transport in
private theorem regulatorParameterNe (x : ℝ) {γ : ℝ} (h : γ ≠ 0) :
    spectralParameterOfRegulator x γ ≠ 0 := by
  simpa only [Complex.ofReal_zero, sub_zero] using
    spectralParameterOfRegulator_sub_real_ne_zero x γ 0 h

open QuantumTheory.Transport in
private theorem parameterNe (s : SpectralSide) (x : ℝ) {γ : ℝ} (h : γ ≠ 0) :
    spectralParameter s x γ ≠ 0 :=
  regulatorParameterNe x (s.regulator_ne_zero h)

open QuantumTheory.Transport in
private theorem shiftedParameterNe (s : SpectralSide) (x y : ℝ) {γ : ℝ} (h : γ ≠ 0) :
    spectralParameter s x γ - (y : ℂ) ≠ 0 :=
  spectralParameterOfRegulator_sub_real_ne_zero x _ y (s.regulator_ne_zero h)

private theorem scatteringRateNe {ħ γ : ℝ} (hħ : ħ ≠ 0) (hγ : γ ≠ 0) :
    QuantumTheory.scatteringRateOfDamping ħ γ hħ ≠ 0 :=
  div_ne_zero (mul_ne_zero two_ne_zero hγ) hħ

private theorem planckNe {x : ℝ} (hx : x ≠ 0) :
    QuantumTheory.planckConstantFromReduced x ≠ 0 :=
  mul_ne_zero (mul_ne_zero two_ne_zero Real.pi_ne_zero) hx

private theorem evenDvd {n : ℕ} (h : Even n) : 2 ∣ n := even_iff_two_dvd.mp h

section Multiplicity
open ContinuousLinearMap
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {T : H →L[ℂ] H} {μ : {ν : ℝ // ν ≠ 0}}

-- The nonzero eigenspace is closed even when the ambient space is incomplete.
open Module End in
private theorem compactMultiplicity (hT : IsCompactOperator T) :
    Module.Finite ℂ (Module.End.eigenspace (T : H →ₗ[ℂ] H) (μ.1 : ℂ)) := by
  have hc : IsClosed (eigenspace T.toLinearMap (μ.1 : ℂ) : Set H) := by
    have he : (eigenspace T.toLinearMap (μ.1 : ℂ) : Set H) =
        {x : H | T x = (μ.1 : ℂ) • x} := Set.ext fun _ => mem_eigenspace_iff
    rw [he]
    exact isClosed_eq T.continuous (continuous_const.smul continuous_id)
  have hμ := Complex.ofReal_ne_zero.mpr μ.2
  replace hT := hT.restrict
    ((mem_invtSubmodule_iff_forall_mem_of_mem _).mp
      (eigenspace_mem_invtSubmodule T.toLinearMap (μ.1 : ℂ))) hc
  rw [restrict_eigenspace, LinearMap.coe_smul, IsCompactOperator.smul_iff₀ hμ] at hT
  exact FiniteDimensional.of_isCompactOperator_id hT

variable [CompleteSpace H]

omit [CompleteSpace H] in
private theorem hsSeries {ι : Type*} (d : HilbertBasis ι ℂ H)
    {S : H →L[ℂ] H} (hS : IsHilbertSchmidtWrt d S) (hT : IsHilbertSchmidtWrt d T) :
    Summable fun i => inner ℂ (S (d i)) (T (d i)) :=
  Summable.of_norm (summable_norm_inner_and_tsum_le_of_hasSum_norm_sq (𝕜 := ℂ)
    hS.hasSum hT.hasSum).1

private theorem hsSeriesOfClass {ι : Type*} (d : HilbertBasis ι ℂ H)
    {S : H →L[ℂ] H} (hS : IsHilbertSchmidt S) (hT : IsHilbertSchmidt T) :
    Summable fun i => inner ℂ (S (d i)) (T (d i)) :=
  hsSeries d (hS.hasSum_norm_sq_apply d).summable (hT.hasSum_norm_sq_apply d).summable

private theorem traceSeries {ι : Type*} (d : HilbertBasis ι ℂ H) (hT : IsTraceClass T) :
    Summable fun i => inner ℂ (d i) (T (d i)) :=
  (hT.hasSum_trace d).summable

private theorem traceMultiplicity (hT : IsTraceClass T) :
    Module.Finite ℂ (Module.End.eigenspace (T : H →ₗ[ℂ] H) (μ.1 : ℂ)) :=
  compactMultiplicity (μ := μ) hT.isCompact

private theorem densityMultiplicity {ρ : QuantumTheory.DensityOperator H} :
    Module.Finite ℂ (Module.End.eigenspace (ρ.op : H →ₗ[ℂ] H) (μ.1 : ℂ)) :=
  compactMultiplicity (μ := μ) ρ.isTraceClass.isCompact

private theorem entropyTrace (ρ : QuantumTheory.DensityOperator H)
    (h : IsTraceClass (QuantumTheory.entropyOp ρ)) :
    QuantumTheory.vonNeumannEntropy ρ ≠ ⊤ := by
  rw [QuantumTheory.vonNeumannEntropy_eq_ofReal_entropyOp_realTrace ρ h]
  exact ENNReal.ofReal_ne_top

private theorem entropyFinite [FiniteDimensional ℂ H] (ρ : QuantumTheory.DensityOperator H) :
    QuantumTheory.vonNeumannEntropy ρ ≠ ⊤ :=
  entropyTrace ρ (isTraceClass_of_finiteDimensional _)

end Multiplicity

private theorem matrixUnit {R ι : Type*} [CommRing R] [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι R} (h : IsUnit A.det) : IsUnit A :=
  (Matrix.isUnit_iff_isUnit_det A).mpr h

private theorem matrixFieldUnit {K ι : Type*} [Field K] [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι K} (h : A.det ≠ 0) : IsUnit A :=
  matrixUnit (isUnit_iff_ne_zero.mpr h)

private theorem squareOneNe {x : ℝ} (h : x ^ 2 = 1) : x ≠ 0 := by
  intro hx
  simp [hx] at h

private theorem ioiValueNe (x : Set.Ioi (0 : ℝ)) : (x : ℝ) ≠ 0 := x.2.ne'

private theorem castPos {n : ℕ} (h : n ≠ 0) : 0 < (n : ℝ) :=
  Nat.cast_pos.mpr (Nat.pos_of_ne_zero h)

private theorem remainingCastNonneg {m n : ℕ} (h : n ≤ m) : 0 ≤ (m : ℝ) - n :=
  sub_nonneg.mpr (Nat.cast_le.mpr h)

private theorem sqGapNonneg {m E : ℝ} (h : |m| ≤ E) : 0 ≤ E ^ 2 - m ^ 2 :=
  sub_nonneg.mpr (sq_le_sq.mpr (h.trans (le_abs_self _)))

private theorem sqGapStrict {u v : ℝ} (h : |v| < |u|) : 0 ≤ u ^ 2 - v ^ 2 :=
  sub_nonneg.mpr (sq_lt_sq.mpr h).le

private theorem sqGapAbove {m E : ℝ} (h : |m| < E) : 0 ≤ E ^ 2 - m ^ 2 :=
  sqGapNonneg h.le

private theorem sqGapOrdered {u v : ℝ} (hv : 0 ≤ v) (h : v < u) : 0 ≤ u ^ 2 - v ^ 2 :=
  sub_nonneg.mpr ((sq_le_sq₀ hv (hv.trans h.le)).mpr h.le)

open MeasureTheory in
private theorem sqMass {α E : Type*} [MeasurableSpace α] [NormedAddCommGroup E]
    {μ : Measure α} {f : α → E} (hf : MemLp f 2 μ) :
    Integrable (fun x => ‖f x‖ ^ 2) μ :=
  hf.integrable_norm_pow (by decide)

-- The operator norm is scoped. Specialize while that instance is available
-- so proof search checks the same norm and measure as the MemLp hypothesis.
open MeasureTheory in
open scoped Matrix.Norms.Operator in
private theorem sqMatrixMass {α ι : Type*} [MeasurableSpace α] [Fintype ι]
    {μ : Measure α} {f : α → Matrix ι ι ℂ} (hf : MemLp f 2 μ) :
    Integrable (fun x => ‖f x‖ ^ 2) μ :=
  sqMass hf

open MeasureTheory in
private theorem sqMassReal {α E : Type*} [MeasurableSpace α] [NormedAddCommGroup E]
    {μ : Measure α} {f : α → E} (hf : MemLp f 2 μ) :
    Integrable (fun x => ‖f x‖ ^ (2 : ℝ)) μ := by
  simpa only [Real.rpow_two] using sqMass hf

open MeasureTheory in
private theorem sqIntegralNonneg {α : Type*} [MeasurableSpace α] {μ : Measure α} {f : α → ℝ} :
    0 ≤ ∫ x, f x ^ 2 ∂μ :=
  integral_nonneg fun _ => sq_nonneg _

private theorem realLowerPos {a b : ℝ} (hab : a ≤ b) (ha : 0 < a) : 0 < b :=
  ha.trans_le hab

private theorem maxOneLowerPos {a b : ℝ} (h : max 1 a ≤ b) : 0 < b :=
  zero_lt_one.trans_le ((le_max_left _ _).trans h)

private theorem expLowerPos {u q : ℝ} (h : Real.exp u ≤ q) : 0 < q :=
  (Real.exp_pos _).trans_le h

private theorem normPositive {E : Type*} [NormedAddCommGroup E] {x : E} (h : x ≠ 0) :
    0 < ‖x‖ := norm_pos_iff.mpr h

private theorem thermalGapNe {β ε : ℝ} (h : 0 < β * ε) : 1 - Real.exp (-β * ε) ≠ 0 :=
  sub_ne_zero.mpr (ne_of_gt <| Real.exp_lt_one_iff.mpr (by rwa [neg_mul, neg_lt_zero]))

private theorem realPosNe {x : ℝ} (h : 0 < x) : x ≠ 0 := h.ne'

private theorem fourNe {K : Type*} [Field K] [NeZero (2 : K)] : (4 : K) ≠ 0 := by
  rw [show (4 : K) = (2 : K) ^ 2 by ring]
  exact pow_ne_zero 2 (NeZero.ne _)

private theorem negNe {K : Type*} [Field K] {x : K} (h : x ≠ 0) : -x ≠ 0 :=
  neg_ne_zero.mpr h

private theorem starNe {x : ℂ} (h : x ≠ 0) : star x ≠ 0 := star_ne_zero.mpr h

private theorem conjNe {x : ℂ} (h : x ≠ 0) : starRingEnd ℂ x ≠ 0 :=
  star_ne_zero.mpr h

private theorem rawNe {K : Type*} [Field K] [CharZero K] {n : ℕ} (h : n ≠ 0) :
    (Nat.rawCast n : K) ≠ 0 := Nat.cast_ne_zero.mpr h

-- Normalization by ring and field_simp uses raw casts even for small
-- constants. The characteristic can be arbitrary when the instance is given.
private theorem rawTwoNe {K : Type*} [Field K] [NeZero (2 : K)] :
    (Nat.rawCast 2 : K) ≠ 0 := by
  change ((2 : ℕ) : K) ≠ 0
  simpa using (NeZero.ne (2 : K))

private theorem rawOneNe {K : Type*} [Field K] :
    (Nat.rawCast 1 : K) ≠ 0 := by
  change ((1 : ℕ) : K) ≠ 0
  simp

private theorem rawNegOneNe {K : Type*} [Field K] :
    (Int.rawCast (Int.negOfNat 1) : K) ≠ 0 := by
  change ((-1 : ℤ) : K) ≠ 0
  simp

private theorem castFactorialNe {K : Type*} [Field K] [CharZero K] (n : ℕ) :
    (n.factorial : K) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero

private theorem castSizeNe {K : Type*} [Field K] [CharZero K] (n : ℕ) [NeZero n] :
    (n : K) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)

private theorem positiveMemberNe {x : ℝ} (h : x ∈ Set.Ioi (0 : ℝ)) : x ≠ 0 :=
  (show 0 < x from h).ne'

private theorem puncturedMemberNe {K : Type*} [Zero K] {x : K}
    (h : x ∈ ({0} : Set K)ᶜ) : x ≠ 0 := h

-- Real arithmetic can be unfolded to its Cauchy completion in a proof.
private theorem cauchyNe {x : ℝ} (h : x ≠ 0) : x.cauchy ≠ 0 :=
  fun e => h (Real.ext_cauchy e)

private theorem realCastNe {x : ℝ} (h : x ≠ 0) : (x : ℂ) ≠ 0 :=
  Complex.ofReal_ne_zero.mpr h

private theorem algebraMapNe {x : ℝ} (h : x ≠ 0) : algebraMap ℝ ℂ x ≠ 0 :=
  realCastNe h

private theorem naturalCastNe {K : Type*} [Field K] [CharZero K] {n : ℕ}
    (h : n ≠ 0) : (n : K) ≠ 0 := Nat.cast_ne_zero.mpr h

private theorem absNe {x : ℝ} (h : x ≠ 0) : |x| ≠ 0 := abs_ne_zero.mpr h

private theorem normNe {z : ℂ} (h : z ≠ 0) : ‖z‖ ≠ 0 :=
  norm_ne_zero_iff.mpr h

private theorem normSqNe {z : ℂ} (h : z ≠ 0) : Complex.normSq z ≠ 0 :=
  (Complex.normSq_pos.mpr h).ne'

private theorem sqrtNe {x : ℝ} (h : 0 < x) : Real.sqrt x ≠ 0 :=
  (Real.sqrt_pos.mpr h).ne'

private theorem sqSumLeft {x y : ℝ} (h : x ≠ 0) : x ^ 2 + y ^ 2 ≠ 0 := by
  positivity

private theorem sqSumRight {x y : ℝ} (h : y ≠ 0) : x ^ 2 + y ^ 2 ≠ 0 := by
  positivity

private theorem sqSumGap {x y : ℝ} (h : |y| < x) : x ^ 2 + y ^ 2 ≠ 0 :=
  sqSumLeft ((abs_nonneg y).trans_lt h).ne'

private theorem weightedSqSumGap {x y c : ℝ} (h : |y| < x) (hc : 0 ≤ c) :
    x ^ 2 + c * y ^ 2 ≠ 0 := by
  have hx := (abs_nonneg y).trans_lt h
  positivity

private theorem absLtNe {x y : ℝ} (h : |y| < x) : x ≠ 0 :=
  ((abs_nonneg y).trans_lt h).ne'

private theorem exceedsNonneg {x y : ℝ} (h : ¬ x ≤ y) (hy : 0 ≤ y) : x ≠ 0 :=
  (hy.trans_lt (lt_of_not_ge h)).ne'

private theorem weightedSqSumLeft {x y c : ℝ} (hx : x ≠ 0) (hc : 0 ≤ c) :
    x ^ 2 + c * y ^ 2 ≠ 0 := by
  positivity

private theorem complexSqSumLeft {x y : ℝ} (hx : x ≠ 0) :
    (x : ℂ) ^ 2 + (y : ℂ) ^ 2 ≠ 0 := by
  exact_mod_cast sqSumLeft (y := y) hx

private theorem complexSqSumRight {x y : ℝ} (hy : y ≠ 0) :
    (x : ℂ) ^ 2 + (y : ℂ) ^ 2 ≠ 0 := by
  exact_mod_cast sqSumRight (x := x) hy

private theorem complexProductWidthNe {x a b : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) :
    (x : ℂ) ^ 2 + ((a : ℂ) * (b : ℂ)) ^ 2 ≠ 0 := by
  simpa only [Complex.ofReal_mul] using complexSqSumRight (x := x) (mul_ne_zero ha hb)

private theorem complexWeightedSqSumLeft {x y : ℝ} (hx : x ≠ 0) :
    (x : ℂ) ^ 2 + 3 * (y : ℂ) ^ 2 ≠ 0 := by
  exact_mod_cast weightedSqSumLeft (y := y) (c := 3) hx (by norm_num)

private theorem complexWeightedSqSumRightFactor {x y : ℝ} (hx : x ≠ 0) :
    (x : ℂ) ^ 2 + (y : ℂ) ^ 2 * 3 ≠ 0 := by
  rw [mul_comm]
  exact complexWeightedSqSumLeft hx

private theorem metallicSqSum {x y : ℝ} (h : y ^ 2 < x ^ 2) :
    x ^ 2 + y ^ 2 ≠ 0 :=
  (add_pos_of_pos_of_nonneg ((sq_nonneg y).trans_lt h) (sq_nonneg y)).ne'

private theorem fourAddSqNe (x : ℝ) : 4 + (x : ℂ) ^ 2 ≠ 0 := by
  exact_mod_cast (show (4 : ℝ) + x ^ 2 ≠ 0 by positivity)

private theorem sqAddNonneg {x y : ℝ} (hx : 0 < x) (hy : 0 ≤ y) :
    x ^ 2 + y ≠ 0 := (add_pos_of_pos_of_nonneg (sq_pos_of_pos hx) hy).ne'

private theorem offsetNe {x y : ℝ} (h : x ≠ 0) :
    (x : ℂ) + (y : ℂ) * Complex.I ≠ 0 := by
  intro he
  exact h (by simpa using congrArg Complex.re he)

private theorem separatedNe {f : ℝ → ℝ} {x a b δ : ℝ}
    (hx : x ∈ Set.Icc a b) (hs : ∀ p ∈ Set.Icc a b, δ ≤ |f p|) (hd : 0 < δ) : f x ≠ 0 :=
  abs_pos.mp (hd.trans_le (hs x hx))

private theorem rateAddNe {x y : ℝ} (h : x ≠ 0) :
    (x : ℂ) + Complex.I * (y : ℂ) ≠ 0 := by
  intro he
  exact h (by simpa using congrArg Complex.re he)

private theorem rateSubNe {x y : ℝ} (h : x ≠ 0) :
    (x : ℂ) - Complex.I * (y : ℂ) ≠ 0 := by
  intro he
  exact h (by simpa using congrArg Complex.re he)

private theorem widthAddNe {x y : ℝ} (h : y ≠ 0) :
    (x : ℂ) + (y : ℂ) * Complex.I ≠ 0 := by
  intro he
  exact h (by simpa using congrArg Complex.im he)

private theorem widthSubNe {x y : ℝ} (h : y ≠ 0) :
    (x : ℂ) - (y : ℂ) * Complex.I ≠ 0 := by
  intro he
  exact h (by simpa using congrArg Complex.im he)

private theorem realAddINe (d : ℝ) : (d : ℂ) + Complex.I ≠ 0 := by
  intro h
  simpa using congrArg Complex.im h

private theorem realCastSubNe {a b : ℝ} (h : a ≠ b) : (a : ℂ) - (b : ℂ) ≠ 0 :=
  sub_ne_zero.mpr (Complex.ofReal_injective.ne h)

private theorem realAddComplexNe {d : ℝ} {z : ℂ} (hz : z.im ≠ 0) : (d : ℂ) + z ≠ 0 := by
  intro he
  apply hz
  simpa using congrArg Complex.im he

private theorem negRealAddComplexNe {d : ℝ} {z : ℂ} (hz : z.im ≠ 0) :
    -(d : ℂ) + z ≠ 0 := by
  simpa using realAddComplexNe (d := -d) hz

private theorem shiftedWidthNe {d γ e : ℝ} (hγ : γ ≠ 0) :
    (d : ℂ) + (γ : ℂ) * Complex.I - (e : ℂ) ≠ 0 := by
  intro he
  apply hγ
  simpa using congrArg Complex.im he

private theorem widthImagNe {γ : ℝ} (hγ : γ ≠ 0) :
    ((γ : ℂ) * Complex.I).im ≠ 0 := by simpa using hγ

private theorem negImagNe {z : ℂ} (h : z.im ≠ 0) : (-z).im ≠ 0 :=
  neg_ne_zero.mpr h

private theorem realSumAddComplexNe {a b : ℝ} {z : ℂ} (hz : z.im ≠ 0) :
    (a : ℂ) + (b : ℂ) + z ≠ 0 := by
  simpa only [Complex.ofReal_add] using realAddComplexNe (d := a + b) hz

private theorem rateAddNegNe {x y : ℝ} (hx : x ≠ 0) :
    (x : ℂ) + -(Complex.I * (y : ℂ)) ≠ 0 := by
  rw [← sub_eq_add_neg]
  exact rateSubNe hx

private theorem conjImagNe {z : ℂ} (h : z.im ≠ 0) : (starRingEnd ℂ z).im ≠ 0 := by
  rw [Complex.conj_im]
  exact neg_ne_zero.mpr h

private theorem complexSubRealNe {d : ℝ} {z : ℂ} (hz : z.im ≠ 0) : z - (d : ℂ) ≠ 0 := by
  intro he
  apply hz
  simpa using congrArg Complex.im he

private theorem diffAddComplexNe {a b : ℝ} {z : ℂ} (hz : z.im ≠ 0) :
    (a : ℂ) - (b : ℂ) + z ≠ 0 := by
  simpa using realAddComplexNe (d := a - b) hz

-- Decompose only expressions with a real offset and a provably nonzero imaginary part.
private theorem imagRealMulNe {a : ℝ} (ha : a ≠ 0) :
    (Complex.I * (a : ℂ)).im ≠ 0 := by simpa [Complex.mul_im] using ha

private theorem imagProductNe {a b : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) :
    (Complex.I * ((a : ℂ) * (b : ℂ))).im ≠ 0 := by
  simpa only [Complex.ofReal_mul] using imagRealMulNe (mul_ne_zero ha hb)

private theorem productImagNe {a b : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) :
    ((a : ℂ) * (b : ℂ) * Complex.I).im ≠ 0 := by
  rw [mul_comm _ Complex.I]
  exact imagProductNe ha hb

private theorem imagOffsetNe {a b : ℝ} {z : ℂ} (hz : z.im ≠ 0) :
    ((a : ℂ) * (b : ℂ) + z).im ≠ 0 := by simpa [Complex.mul_im] using hz

private theorem realAddImagNe {d a b : ℝ} (hd : d ≠ 0) :
    (d : ℂ) + Complex.I * ((a : ℂ) * (b : ℂ)) ≠ 0 := by
  intro he
  apply hd
  simpa [Complex.mul_im] using congrArg Complex.re he

private theorem regulatedNe {d a b c : ℝ} (ha : a ≠ 0) (hc : c ≠ 0) :
    (d : ℂ) + (a : ℂ) * (b : ℂ) + Complex.I * ((a : ℂ) * (c : ℂ)) ≠ 0 := by
  intro he
  apply mul_ne_zero ha hc
  simpa [Complex.mul_re, Complex.mul_im] using congrArg Complex.im he

private theorem imagShiftNe {a b c : ℝ} (ha : a ≠ 0) (hc : c ≠ 0) :
    (a : ℂ) * (b : ℂ) + Complex.I * ((a : ℂ) * (c : ℂ)) ≠ 0 := by
  simpa only [Complex.ofReal_zero, zero_add] using regulatedNe (d := 0) (b := b) ha hc

private theorem castNatSuccNe {K : Type*} [Field K] [CharZero K] (n : ℕ) :
    (n : K) + 1 ≠ 0 := by
  simpa only [Nat.cast_succ] using naturalCastNe (K := K) (Nat.succ_ne_zero n)

private theorem rangeLT {i n : ℕ} (h : i ∈ Finset.range n) : i < n :=
  Finset.mem_range.mp h

-- These implications use a local bound on the product of the two factors.
-- Do not chain them recursively into successively larger differences.
private theorem subPoleNe {d z : ℂ} (h : d ^ 2 - z ^ 2 ≠ 0) : z - d ≠ 0 := by
  intro he
  apply h
  rw [sub_eq_zero.mp he, sub_self]

private theorem addPoleNe {d z : ℂ} (h : d ^ 2 - z ^ 2 ≠ 0) : z + d ≠ 0 := by
  intro he
  apply h
  rw [eq_neg_of_add_eq_zero_left he, neg_sq, sub_self]

private theorem cardBound {α : Type*} {s : Finset α} (h : s ≠ ∅) : 1 ≤ s.card :=
  Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr h)

private theorem univCardBound {α : Type*} [Fintype α] [Nonempty α] :
    1 ≤ (Finset.univ : Finset α).card := Finset.one_le_card.mpr Finset.univ_nonempty

private theorem interCardBound {α : Type*} [DecidableEq α] (S T : Finset α) :
    (S ∩ T).card ≤ T.card := Finset.card_le_card Finset.inter_subset_right

private theorem memberCardBound {α : Type*} [DecidableEq α] {S : Finset α}
    {π : Finpartition S} {B : Finset α} (h : B ∈ π.parts) : 1 ≤ B.card :=
  Finset.one_le_card.mpr (π.nonempty_of_mem_parts h)

private theorem partCardBound {α : Type*} [DecidableEq α] {S : Finset α}
    {π : Finpartition S} (B : π.parts) : 1 ≤ B.val.card :=
  Finset.one_le_card.mpr (π.nonempty_of_mem_parts B.property)

private theorem indexBound {n : ℕ} (i : Fin n) : 0 < n := Nat.zero_lt_of_lt i.isLt

-- Apply nonzero rules to the actual expression. Each unresolved premise is
-- checked recursively, and the final term must pass the kernel.
private def nonzeroRules (target : Expr) : Array Name := Id.run do
  if target.isAppOf `Dvd.dvd then return #[``evenDvd]
  if target.isAppOfArity `LE.le 4 && target.getAppArgs[0]!.isConstOf `Real then
    let x := target.appArg!
    if x.isAppOf `HSub.hSub then
      if x.appFn!.appArg!.isAppOf `Nat.cast then return #[``remainingCastNonneg, `le_of_lt]
      return #[``sqGapStrict, ``sqGapOrdered, ``sqGapNonneg, ``sqGapAbove, `le_of_lt]
    if x.isAppOf `HDiv.hDiv then return #[`div_nonneg, `le_of_lt]
    if x.isAppOf `MeasureTheory.integral then return #[``sqIntegralNonneg, `MeasureTheory.integral_nonneg]
    if x.isAppOf `HMul.hMul then return #[`mul_nonneg, `le_of_lt]
    if x.isAppOf `HAdd.hAdd then return #[`add_nonneg, `le_of_lt]
    if x.isAppOf `HPow.hPow then return #[`sq_nonneg, `pow_nonneg, `le_of_lt]
    if x.isAppOf `Norm.norm then return #[`norm_nonneg]
    if x.isAppOf `ContinuousLinearMap.IsHilbertSchmidt.normSq then
      return #[`ContinuousLinearMap.IsHilbertSchmidt.normSq_nonneg]
    if x.isAppOf `ContinuousLinearMap.IsTraceClass.traceNorm then
      return #[`ContinuousLinearMap.IsTraceClass.traceNorm_nonneg]
    return #[`abs_nonneg, `le_of_lt]
  if target.isAppOfArity `LT.lt 4 && target.getAppArgs[0]!.isConstOf `Real &&
      numeral? target.appFn!.appArg! == some 0 then
    let x := target.appArg!
    if x.isAppOf `Real.exp then return #[`Real.exp_pos]
    if x.isAppOf `Nat.cast then return #[``castPos]
    if x.isAppOf `HDiv.hDiv then return #[`div_pos]
    if x.isAppOf `HMul.hMul then return #[`mul_pos]
    if x.isAppOf `Norm.norm then return #[``normPositive]
    if x.isAppOf `SecondQuantization.Common.canonicalPartitionFunction then
      return #[`SecondQuantization.Common.canonicalPartitionFunction_pos]
    if x.isAppOf `SecondQuantization.Common.grandCanonicalPartitionFunction then
      return #[`SecondQuantization.Common.grandCanonicalPartitionFunction_pos]
    if x.isAppOf `QuantumTheory.eigenbasisPartitionFunction then
      return #[`QuantumTheory.eigenbasisPartitionFunction_pos]
    if x.isAppOf `QuantumTheory.gibbsPartitionFunction then
      return #[`QuantumTheory.gibbsPartitionFunction_pos]
    if x.isAppOf `QuantumTheory.eigenbasisBoltzmannWeight then
      return #[`QuantumTheory.eigenbasisBoltzmannWeight_pos]
  unless target.isAppOfArity `Ne 3 do return #[]
  let x := target.appFn!.appArg!.consumeMData
  if target.appArg!.isAppOf `Top.top then
    return #[`ne_of_lt, `ENNReal.ofNat_ne_top, `ENNReal.natCast_ne_top, `ENNReal.ofReal_ne_top,
      `ENNReal.one_ne_top, `ENNReal.zero_ne_top, `ENNReal.mul_ne_top,
      `MeasureTheory.measure_ne_top, ``entropyFinite, ``entropyTrace]
  let mut rs : Array Name := #[]
  if numeral? x == some 4 then rs := rs.push ``fourNe
  if x.isAppOf `Units.val then rs := rs.push `Units.ne_zero
  if x.isAppOf `Star.star then rs := rs.push ``starNe
  if x.isAppOf `DFunLike.coe then rs := rs ++ #[``conjNe, ``normSqNe, ``algebraMapNe]
  if x.isAppOf `Norm.norm then rs := rs.push ``normNe
  if x.isAppOf `Real.sqrt then rs := rs.push ``sqrtNe
  if x.isAppOf `HAdd.hAdd && target.getAppArgs[0]!.isConstOf `Real then
    rs := rs ++ #[``metallicSqSum, ``sqSumGap, ``weightedSqSumGap, ``sqSumRight, ``sqSumLeft, ``weightedSqSumLeft, ``sqAddNonneg]
  if x.isAppOf `HAdd.hAdd && target.getAppArgs[0]!.isConstOf `Complex then
    rs := rs ++ #[``fourAddSqNe, ``complexWeightedSqSumRightFactor, ``complexWeightedSqSumLeft, ``complexSqSumLeft, ``complexSqSumRight, ``complexProductWidthNe,
      ``offsetNe, ``rateAddNe, ``widthAddNe, ``rateAddNegNe, ``realAddImagNe, ``regulatedNe, ``imagShiftNe, ``realAddComplexNe, ``realSumAddComplexNe,
      ``negRealAddComplexNe, ``diffAddComplexNe, ``realAddINe]
  if x.isAppOf `HSub.hSub && target.getAppArgs[0]!.isConstOf `Complex then
    rs := rs ++ #[``shiftedWidthNe, ``rateSubNe, ``widthSubNe, ``complexSubRealNe, ``realCastSubNe]
  if x.isAppOf `Complex.im then
    rs := rs ++ #[``conjImagNe, ``negImagNe, ``widthImagNe, ``imagRealMulNe, ``imagProductNe, ``productImagNe, ``imagOffsetNe]
  if x.isAppOf `HAdd.hAdd && numeral? x.appArg! == some 1 then rs := rs.push ``castNatSuccNe
  if x.isAppOf `Nat.rawCast then rs := rs ++ #[``rawOneNe, ``rawTwoNe, ``rawNe]
  if x.isAppOf `Int.rawCast then rs := rs.push ``rawNegOneNe
  if x.isAppOf `Inv.inv then rs := rs.push `inv_ne_zero
  if x.isAppOf `QuantumTheory.Transport.SpectralSide.regulator then
    rs := rs.push `QuantumTheory.Transport.SpectralSide.regulator_ne_zero
  if x.isAppOf `Neg.neg then rs := rs.push ``negNe
  if x.isAppOf `Mathlib.Tactic.FieldSimp.NF.eval then
    rs := rs ++ #[``nfEmptyNe, `Mathlib.Tactic.FieldSimp.NF.cons_ne_zero]
  if x.isAppOf `Complex.exp then rs := rs.push `Complex.exp_ne_zero
  if x.isAppOf `Real.exp then rs := rs.push `Real.exp_ne_zero
  if x.isAppOf `QuantumTheory.Transport.spectralParameterOfRegulator then rs := rs.push ``regulatorParameterNe
  if x.isAppOf `QuantumTheory.Transport.spectralParameter then rs := rs.push ``parameterNe
  if x.isAppOf `HSub.hSub && x.appFn!.appArg!.isAppOf `QuantumTheory.Transport.spectralParameter then
    rs := rs.push ``shiftedParameterNe
  if x.isAppOf `HSub.hSub && x.appFn!.appArg!.isAppOf `QuantumTheory.Transport.spectralParameterOfRegulator then
    rs := rs.push ``QuantumTheory.Transport.spectralParameterOfRegulator_sub_real_ne_zero
  if x.isAppOf `QuantumTheory.TwoBand.bandSign then rs := rs.push ``QuantumTheory.TwoBand.bandSign_ne_zero
  if x.isAppOf `QuantumTheory.Models.MassiveDirac.finiteCutoffContinuumBornDysonDenominator then
    rs := rs.push ``QuantumTheory.Models.MassiveDirac.finiteCutoffContinuumBornDysonDenominator_ne_zero
  if x.isAppOf `QuantumTheory.Models.MassiveDirac.finiteCutoffContinuumBornDysonRetardedAdvancedDenominatorProduct then
    rs := rs.push ``QuantumTheory.Models.MassiveDirac.finiteCutoffContinuumBornDysonRetardedAdvancedDenominatorProduct_ne_zero
  if x.isAppOf `QuantumTheory.Models.MassiveDirac.interbandEnergyGap then
    rs := rs.push ``QuantumTheory.Models.MassiveDirac.interbandEnergyGap_ne_zero
  if x.isAppOf `QuantumTheory.Models.RashbaExchange.interbandEnergyGap then
    rs := rs.push ``QuantumTheory.Models.RashbaExchange.interbandEnergyGap_ne_zero
  if x.isAppOf `QuantumTheory.scatteringRateOfDamping then rs := rs.push ``scatteringRateNe
  if x.isAppOf `QuantumTheory.planckConstantFromReduced then rs := rs.push ``planckNe
  if x.isAppOf `OfNat.ofNat then rs := rs ++ #[`OfNat.ofNat_ne_zero, `one_ne_zero]
  if x.isAppOf `OfNat.ofNat || x.isFVar then rs := rs.push `NeZero.ne
  if x.isAppOf `HMul.hMul then rs := rs.push `mul_ne_zero
  if x.isAppOf `HPow.hPow then rs := rs.push `pow_ne_zero
  if x.isAppOf `HDiv.hDiv then rs := rs.push `div_ne_zero
  if x.isAppOf `HSub.hSub then
    if x.appArg!.isAppOf `Real.exp then rs := rs.push ``thermalGapNe
    rs := rs ++ #[``diffNe, ``reversedDiffNe]
  if x.isConstOf `Complex.I then rs := rs.push `Complex.I_ne_zero
  if x.isAppOf `Real.cauchy then rs := rs.push ``cauchyNe
  if x.isAppOf `Complex.ofReal then rs := rs.push ``realCastNe
  if x.isAppOf `Nat.cast then rs := rs ++ #[``castFactorialNe, ``castSizeNe, ``naturalCastNe]
  if x.isAppOf `Subtype.val || x.isProj then rs := rs.push ``ioiValueNe
  if x.isFVar && target.getAppArgs[0]!.isConstOf `Real then rs := rs.push ``positiveMemberNe
  if x.isFVar && (target.getAppArgs[0]!.isConstOf `Real || target.getAppArgs[0]!.isConstOf `Complex) then
    rs := rs.push ``puncturedMemberNe
  if x.isAppOf `abs then rs := rs.push ``absNe
  if x.isAppOf `Fintype.card then rs := rs.push `Fintype.card_ne_zero
  if x.isAppOf `Nat.factorial then rs := rs.push `Nat.factorial_ne_zero
  if (x.isAppOf `HAdd.hAdd || x.isAppOf `Nat.succ) && target.getAppArgs[0]!.isConstOf `Nat then
    rs := rs.push `Nat.succ_ne_zero
  if x.isConstOf `Real.pi then rs := rs.push `Real.pi_ne_zero
  if target.getAppArgs[0]!.isConstOf `Real then
    rs := rs.push ``realPosNe
    if x.isFVar then rs := rs.push ``squareOneNe
  return rs ++ #[`ne_of_gt, `ne_of_lt]

-- A proof often constructs the missing witness locally (for example, to
-- apply integral_sub). Close each witness over its actual dependencies.
-- A branch premise is retained and has to be proved at the use site.
private def witnessKind (t : Expr) : Bool :=
  analyticResult t || t.isAppOf `MeasureTheory.IntegrableOn || (t.isAppOfArity `And 2 && analyticResult t.appFn!.appArg!) ||
    #[`HasSum, `HasProd, `HasDerivAt, `HasFDerivAt, `Continuous,
    `ContinuousOn].contains (t.getAppFn.constName?.getD .anonymous)

private partial def witnesses (env : Environment) (e : Expr)
    (accept : Expr → Bool := witnessKind) : Array Expr := Id.run do
  let mut out := #[]
  let mut todo := #[e]
  let mut seen : Std.HashSet Expr := {}
  while let some t := todo.back? do
    todo := todo.pop
    if seen.contains t then continue
    seen := seen.insert t
    match t with
    | .lam .. | .letE .. =>
      if let .letE _ ty v _ _ := t then
        if accept ty.getForallBody then out := out.push (mkExpectedPropHint v ty)
        todo := todo.push v
      let body := if t.isLet then t.letBody! else t.bindingBody!
      for w in witnesses env body accept do
        let closed := if !w.hasLooseBVar 0 then w.lowerLooseBVars 1 1
          else if t.isLet then t.updateLetE! t.letType! t.letValue! w
          else t.updateLambdaE! t.bindingDomain! w
        out := out.push closed
    | .app .. =>
      if let some n := t.getAppFn.constName? then
        if let some info := env.find? n then
          if accept info.type.getForallBody && t.getAppNumArgs == info.type.getNumHeadForalls then
            out := out.push t
      todo := todo ++ t.getAppArgs |>.push t.getAppFn
    | .proj _ _ v | .mdata _ v => todo := todo.push v
    | _ => pure ()
  return out

-- The result of a local proof need not determine all its inputs. Restore
-- matching declaration binders before applying the proof, e.g. an auxiliary
-- operator used to prove integrability but absent from the integrand.
private partial def specializeWitness (p : Expr) : MetaM Expr := do
  if let .letE _ _ v body _ := p.consumeMData then
    return ← specializeWitness (body.instantiate1 v)
  let .lam n t body bi := p.consumeMData | return p
  let ctx ← getLCtx
  let some d := ctx.findDecl? (fun d =>
    if d.type == t && (d.userName == n || (bi.isInstImplicit && d.binderInfo.isInstImplicit))
    then some d else none) | return p
  specializeWitness (body.instantiate1 d.toExpr)

private theorem closedRay {a x : ℝ} (h : x ∈ Set.Ioi a) : x ∈ Set.Ici a := Set.Ioi_subset_Ici_self h

-- A family on an unordered closed interval also certifies both endpoints,
-- irrespective of their order. Do not infer membership in an open interval.
private def membership (g : MVarId) : MetaM Unit := do
  try g.assumption
  catch _ =>
    let t ← instantiateMVars (← g.getType)
    unless t.isAppOfArity `Membership.mem 5 do failure
    let s := t.appFn!.appArg!
    let rules := if s.isAppOf `Set.uIcc then #[``Set.left_mem_uIcc, ``Set.right_mem_uIcc]
      else if s.isAppOf `Set.Ici then #[``Set.self_mem_Ici, ``closedRay]
      else #[]
    let saved ← saveState
    for r in rules do
      try
        for sub in ← g.applyConst r do sub.assumption
        return
      catch _ => saved.restore
    failure

-- Project the regularity claim before applying the witness. The value of
-- a sum or derivative need not occur in the goal, even for a local family.
private def fromWitnesses (goal : MVarId) (proofs : Array Expr) (unfold : Bool := false) : MetaM Unit := do
  let target ← instantiateMVars (← goal.getType)
  let rules := if target.isAppOf `Summable then #[`HasSum.summable]
    else if target.isAppOf `Multipliable then #[`HasProd.multipliable]
    else if target.isAppOf `DifferentiableAt then
      #[`HasDerivAt.differentiableAt, `HasFDerivAt.differentiableAt]
    else if target.isAppOf `IntervalIntegrable then
      #[`Continuous.intervalIntegrable, `ContinuousOn.intervalIntegrable]
    else if target.isAppOf `MeasureTheory.Integrable then
      #[`MeasureTheory.IntegrableOn.integrable]
    else #[]
  for original in proofs do
    let saved ← saveState
    try
      let pf ← specializeWitness original
      let ty ← inferType pf
      let pf ← if ty.getForallBody.isAppOf `And then
          forallTelescope ty fun xs _ => do
            mkLambdaFVars xs (← mkAppM ``And.left #[mkAppN pf xs])
        else pure pf
      let t ← inferType pf
      let head := t.getForallBody.getAppFn.constName?
      let mut g := goal
      let mut pending := []
      let mut proof := pf
      if head != target.getAppFn.constName? then
        let some r := rules.find? (fun n => some n.getPrefix == head) | failure
        if target.isAppOf `IntervalIntegrable then
          let h :: rest ← g.applyConst r | failure
          g := h
          pending := rest
        else
          proof ← forallTelescope t fun xs _ => do
            mkLambdaFVars xs (← mkAppM r #[mkAppN pf xs])
      let sub ← if unfold then g.apply proof else withReducibleAndInstances <| g.apply proof
      for p in sub ++ pending do
        unless ← p.isAssigned do
          if (← p.getType).isAppOf `Membership.mem then membership p
          else withReducibleAndInstances <| p.assumption
      unless (← instantiateMVars (mkMVar goal)).hasMVar do return
    catch _ => pure ()
    saved.restore
  failure

open MeasureTheory in
private theorem onSubinterval {E : Type*} [NormedAddCommGroup E]
    {μ : Measure ℝ} {a b : ℝ} {f : ℝ → E} (h : IntervalIntegrable f μ a b)
    (c d : ℝ) (hc : c ∈ Set.uIcc a b) (hd : d ∈ Set.uIcc a b) :
    IntervalIntegrable f μ c d :=
  h.mono_set (Set.uIcc_subset_uIcc hc hd)

-- A bound may be a field of a bundled hypothesis, e.g. angular
-- integrability at each radius in a disk. Keep its entire telescope.
private def localWitnesses (target : Expr) : MetaM (Array Expr) := do
  let env ← getEnv
  let mut out := #[]
  for d in ← getLCtx do
    let t := d.type.consumeMData
    -- Keep the same function and measure. Both endpoints of the smaller
    -- interval must be certified by the local membership hypotheses.
    if t.isAppOfArity `IntervalIntegrable 7 && target.isAppOfArity `IntervalIntegrable 7 then
      if ← withReducibleAndInstances <| isDefEq t.appFn!.appFn! target.appFn!.appFn! then
        out := out.push (← mkAppM ``onSubinterval #[d.toExpr, target.appFn!.appArg!, target.appArg!])
    if witnessKind t.getForallBody then
      if t.isForall || t.getAppFn != target.getAppFn then out := out.push d.toExpr
      continue
    let some s := t.getAppFn.constName? | continue
    let some idx := env.const2ModIdx.get? s | continue
    unless env.header.moduleNames[idx.toNat]!.getRoot == `LeanCondensedMatter do continue
    let some info := getStructureInfo? env s | continue
    for field in info.fieldNames do
      let some proj := getProjFnForField? env s field | continue
      let some c := env.find? proj | continue
      unless witnessKind c.type.getForallBody do continue
      let pf := mkApp (mkAppN (mkConst proj t.getAppFn.constLevels!) t.getAppArgs) d.toExpr
      out := out.push pf
  return out

open MeasureTheory in
private theorem intervalSum {ι E : Type*} [NormedAddCommGroup E]
    {a b : ℝ} {μ : Measure ℝ} (s : Finset ι) {f : ι → ℝ → E}
    (h : ∀ i ∈ s, IntervalIntegrable (f i) μ a b) :
    IntervalIntegrable (fun x => ∑ i ∈ s, f i x) μ a b := by
  simpa only [← Finset.sum_apply] using IntervalIntegrable.sum s h

open MeasureTheory in
private theorem intervalOfReal {a b : ℝ} {μ : Measure ℝ} {f : ℝ → ℝ}
    (h : IntervalIntegrable f μ a b) :
    IntervalIntegrable (fun x => (f x : ℂ)) μ a b :=
  ⟨h.1.ofReal, h.2.ofReal⟩

open Mathlib.Meta.FunProp in
private def byContinuity (goal : MVarId) (disch : Expr → MetaM (Option Expr)) : MetaM Unit := do
  let env ← getEnv
  let state : Mathlib.Meta.FunProp.State := {
    morTheorems := morTheoremsExt.getState env
    transitionTheorems := transitionTheoremsExt.getState env }
  let ctx : Mathlib.Meta.FunProp.Context := { config := { maxSteps := 40, maxTransitionDepth := 0 }, disch }
  let (some r, _) ← funProp (← instantiateMVars (← goal.getType)) ctx |>.run state | failure
  goal.assign r.proof

-- A value for a derivative or the limit of a sum can be absent from the goal.
-- Project the existence proof before indexing or applying such a theorem.
private def regularityRule? (t : Expr) : Option Name :=
  match t.getAppFn.constName? with
  | some `MeasureTheory.IntegrableOn => some `MeasureTheory.IntegrableOn.integrable
  | some `HasSum => some `HasSum.summable
  | some `HasProd => some `HasProd.multipliable
  | some `HasDerivAt => some `HasDerivAt.differentiableAt
  | some `HasFDerivAt => some `HasFDerivAt.differentiableAt
  | _ => none

private def regularityLemma (n : Name) : MetaM Expr := do
  let c ← mkConstWithFreshMVarLevels n
  let t ← inferType c
  if t.getForallBody.isAppOfArity `And 2 && analyticResult t.getForallBody.appFn!.appArg! then
    return ← forallTelescope t fun xs _ => do
      mkLambdaFVars xs (← mkAppM ``And.left #[mkAppN c xs])
  let some r := regularityRule? t.getForallBody | return c
  forallTelescope t fun xs _ => do
    mkLambdaFVars xs (← mkAppM r #[mkAppN c xs])

-- Index sign theorems only for a named project function. Avoid matching
-- arbitrary arithmetic, variables, and implications about a different bound.
private def namedSign? (t : Expr) : Option Name := do
  if t.isAppOfArity `Ne 3 && numeral? t.appArg! == some 0 then
    t.appFn!.appArg!.getAppFn.constName?
  else if (t.isAppOfArity `LT.lt 4 || t.isAppOfArity `LE.le 4) &&
      numeral? t.appFn!.appArg! == some 0 then
    t.appArg!.getAppFn.constName?
  else none

-- Index analytic lemmas by the expression they certify. Each application must
-- still match the actual function, measure, endpoints and local premises.
private def analyticFacts (env : Environment) (modules : Array Bool) : MetaM (DiscrTree Name) := do
  let mut facts : DiscrTree Name := {}
  for (n, info) in env.constants.toList do
    let .thmInfo th := info | continue
    let some idx := env.const2ModIdx.get? n | continue
    unless modules[idx.toNat]?.getD false do continue
    let r := th.type.getForallBody
    unless witnessKind r do
      let some op := namedSign? r | continue
      let some i := env.const2ModIdx.get? op | continue
      unless modules[i.toNat]?.getD false do continue
    facts ← withoutModifyingState do
      -- HasDerivAt can use a topological module with no compatible norm.
      -- Only add a derived search hint if the projection typechecks. The audit
      -- still visits the declaration and checks every use of deriv separately.
      let mut ty := th.type
      if (regularityRule? r).isSome || r.isAppOf `And then
        let some pf ← observing? (regularityLemma n) | return facts
        ty ← inferType pf
      let (_, _, conclusion) ← forallMetaTelescope ty
      DiscrTree.insert facts conclusion n
  return facts

private partial def evidence (target : Expr) (lemmas : Array Name) (fuel : Nat) (proofs : Array Expr := #[])
    (facts : DiscrTree Name := {}) : MetaM (Option Expr) := do
  if fuel == 0 then return none
  -- Continuity of a quotient asks for a pointwise proof on the actual domain.
  if target.isForall then
    return ← forallTelescope target fun xs t => do
      let some h ← evidence t lemmas (fuel - 1) proofs facts | return none
      let pf ← mkLambdaFVars xs h
      if fuel == 8 then checkWithKernel (mkExpectedPropHint pf target)
      return some pf
  -- Closed natural numeral inequalities do not depend on a diagram's local instances.
  -- Decide them before scanning the context and check the resulting proof in the kernel.
  if target.isAppOfArity `Ne 3 && target.getAppArgs[0]!.isConstOf `Nat &&
      (numeral? target.appFn!.appArg!).isSome && (numeral? target.appArg!).isSome then
    try
      let proof ← mkDecideProof target
      checkWithKernel (mkExpectedPropHint proof target)
      return some proof
    catch _ => pure ()
  -- For a family of even block sizes, instantiate the witness at the block
  -- occurring in the dividend before trying general unification in a large context.
  if target.isAppOfArity `Dvd.dvd 4 && numeral? target.appFn!.appArg! == some 2 then
    let n := target.appArg!
    let mut arg := n
    while arg.isApp do
      arg := arg.appArg!.consumeMData
    if arg.isFVar then
      for decl in ← getLCtx do
        unless decl.type.isForall do continue
        let body := decl.type.bindingBody!.instantiate1 arg
        unless body.isAppOf `Even && body.appArg! == n do continue
        let proof := mkApp2 (mkConst ``evenDvd) n (mkApp decl.toExpr arg)
        try
          checkWithKernel (mkExpectedPropHint proof target)
          return some proof
        catch _ => pure ()
  -- A simplifier may still carry the unused branch of if x = x.
  -- Discharge its obligations from the contradictory branch premise.
  if fuel == 8 then
    for decl in ← getLCtx do
      if decl.type.isAppOfArity `Not 1 && decl.type.appArg!.isAppOfArity `Eq 3 then
        let eq := decl.type.appArg!
        if eq.appFn!.appArg! == eq.appArg! then
          let pf ← mkFalseElim target (mkApp decl.toExpr (← mkEqRefl eq.appArg!))
          checkWithKernel (mkExpectedPropHint pf target)
          return some pf
  -- Try exact local evidence before unifying with potentially large terms.
  for decl in ← getLCtx do
    if decl.type == target then
      let proof := decl.toExpr
      if fuel == 8 then checkWithKernel (mkExpectedPropHint proof target)
      return some proof
  -- A value extracted from a dependent pair retains the subtype predicate,
  -- even if the pair itself was introduced under a different binder.
  if target.isAppOfArity `Ne 3 && target.appFn!.appArg!.isAppOf `Subtype.val then
    let x := target.appFn!.appArg!.appArg!
    if let some pf ← observing? (mkAppM ``Subtype.property #[x]) then
      if ← withReducibleAndInstances <| isDefEq (← inferType pf).headBeta target then
        if fuel == 8 then checkWithKernel (mkExpectedPropHint pf target)
        return some pf
  if target.isAppOfArity `Ne 3 && target.appFn!.appArg!.isFVar then
    let x := target.appFn!.appArg!
    if let some val := (← x.fvarId!.getDecl).value? then
      let unfolded := mkApp2 target.appFn!.appFn! val target.appArg!
      if let some proof ← evidence unfolded lemmas (fuel - 1) proofs facts then
        if fuel == 8 then checkWithKernel (mkExpectedPropHint proof target)
        return some proof
  let rules := if target.isAppOf `ContinuousLinearMap.IsHilbertSchmidt then
      #[`ContinuousLinearMap.isHilbertSchmidt_adjoint, `ContinuousLinearMap.isHilbertSchmidt_comp_left,
        `ContinuousLinearMap.isHilbertSchmidt_comp_right]
    else if target.isAppOf `Summable && target.getAppArgs[4]!.isLambda &&
        target.getAppArgs[4]!.bindingBody!.isAppOf `Inner.inner then
      #[``hsSeries, ``hsSeriesOfClass, ``traceSeries]
    else nonzeroRules target
  let ty := target.getAppArgs[0]?.getD (.sort .zero)
  let integral := ty.isConstOf `Nat || ty.isConstOf `Int
  let basic := if target.isAppOfArity `LT.lt 4 && ty.isConstOf `Real && target.appArg!.isFVar then
      #[``expLowerPos, ``maxOneLowerPos, ``realLowerPos]
    else if target.isAppOf `Ne && ty.isConstOf `Real && target.appFn!.appArg!.isApp &&
        target.appFn!.appArg!.appArg!.isFVar then #[``separatedNe]
    else if target.isAppOf `Module.Finite then
      #[``compactMultiplicity, ``traceMultiplicity, ``densityMultiplicity]
    else if target.isAppOf `IsUnit then #[``matrixUnit, ``matrixFieldUnit]
    else if target.isAppOf `Summable then
      #[`summable_zero, `HasSum.summable, `Summable.of_finite, `ENNReal.summable, `Summable.of_norm,
        `Summable.div_const, `Summable.mul_right, `Summable.mul_left,
        `summable_of_hasFiniteSupport, `QuantumTheory.eigenbasisBoltzmannWeight_summable]
    else if target.isAppOf `Multipliable then
      #[`HasProd.multipliable, `Multipliable.of_finite, `multipliable_one_add_of_summable]
    else if target.isAppOf `IntervalIntegrable then
      #[`intervalIntegrable_const, `Continuous.intervalIntegrable, `IntervalIntegrable.norm, `IntervalIntegrable.const_mul, `IntervalIntegrable.mul_const, `IntervalIntegrable.add,
        `IntervalIntegrable.sub, `IntervalIntegrable.smul, `IntervalIntegrable.neg,
        ``intervalOfReal,
        `IntervalIntegrable.symm,
        `ContinuousOn.intervalIntegrable_of_Icc, `ContinuousOn.intervalIntegrable]
    else if target.isAppOf `MeasureTheory.Integrable then
      #[`CompactlySupportedContinuousMap.integrable, `MeasureTheory.L2.integrable_inner, `MeasureTheory.integrable_const, `MeasureTheory.integrable_zero,
        ``sqMass, ``sqMatrixMass, ``sqMassReal, `MeasureTheory.Integrable.norm, `MeasureTheory.Integrable.add, `MeasureTheory.Integrable.sub,
        `MeasureTheory.Integrable.const_mul, `MeasureTheory.Integrable.mul_const,
        `MeasureTheory.Integrable.smul, `MeasureTheory.Integrable.neg, `MeasureTheory.Integrable.ofReal,
        `Continuous.integrable_of_hasCompactSupport]
    else if target.isAppOf `DifferentiableAt then
      #[`HasDerivAt.differentiableAt, `HasFDerivAt.differentiableAt, `Differentiable.differentiableAt]
    else if target.isAppOfArity `Ne 3 && ty.isConstOf `Complex then
      let x := target.appFn!.appArg!
      if x.isAppOf `HSub.hSub then #[``subPoleNe]
      else if x.isAppOf `HAdd.hAdd then #[``addPoleNe]
      else #[]
    else if !integral then #[] else
    #[`decide, `Nat.le_refl, `Nat.zero_le, `Nat.le_of_lt, `Nat.le_of_lt_succ, `Nat.le_of_eq, ``indexBound, ``cardBound, ``interCardBound, ``univCardBound, ``partCardBound, `Finset.card_le_univ, `Finset.card_inter_le_right, `Finset.card_inter_le_left]
  let extra := if (target.isAppOfArity `LE.le 4 || target.isAppOfArity `LT.lt 4) && ty.isConstOf `Real &&
      (numeral? target.appArg!).isSome then #[`positivity]
    else if fuel != 8 then #[] else if integral then #[`omega]
    else if target.isAppOf `Ne || (ty.isConstOf `Real &&
        (target.isAppOf `LE.le || target.isAppOf `LT.lt) && numeral? target.appFn!.appArg! == some 0)
      then #[`positivity] else #[]
  let env ← getEnv
  -- A named local value can hide a projection such as a positive parameter.
  let ctx ← getLCtx
  let localRhs := target.isAppOfArity `LT.lt 4 && target.appArg!.isFVar &&
    ((ctx.find? target.appArg!.fvarId!).any fun d => d.isLet)
  -- getMatch visits wildcard branches first. Prefer specialized conclusions
  -- before applying generic lemmas whose premises introduce new searches.
  let indexed ← if analyticResult target || (namedSign? target).isSome || target.isAppOf `Continuous ||
      target.isAppOf `ContinuousOn || target.isAppOf `MeasureTheory.IntegrableOn then
      (·.reverse) <$> facts.getMatch target else pure #[]
  let referenced := lemmas.filter fun n =>
    match env.find? n with
    | some t => Id.run do
      let r := t.type.getForallBody
      if r.getAppFn.constName? != target.getAppFn.constName? then return false
      if r.isAppOfArity `LT.lt 4 && target.isAppOfArity `LT.lt 4 then
        let rhs := r.appArg!.getAppFn.constName?
        if !localRhs && rhs.isSome && rhs != target.appArg!.getAppFn.constName? then return false
      if r.isAppOfArity `Ne 3 && target.isAppOfArity `Ne 3 then
        let lhs := r.appFn!.appArg!.getAppFn.constName?
        if lhs.isSome && lhs != target.appFn!.appArg!.getAppFn.constName? then return false
      return true
    | none => false
  let relevant := indexed ++ referenced
  let localRules := if analyticResult target || target.isAppOf `Even || target.isAppOf `LE.le || target.isAppOf `Ne || target.isAppOf `LT.lt then #[`family] else #[]
  let numeral := if target.isAppOfArity `Ne 3 && (numeral? target.appFn!.appArg!).isSome then
      #[`normNum] else #[]
  let index ← if target.isAppOf `Summable then whnf target.getAppArgs[1]! else pure (.sort .zero)
  let subtype := if index.isAppOf `Subtype then #[`restrictSeries] else #[]
  let extracted := if analyticResult target && !proofs.isEmpty then #[`witness] else #[]
  let smooth := if (target.isAppOf `DifferentiableAt || target.isAppOf `Continuous ||
      target.isAppOf `ContinuousOn) && fuel ≥ 6 then #[`funProp] else #[]
  -- Elementary continuous functions often occur inside large rewrites.
  let elementary := if fuel == 8 && target.isAppOf `IntervalIntegrable &&
      target.getAppArgs[3]!.isLambda then #[`continuousIntegral] else #[]
  let family := if analyticResult target then #[`localWitness] else #[]
  let summands := if (target.isAppOf `IntervalIntegrable || target.isAppOf `MeasureTheory.Integrable) &&
      (target.find? (·.isAppOf `Finset.sum)).isSome then #[`integralSum] else #[]
  let product := if target.isAppOf `IntervalIntegrable && fuel ≥ 7 &&
      target.getAppArgs[3]!.isLambda && target.getAppArgs[3]!.bindingBody!.isAppOf `HMul.hMul then
      #[`IntervalIntegrable.mul_continuousOn, `IntervalIntegrable.continuousOn_mul] else #[]
  let retry := if analyticResult target && fuel == 8 then #[`unfoldWitness] else #[]
  -- Applying a general integrability lemma or unfolding a derivative can
  -- consume the budget before reaching a direct proof in the same theorem.
  let order := #[`assumption] ++ subtype ++ localRules ++ family ++ extracted ++ indexed ++
    elementary ++ summands ++ numeral ++ basic ++ #[`instanceProof] ++
    rules ++ referenced ++ extra ++ smooth ++ product ++ retry
  for rule in order do
    let ok : Option Expr ← withoutModifyingState do
      try
        let goal ← mkFreshExprSyntheticOpaqueMVar target
        if rule == `assumption then
          -- Coercions can hide bounds such as a contraction factor below one.
          -- Avoid unfolding arbitrary expressions in the ubiquitous sign tests.
          if integral || target.isAppOf `Module.Finite || (target.isAppOfArity `LT.lt 4 && (numeral? target.appArg!).getD 0 > 0) then
            goal.mvarId!.assumption
          else withReducibleAndInstances <| goal.mvarId!.assumption
        else if rule == `restrictSeries then
          let pred := index.appArg!
          for d in ← getLCtx do
            let t := d.type.consumeMData
            unless t.isAppOf `Summable || t.isAppOf `HasSum ||
                t.isAppOf `ContinuousLinearMap.IsHilbertSchmidtWrt do continue
            try
              let h ← if t.isAppOf `HasSum then mkAppM `HasSum.summable #[d.toExpr] else pure d.toExpr
              let pf ← mkAppM `Summable.subtype #[h, pred]
              if ← isDefEq (← inferType pf) target then
                goal.mvarId!.assign pf
                break
            catch _ => pure ()
        else if rule == `unfoldWitness then
          try goal.mvarId!.assumption
          catch _ => fromWitnesses goal.mvarId! ((← localWitnesses target) ++ proofs) true
        else if rule == `localWitness then
          fromWitnesses goal.mvarId! (← localWitnesses target)
        else if rule == `integralSum then
          let n := if target.isAppOf `IntervalIntegrable then ``intervalSum else `MeasureTheory.integrable_finsetSum
          let [sub] ← withReducibleAndInstances <| goal.mvarId!.applyConst n | return none
          let cond ← instantiateMVars (← sub.getType)
          if cond.hasMVar then return none
          let some pf ← evidence cond lemmas (fuel - 1) proofs facts | return none
          sub.assign pf
        else if rule == `continuousIntegral then
          let [sub] ← goal.mvarId!.applyConst `Continuous.intervalIntegrable | return none
          byContinuity sub fun _ => pure none
        else if rule == `funProp then
          byContinuity goal.mvarId! fun t => do
            if t.hasMVar then return none
            evidence t lemmas (fuel - 2) #[] facts
        else if rule == `witness then
          fromWitnesses goal.mvarId! proofs
        else if rule == `family then
          for decl in ← getLCtx do
            let h := decl.toExpr
            let t := decl.type.consumeMData
            unless t.isForall && t.getForallBody.getAppFn == target.getAppFn do continue
            let saved ← saveState
            try
              withReducibleAndInstances do
                let gs ← goal.mvarId!.apply h
                for g in gs do
                  unless ← g.isAssigned do
                    if (← g.getType).isAppOf `Membership.mem then membership g
                    else g.assumption
              break
            catch _ => saved.restore
        else if rule == `normNum then
          let .isTrue pf ← Mathlib.Meta.NormNum.derive target | return none
          goal.mvarId!.assign pf
        else if rule == `instanceProof then
          if !(← isClass? target).isSome then return none
          goal.mvarId!.assign (← synthInstance target)
        else if rule == `positivity then
          try Mathlib.Meta.Positivity.positivity goal.mvarId!
          catch _ =>
            unless target.isAppOf `LE.le && target.appArg!.getAppFn.constName?.isSome do
              return none
            let some rhs ← unfoldDefinition? target.appArg! | return none
            let newGoal ← goal.mvarId!.change (mkApp target.appFn! rhs)
            Mathlib.Meta.Positivity.positivity newGoal
        else if rule == `omega then
          if let some g ← goal.mvarId!.falseOrByContra then
            g.withContext do
              Lean.Elab.Tactic.Omega.omega (← getLocalHyps).toList g
        else if rule == `decide then
          if target.hasFVar || target.hasMVar then return none
          goal.mvarId!.assign (← mkDecideProof target)
        else
          let pending ← if indexed.contains rule then
              let pf ← regularityLemma rule
              withReducibleAndInstances <| goal.mvarId!.apply pf
            else if localRhs && relevant.contains rule then
              goal.mvarId!.applyConst rule
            else withReducibleAndInstances <| goal.mvarId!.applyConst rule
          for subgoal in pending do
            if ← subgoal.isAssigned then continue
            if indexed.contains rule && (← instantiateMVars (← subgoal.getType)) == target then
              return none
            if (rules.contains rule && !(← instantiateMVars (← subgoal.getType)).hasMVar) || (target.isAppOf `IsUnit && basic.contains rule) ||
                (relevant.contains rule && fuel > 5 && !(← instantiateMVars (← subgoal.getType)).hasMVar) then
              let some sub ← evidence (← instantiateMVars (← subgoal.getType)) lemmas (fuel - 1) proofs facts
                | return none
              subgoal.assign sub
            else if relevant.contains rule && (localRhs || (← subgoal.getType).isAppOf `Membership.mem) then
              if (← subgoal.getType).isAppOf `Membership.mem then membership subgoal
              else subgoal.assumption
            else if target.isAppOf `IntervalIntegrable &&
                ((← subgoal.getType).isAppOf `Continuous ||
                 (← subgoal.getType).isAppOf `ContinuousOn) then
              try withReducibleAndInstances <| subgoal.assumption
              catch _ =>
                let cond ← instantiateMVars (← subgoal.getType)
                if let some pf ← evidence cond lemmas (fuel - 1) proofs facts then
                  subgoal.assign pf
                else
                  byContinuity subgoal fun t => do
                    if t.hasMVar || fuel ≤ 2 then return none
                    evidence t lemmas (fuel - 2) #[] facts
            else if analyticResult target && analyticResult (← subgoal.getType) then
              let t ← instantiateMVars (← subgoal.getType)
              if fuel ≥ 7 && !t.hasMVar && rule != `IntervalIntegrable.symm && t != target then
                let some pf ← evidence t lemmas (fuel - 1) proofs facts | return none
                subgoal.assign pf
              else
                try withReducibleAndInstances <| subgoal.assumption
                catch _ => fromWitnesses subgoal proofs
            else withReducibleAndInstances <| subgoal.assumption
        let proof ← instantiateMVars goal
        if proof.hasMVar || proof.hasSorry then return none
        if fuel == 8 then checkWithKernel (mkExpectedPropHint proof target)
        return some proof
      catch _ => return none
    if ok.isSome then return ok
  return none

private def coreBound (e : Expr) : Bool :=
  natSub e || e.isAppOfArity `Nat.pred 1 || e.isAppOfArity `Int.toNat 1 ||
    e.isAppOfArity `Nat.card 1 || e.isAppOfArity `Module.finrank 5 ||
    e.isAppOfArity `ENNReal.toReal 1 ||
    (e.isAppOfArity `Inv.inv 3 && e.getAppArgs[0]!.isAppOf `Matrix) ||
    e.isAppOfArity `Nat.div 2 ||
    e.isAppOfArity `HDiv.hDiv 6 || e.isAppOfArity `Div.div 4

private def scalarBound (e : Expr) : Bool :=
  (e.isAppOfArity `Inv.inv 3 && !e.getAppArgs[0]!.isAppOf `Matrix) ||
    e.isAppOfArity `Real.sqrt 1 || e.isAppOfArity `Real.log 1

private def analyticBound (e : Expr) : Bool :=
  e.isAppOfArity `tsum 6 || e.isAppOfArity `tprod 6 ||
    e.isAppOfArity `MeasureTheory.integral 7 || e.isAppOfArity `intervalIntegral 7 ||
    e.isAppOfArity `deriv 8 || e.isAppOfArity `fderiv 12

-- Reuse the actual structures in the elaborated application. Re-synthesizing
-- them can pick the product topology instead of the norm used by the integral.
private def integralDomain {α E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace α] (μ : MeasureTheory.Measure α) (f : α → E) :=
  MeasureTheory.Integrable f μ ∧ CompleteSpace E

private def intervalDomain {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : ℝ → E) (a b : ℝ) (μ : MeasureTheory.Measure ℝ) :=
  IntervalIntegrable f μ a b ∧ CompleteSpace E

private def derivDomain {K : Type*} [NontriviallyNormedField K]
    {E : Type*} [AddCommGroup E] [Module K E] [TopologicalSpace E] (f : K → E) (x : K) :=
  DifferentiableAt K f x

private def analyticGoals (e : Expr) : MetaM (Array Expr) := do
  let pred := match e.getAppFn.constName?.getD .anonymous with
    | `tsum => ``Summable
    | `tprod => ``Multipliable
    | `deriv => ``derivDomain
    | `fderiv => ``DifferentiableAt
    | `intervalIntegral => ``intervalDomain
    | _ => ``integralDomain
  let goal := mkAppN (mkConst pred e.getAppFn.constLevels!) e.getAppArgs
  if e.isAppOf `tsum || e.isAppOf `tprod || e.isAppOf `fderiv then return #[goal]
  let some domain ← unfoldDefinition? goal | throwError "cannot specialize {pred}"
  if domain.isAppOfArity `And 2 then return domain.getAppArgs
  return #[domain]

private def fieldNonzero (x : Expr) : MetaM (Array Expr) := do
  let α ← inferType x
  if (← synthInstance? (← mkAppM ``Field #[α])).isNone then return #[]
  let zero ← mkAppOptM ``OfNat.ofNat #[some α, some (mkRawNatLit 0), none]
  return #[← mkAppM ``Ne #[x, zero]]

-- An eventual bound belongs to the input of a limit, never to its target
-- or to an unrestricted function on the same type.
private theorem natTail : Filter.Eventually (fun n : ℕ => n ≠ 0) Filter.atTop :=
  (Filter.eventually_gt_atTop (0 : ℕ)).mono fun _ h => h.ne'

private theorem realTail : Filter.Eventually (fun x : ℝ => x ≠ 0) Filter.atTop :=
  (Filter.eventually_gt_atTop (0 : ℝ)).mono fun _ h => h.ne'

private theorem positiveAtTop : Filter.Eventually (fun x : ℝ => 0 < x) Filter.atTop :=
  Filter.eventually_gt_atTop _

open MeasureTheory in
private theorem aeOpenRay (μ : Measure ℝ) (a : ℝ) :
    Filter.Eventually (fun x => x ∈ Set.Ioi a) (ae (μ.restrict (Set.Ioi a))) :=
  ae_restrict_mem measurableSet_Ioi

private theorem eventuallyClosedRay (a : ℝ) :
    Filter.Eventually (fun x => x ∈ Set.Ici a) Filter.atTop :=
  Filter.eventually_ge_atTop a

private theorem nonnegativeAtTop : Filter.Eventually (fun x : ℝ => 0 ≤ x) Filter.atTop :=
  Filter.eventually_ge_atTop _

private theorem negTail : Filter.Eventually (fun x : ℝ => x ≠ 0) Filter.atBot :=
  (Filter.eventually_lt_atBot (0 : ℝ)).mono fun _ h => h.ne

private theorem positiveTail : Filter.Eventually (fun x : ℝ => 0 < x)
    (nhdsWithin 0 (Set.Ioi 0)) := self_mem_nhdsWithin

private theorem posTail : Filter.Eventually (fun x : ℝ => x ≠ 0)
    (nhdsWithin 0 (Set.Ioi 0)) :=
  Filter.Eventually.mono self_mem_nhdsWithin fun _ hx => (show (0 : ℝ) < _ from hx).ne'

private theorem realPunctured : Filter.Eventually (fun x : ℝ => x ≠ 0)
    (nhdsWithin 0 {(0 : ℝ)}ᶜ) := self_mem_nhdsWithin

private theorem complexPunctured : Filter.Eventually (fun x : ℂ => x ≠ 0)
    (nhdsWithin 0 {(0 : ℂ)}ᶜ) := self_mem_nhdsWithin

private theorem firstTail :
    Filter.Eventually (fun q : ℝ × ℝ => q.1 ≠ 0)
      ((nhdsWithin (0 : ℝ) (Set.Ioi 0)).curry (nhdsWithin 0 (Set.Ioi 0))) :=
  (Filter.tendsto_fst.mono_left Filter.curry_le_prod).eventually posTail

private theorem secondTail :
    Filter.Eventually (fun q : ℝ × ℝ => q.2 ≠ 0)
      ((nhdsWithin (0 : ℝ) (Set.Ioi 0)).curry (nhdsWithin 0 (Set.Ioi 0))) :=
  (Filter.tendsto_snd.mono_left Filter.curry_le_prod).eventually posTail

private theorem firstPositive :
    Filter.Eventually (fun q : ℝ × ℝ => 0 < q.1)
      ((nhdsWithin (0 : ℝ) (Set.Ioi 0)).curry (nhdsWithin 0 (Set.Ioi 0))) :=
  (Filter.tendsto_fst.mono_left Filter.curry_le_prod).eventually positiveTail

private theorem secondPositive :
    Filter.Eventually (fun q : ℝ × ℝ => 0 < q.2)
      ((nhdsWithin (0 : ℝ) (Set.Ioi 0)).curry (nhdsWithin 0 (Set.Ioi 0))) :=
  (Filter.tendsto_snd.mono_left Filter.curry_le_prod).eventually positiveTail

private theorem widthTail {ι : Type*} {l : Filter ι} {w : ι → ℝ}
    (hw : Filter.Tendsto w l (nhdsWithin 0 (Set.Ioi 0))) :
    Filter.Eventually (fun i => w i ≠ 0) l :=
  hw.eventually posTail

private theorem divergingTail {ι : Type*} {l : Filter ι} {w : ι → ℝ}
    (hw : Filter.Tendsto w l Filter.atTop) :
    Filter.Eventually (fun i => w i ≠ 0) l :=
  hw.eventually realTail

private theorem widthPositive {ι : Type*} {l : Filter ι} {w : ι → ℝ}
    (hw : Filter.Tendsto w l (nhdsWithin 0 (Set.Ioi 0))) :
    Filter.Eventually (fun i => 0 < w i) l :=
  hw.eventually positiveTail

private theorem divergingPositive {ι : Type*} {l : Filter ι} {w : ι → ℝ}
    (hw : Filter.Tendsto w l Filter.atTop) :
    Filter.Eventually (fun i => 0 < w i) l :=
  hw.eventually positiveAtTop

private theorem halfPlaneNe {b : Bool} {x : ℝ}
    (h : if b then 0 < x else x < 0) : x ≠ 0 := by
  cases b
  · exact (show x < 0 from h).ne
  · exact (show 0 < x from h).ne'

private theorem matrixTail {K n ι : Type*} [NontriviallyNormedField K] [Fintype n] [DecidableEq n]
    {l : Filter ι} {M : ι → Matrix n n K} {A : Matrix n n K}
    (hm : Filter.Tendsto M l (nhds A)) (hd : A.det ≠ 0) :
    Filter.Eventually (fun i => IsUnit (M i)) l := by
  have hc : Continuous (fun B : Matrix n n K => B.det) := continuous_id.matrix_det
  exact (hm.eventually (hc.continuousAt.eventually_ne hd)).mono fun _ h => matrixFieldUnit h

private def needsBound (e : Expr) : Bool :=
  match e.getAppFn.constName?.getD .anonymous with
  | `tsum | `tprod | `deriv | `fderiv | `MeasureTheory.integral | `intervalIntegral =>
    analyticBound e
  | `Real.log | `Real.sqrt | `Inv.inv => scalarBound e || coreBound e
  | `Nat.sub | `HSub.hSub | `Sub.sub | `Nat.pred | `Int.toNat | `Nat.card |
      `Module.finrank | `ENNReal.toReal | `Nat.div | `HDiv.hDiv | `Div.div => coreBound e
  | _ => false

-- Separate a proved conjunction on this filter. In particular, a regularity
-- fact remains available when the other conjunct itself contains a quotient.
private partial def eventualFacts (p : Expr) : Array Expr :=
  if p.isAppOfArity `And 2 then
    eventualFacts p.appFn!.appArg! ++ eventualFacts p.appArg!
  -- The function in an eventual regularity proof may itself use division.
  -- Its domain is checked when visiting the premise and again in this binder.
  else if analyticResult p.getForallBody && (p.find? analyticBound).isNone then #[p]
  else if (p.find? needsBound).isNone && (boundResult p || p.isAppOf `ite ||
      p.isForall || p.isAppOf `Continuous || p.isAppOf `ContinuousOn ||
      p.isAppOf `Measurable || p.isAppOf `MeasureTheory.AEStronglyMeasurable ||
      p.isAppOf `Filter.Eventually ||
      p.isAppOf `MeasureTheory.IntegrableOn || p.isAppOf `MeasureTheory.MemLp) then #[p]
  else #[]

private partial def underFilter (fn src : Expr) : MetaM Expr := do
  let mut f := fn.consumeMData.headBeta
  if f.isAppOfArity `Set.preimage 4 then
    return mkApp2 f.appFn!.appFn! (← underFilter f.appFn!.appArg! src) f.appArg!
  -- Pointwise arithmetic on functions elaborates to operations on the Pi type.
  -- Attach the source filter to each operand evaluated at that same point.
  if #[`HDiv.hDiv, `HPow.hPow, `HMul.hMul, `HAdd.hAdd, `HSub.hSub, `HSMul.hSMul,
      `Neg.neg, `Norm.norm].contains (f.getAppFn.constName?.getD .anonymous) then
    let ty ← inferType f
    if ty.isForall then
      let mut a := f.getAppArgs
      for i in [:a.size] do
        if (a[i]!.find? needsBound).isNone then continue
        let aty ← inferType a[i]!
        unless aty.isForall do continue
        if ← withReducibleAndInstances <| isDefEq aty.bindingDomain! ty.bindingDomain! then
          a := a.set! i (← underFilter a[i]! src)
      return mkAppN f.getAppFn a
  if f.isAppOfArity `Set.ofPred 2 then f := f.appArg!.consumeMData
  if f.isAppOfArity `Function.comp 5 then
    let a := f.getAppArgs
    f ← withLocalDeclD `i a[0]! fun i => do
      mkLambdaFVars #[i] (mkApp a[3]! (mkApp a[4]! i).headBeta).headBeta
  let .lam n ty body bi := f | return fn
  if (body.find? needsBound).isNone then return fn
  let mut body := body
  for thm in #[``natTail, ``realTail, ``positiveAtTop, ``nonnegativeAtTop,
      ``negTail, ``posTail, ``positiveTail, ``realPunctured, ``complexPunctured,
      ``firstTail, ``secondTail, ``firstPositive, ``secondPositive] do
    let t ← inferType (mkConst thm)
    if ← withReducibleAndInstances <| isDefEq src t.appArg! then
      let p := t.appFn!.appArg!
      if ← isDefEq ty (← inferType p).bindingDomain! then
        let h := (mkApp p (.bvar 0)).headBeta
        body := .lam `hTail h (body.liftLooseBVars 0 1) .default
  -- A restricted measure supports the pointwise estimate on its own ray.
  if ty.isConstOf `Real && src.isAppOf `MeasureTheory.ae &&
      src.appArg!.isAppOf `MeasureTheory.Measure.restrict then
    let μ := src.appArg!.appFn!.appArg!
    let s := src.appArg!.appArg!
    if s.isAppOf `Set.Ioi then
      let pf := mkApp2 (mkConst ``aeOpenRay) μ s.appArg!
      let t ← inferType pf
      if ← withReducibleAndInstances <| isDefEq src t.appArg! then
        checkWithKernel pf
        let h := (mkApp t.appFn!.appArg! (.bvar 0)).headBeta
        body := .lam `hRay h (body.liftLooseBVars 0 1) .default
  -- At +∞ the upper endpoint eventually exceeds each fixed lower endpoint.
  -- A bound on a closed ray also applies eventually on this same filter.
  if ty.isConstOf `Real && (← withReducibleAndInstances <|
      isDefEq src (← inferType (mkConst ``realTail)).appArg!) then
    let ctx ← getLCtx
    for decl in ctx do
      unless decl.type.isConstOf `Real do continue
      let a := decl.toExpr
      let window := (f.find? fun e => e.isAppOfArity `intervalIntegral 7 &&
        e.getAppArgs[4]! == a).isSome
      let ray := ctx.any fun d => d.type.isForall &&
        (d.type.find? fun e => e.isAppOfArity `Set.Ici 3 && e.appArg! == a).isSome
      unless window || ray do continue
      if ray then
        let t ← inferType (mkApp (mkConst ``eventuallyClosedRay) a)
        let h := (mkApp t.appFn!.appArg! (.bvar 0)).headBeta
        body := .lam `hRay h (body.liftLooseBVars 0 1) .default
      unless window do continue
      let pf ← mkAppM ``Filter.eventually_ge_atTop #[a]
      let t ← inferType pf
      unless ← withReducibleAndInstances <| isDefEq src t.appArg! do continue
      let h := (mkApp t.appFn!.appArg! (.bvar 0)).headBeta
      body := .lam `hUpper h (body.liftLooseBVars 0 1) .default
  -- Pull back nonvanishing along a width tending to zero from above on the same filter.
  -- Prepending binders in reverse preserves the order of the premises.
  -- A later integrability witness can depend on an earlier bound.
  for id in (← getLCtx).getFVarIds.reverse do
    let decl ← id.getDecl
    let hyp := decl.toExpr
    let t := decl.type.consumeMData
    -- An eventual premise only certifies values on its own filter.
    if t.isAppOfArity `Filter.Eventually 3 then
      unless ← withReducibleAndInstances <| isDefEq src t.appArg! do continue
      unless ← withReducibleAndInstances <| isDefEq ty t.getAppArgs[0]! do continue
      let h := (mkApp t.appFn!.appArg! (.bvar 0)).headBeta
      for fact in (eventualFacts h).reverse do
        body := .lam `hEventually fact (body.liftLooseBVars 0 1) .default
      continue
    unless t.isAppOfArity `Filter.Tendsto 5 do continue
    unless ← withReducibleAndInstances <| isDefEq src t.getAppArgs[3]! do continue
    unless ← withReducibleAndInstances <| isDefEq ty t.getAppArgs[0]! do continue
    if t.getAppArgs[1]!.isAppOf `Matrix then
      for hd in ← getLocalHyps do
        unless (← inferType hd).isAppOf `Ne do continue
        try
          let pf ← mkAppM ``matrixTail #[hyp, hd]
          checkWithKernel pf
          let p := (← inferType pf).appFn!.appArg!
          let h := (mkApp p (.bvar 0)).headBeta
          body := .lam `hUnit h (body.liftLooseBVars 0 1) .default
          break
        catch _ => pure ()
    unless t.getAppArgs[1]!.isConstOf `Real do continue
    let pos ← inferType (mkConst ``posTail)
    let top ← inferType (mkConst ``realTail)
    let rules ← if ← withReducibleAndInstances <| isDefEq t.appArg! pos.appArg! then
        pure #[``widthTail, ``widthPositive]
      else if ← withReducibleAndInstances <| isDefEq t.appArg! top.appArg! then
        pure #[``divergingTail, ``divergingPositive]
      else continue
    for rule in rules do
      let pf ← mkAppM rule #[hyp]
      let p := (← inferType pf).appFn!.appArg!
      let h := (mkApp p (.bvar 0)).headBeta
      if (h.find? needsBound).isSome then continue
      body := .lam `hWidth h (body.liftLooseBVars 0 1) .default
  return .lam n ty body bi

private theorem ofUIoc {a b x : ℝ} (hx : x ∈ Set.uIoc a b) : x ∈ Set.uIcc a b :=
  Set.uIoc_subset_uIcc hx

private theorem ofIcc {a b x : ℝ} (hx : x ∈ Set.Icc a b) : x ∈ Set.uIcc a b :=
  Set.Icc_subset_uIcc hx

private theorem ofIoc {a b x : ℝ} (hx : x ∈ Set.Ioc a b) : x ∈ Set.Icc a b :=
  Set.Ioc_subset_Icc_self hx

private theorem ofIco {a b x : ℝ} (hx : x ∈ Set.Ico a b) : x ∈ Set.Icc a b :=
  Set.Ico_subset_Icc_self hx

-- Restrict only a function used as a summand or factor on the specified range.
private def onRange (s fn : Expr) : MetaM Expr := do
  let s := s.consumeMData
  let f := fn.consumeMData.headBeta
  unless f.isLambda do return fn
  if s.isAppOf `Finpartition.parts then
    return ← withLocalDeclD `i f.bindingDomain! fun i => do
      let mem ← mkAppM ``Membership.mem #[s, i]
      withLocalDeclD `hPart mem fun h => mkLambdaFVars #[i, h] (mkApp f i).headBeta
  if s.isAppOfArity `Finset.filter 4 then
    let pred := s.getAppArgs[1]!
    return ← withLocalDeclD `i f.bindingDomain! fun i => do
      withLocalDeclD `hFilter (mkApp pred i).headBeta fun h => mkLambdaFVars #[i, h] (mkApp f i).headBeta
  unless s.isAppOfArity `Finset.range 1 do return fn
  withLocalDeclD `i (mkConst `Nat) fun i => do
    let lt ← mkAppM ``LT.lt #[i, s.appArg!]
    withLocalDeclD `hRange lt fun h => mkLambdaFVars #[i, h] (mkApp f i).headBeta

-- Restrict pointwise side conditions to the actual window. An ordinary ordered
-- interval is available only after checking its orientation in the outer context.
private def onInterval (fn a b : Expr) : MetaM Expr := do
  let f := fn.consumeMData.headBeta
  unless (f.isLambda || f.isAppOfArity `HSMul.hSMul 6) && (f.find? needsBound).isSome do return fn
  let window ← if (← evidence (← mkLE a b) #[] 8).isSome then
      mkAppM ``Set.Icc #[a, b]
    else mkAppM ``Set.uIcc #[a, b]
  let n := if f.isLambda then f.bindingName! else `x
  withLocalDeclD n (mkConst `Real) fun x => do
    withLocalDeclD `hWindow (← mkAppM ``Membership.mem #[window, x]) fun h =>
      mkLambdaFVars #[x, h] (mkApp f x).headBeta

-- Only the function is restricted. The set, its defining map and the
-- integrability obligation are inspected in the original context.
private def onSet (fn domain : Expr) : MetaM Expr := do
  let f := fn.consumeMData.headBeta
  unless f.isLambda && (f.find? needsBound).isSome do return fn
  withLocalDeclD `x f.bindingDomain! fun x => do
    let (y, s) := if domain.isAppOfArity `Set.preimage 4 then
        ((mkApp domain.appFn!.appArg! x).headBeta, domain.appArg!)
      else (x, domain)
    let h ← mkAppM ``Membership.mem #[s, y]
    if s.isAppOf `Set.Ioi && (← inferType y).isConstOf `Real then
      let a := s.appArg!
      let zero ← mkAppOptM ``OfNat.ofNat #[some (mkConst `Real), some (mkRawNatLit 0), none]
      if let some ha ← evidence (← mkLE zero a) #[] 8 then
        let hh ← mkAppM ``LT.lt #[a, y]
        withLocalDeclD `hMem h fun mem => do
          unless ← isDefEq h hh do return fn
          let pf ← mkAppM ``lt_of_le_of_lt #[ha, mkExpectedPropHint mem hh]
          checkWithKernel pf
          withLocalDeclD `hPos (← inferType pf) fun pos =>
            mkLambdaFVars #[x, mem, pos] (mkApp f x).headBeta
      else withLocalDeclD `hMem h fun mem => mkLambdaFVars #[x, mem] (mkApp f x).headBeta
    else withLocalDeclD `hMem h fun mem => mkLambdaFVars #[x, mem] (mkApp f x).headBeta

private def scopedArgs? (e : Expr) : MetaM (Option (Array Expr)) := do
  let some op := e.getAppFn.constName? | return none
  if op == `AbsolutelyContinuousOnInterval && e.getAppNumArgs ≥ 3 && (← isProp e) then
    let a := e.getAppArgs
    let i := a.size - 3
    return some (a.set! i (← onInterval a[i]! a[i+1]! a[i+2]!))
  -- Restrict the two functions in an equality on a set to that set.
  -- ContinuousOn and DifferentiableOn use their explicit set in the same way.
  if #[`Set.EqOn, `ContinuousOn, `DifferentiableOn].contains op && (← isProp e) then
    let mut a := e.getAppArgs
    let last := a.size - 1
    let s := a[last]!
    for i in [last - (if op == `Set.EqOn then 2 else 1):last] do
      a := a.set! i (← onSet a[i]! s)
    return some a
  -- Continuity and derivatives within a set also use the value at the
  -- base point, which need not itself belong to the set.
  if #[`HasDerivWithinAt, `HasFDerivWithinAt, `ContinuousWithinAt,
      `DifferentiableWithinAt].contains op && (← isProp e) then
    let a := e.getAppArgs
    let last := a.size - 1
    let i := last - (if op == `HasDerivWithinAt || op == `HasFDerivWithinAt then 3 else 2)
    let fn := a[i]!
    let atPoint := (mkApp fn a[last]!).headBeta
    return some ((a.set! i (← onSet fn a[last - 1]!)).push atPoint)
  -- Closure under pointwise operations preserves the domain of each
  -- continuous factor. Only transfer the scope to the matching function.
  if #[`ContinuousOn.add, `ContinuousOn.sub, `ContinuousOn.mul, `ContinuousOn.pow,
      `ContinuousOn.inv₀, `ContinuousOn.div, `ContinuousOn.aestronglyMeasurable,
      `ContinuousOn.intervalIntegrable, `ContinuousWithinAt.mul,
      `ContinuousWithinAt.add, `ContinuousWithinAt.sub, `ContinuousWithinAt.pow,
      `ContinuousWithinAt.inv₀, `HasDerivWithinAt.const_sub].contains op then
    let mut a := e.getAppArgs
    let mut points := #[]
    for arg in e.getAppArgs do
      let t ← inferType arg
      let within := t.isAppOf `ContinuousWithinAt || t.isAppOf `HasDerivWithinAt
      unless within || t.isAppOf `ContinuousOn do continue
      let s := if within then t.appFn!.appArg! else t.appArg!
      let fn := if t.isAppOf `HasDerivWithinAt then t.appFn!.appFn!.appFn!.appArg!
        else if within then t.appFn!.appFn!.appArg! else t.appFn!.appArg!
      for i in [:a.size] do
        let g := a[i]!
        unless g.isLambda && (g.find? needsBound).isSome do continue
        if g == fn || (← withReducibleAndInstances <| isDefEq g fn) then
          a := a.set! i (← onSet g s)
          if within then points := points.push (mkApp g t.appArg!).headBeta
    return some (a ++ points)
  -- The source and target functions in absolute continuity congruence
  -- agree only on the given closed interval, in either orientation.
  if e.isAppOfArity `AbsolutelyContinuousOnInterval.congr 8 then
    let a := e.getAppArgs
    let s ← mkAppM ``Set.uIcc #[a[4]!, a[5]!]
    let f ← onSet a[2]! s
    let g ← onSet a[3]! s
    return some ((a.set! 2 f).set! 3 g)
  -- These congruences compare functions only on their common domain.
  -- Match the EqOn premise to the set in the conclusion. Measures and
  -- proof arguments stay in the surrounding scope.
  if #[`ContinuousOn.congr, `MeasureTheory.IntegrableOn.congr_fun,
      `MeasureTheory.setIntegral_congr_fun].contains op then
    let t ← inferType e
    let s? := if t.isAppOf `ContinuousOn then some t.appArg!
      else if t.isAppOfArity `MeasureTheory.IntegrableOn 8 then some t.appFn!.appArg!
      else if t.isAppOfArity `Eq 3 && t.appArg!.isAppOfArity `MeasureTheory.integral 7 &&
          t.appArg!.appFn!.appArg!.isAppOf `MeasureTheory.Measure.restrict then
        some t.appArg!.appFn!.appArg!.appArg!
      else none
    if let some s := s? then
      let mut a := e.getAppArgs
      for h in a do
        let eq ← inferType h
        unless eq.isAppOf `Set.EqOn && eq.appArg! == s do continue
        let fs := #[eq.appFn!.appArg!, eq.appFn!.appFn!.appArg!]
        for i in [:a.size] do
          if fs.contains a[i]! then a := a.set! i (← onSet a[i]! s)
        return some a
  -- In a dominated integrability proof, restrict the function in the
  -- conclusion to the actual measure. The majorant has its own obligations.
  if op == `MeasureTheory.Integrable.mono' then
    let t ← inferType e
    if t.isAppOfArity `MeasureTheory.Integrable 7 && t.appArg!.isAppOf `MeasureTheory.Measure.restrict then
      let mut args := e.getAppArgs
      for i in [:args.size] do
        if args[i]! == t.appFn!.appArg! then
          args := args.set! i (← onSet args[i]! t.appArg!.appArg!)
      return some args
  -- The function arguments to the algebraic closure lemmas are guarded
  -- by their own integrability premises, including in nested integrals.
  if #[`IntervalIntegrable.add, `IntervalIntegrable.sub, `IntervalIntegrable.smul,
      `IntervalIntegrable.neg, `IntervalIntegrable.mul_const, `IntervalIntegrable.const_mul,
      `IntervalIntegrable.mul_continuousOn, `IntervalIntegrable.continuousOn_mul].contains op then
    let mut args := e.getAppArgs
    let mut changed := false
    for arg in args do
      let t ← inferType arg
      let (fn, lower, upper) ← if t.isAppOfArity `IntervalIntegrable 7 then
          pure (t.getAppArgs[3]!, t.appFn!.appArg!, t.appArg!)
        else if t.isAppOf `ContinuousOn && t.appArg!.isAppOf `Set.uIcc then
          -- The continuous factor in mul_continuousOn and continuousOn_mul
          -- has its own window, even if the integrable factor is constant.
          pure (t.appFn!.appArg!, t.appArg!.appFn!.appArg!, t.appArg!.appArg!)
        else continue
      for i in [:args.size] do
        -- ContinuousOn.inv₀ produces the pointwise inverse g⁻¹, while
        -- the product often uses the eta-expanded function x ↦ (g x)⁻¹.
        if args[i]! == fn || (t.isAppOf `ContinuousOn && args[i]!.isLambda &&
            (← withReducibleAndInstances <| isDefEq args[i]! fn)) then
          args := args.set! i (← onInterval args[i]! lower upper)
          changed := true
    if changed then return some args
  -- The pointwise premise in a norm estimate quantifies over the same
  -- window as the integral on its left. Scope only that integrand, even
  -- when the upper bound contains a different function of the same type.
  if #[`intervalIntegral.norm_integral_le_of_norm_le_const,
      `intervalIntegral.norm_integral_le_of_norm_le_const_ae,
      `intervalIntegral.norm_integral_le_of_norm_le,
      `intervalIntegral.norm_integral_le_integral_norm,
      `intervalIntegral.norm_integral_le_integral_norm_uIoc].contains op then
    let t ← inferType e
    if t.isAppOfArity `LE.le 4 && t.appFn!.appArg!.isAppOf `Norm.norm then
      let integral := t.appFn!.appArg!.appArg!
      if integral.isAppOfArity `intervalIntegral 7 then
        let a := integral.getAppArgs
        let mut args := e.getAppArgs
        for i in [:args.size] do
          if args[i]! == a[3]! then
            args := args.set! i (← onInterval args[i]! a[4]! a[5]!)
        return some args
  -- Congruence and interval conversion lemmas pass the integrand separately
  -- from its interval. Recover that interval from the instantiated conclusion.
  if #[`intervalIntegral.integral_same, `intervalIntegral.integral_of_le,
      `intervalIntegral.integral_smul,
      `intervalIntegral.integral_add, `intervalIntegral.integral_sub,
      `intervalIntegral.integral_neg, `intervalIntegral.integral_mul_const, `intervalIntegral.integral_const_mul,
      `intervalIntegral.integral_div, `intervalIntegral.integral_congr, `intervalIntegral.integral_congr_ae,
      `IntervalIntegrable.congr, `IntervalIntegrable.congr_ae,
      `intervalIntegrable_iff_integrableOn_Icc_of_le, `intervalIntegrable_iff_integrableOn_Ioc_of_le,
      `intervalIntegrable_iff].contains op then
    let t ← inferType e
    let lhs := if t.isAppOfArity `Eq 3 || t.isAppOfArity `Iff 2 then t.appFn!.appArg! else t
    if lhs.isAppOfArity `IntervalIntegrable 7 || lhs.isAppOfArity `intervalIntegral 7 then
      let a := lhs.getAppArgs
      let j := if lhs.isAppOf `intervalIntegral then 4 else 5
      let mut args := e.getAppArgs
      let mut functions := #[a[3]!]
      if lhs.isAppOf `IntervalIntegrable then
        for arg in args do
          let ty ← inferType arg
          if ty.isAppOfArity `IntervalIntegrable 7 && ty.getAppArgs[5]! == a[j]! &&
              ty.getAppArgs[6]! == a[j+1]! then
            functions := functions.push ty.getAppArgs[3]!
      if t.isAppOfArity `Eq 3 then
        let rhs := t.appArg!
        for arg in args do
          if arg.isLambda && (rhs.find? fun r =>
              r.isAppOfArity `intervalIntegral 7 && r.getAppArgs[3]! == arg &&
              r.getAppArgs[4]! == a[j]! && r.getAppArgs[5]! == a[j+1]!).isSome then
            functions := functions.push arg
      for i in [:args.size] do
        let fn := args[i]!
        if functions.contains fn || (t.isAppOfArity `Eq 3 && t.appArg!.isAppOfArity `intervalIntegral 7 &&
            fn == t.appArg!.getAppArgs[3]!) then
          args := args.set! i (← onInterval fn a[j]! a[j+1]!)
      return some args
  -- A conjunction can state regularity before the quantity it bounds.
  -- Check that premise independently and let it guard only its right operand.
  -- Projections repeat both propositions as implicit arguments. Keep the
  -- proof of the pair in its original context when checking those arguments.
  if (op == `And && e.getAppNumArgs == 2) ||
      (#[`And.left, `And.right].contains op && e.getAppNumArgs == 3) then
    let args := e.getAppArgs
    let p := args[0]!
    if analyticResult p || p.isAppOf `MeasureTheory.MemLp || p.isAppOf `MeasureTheory.IntegrableOn ||
        p.isAppOf `Filter.Eventually then
      return some (args.set! 1 (mkLambda `hDomain .default p (args[1]!.liftLooseBVars 0 1)))
  -- Use the two cases of ite in their respective branches. The condition
  -- and the decision procedure are still checked in the original context.
  if op == `ite && e.getAppNumArgs == 5 then
    let a := e.getAppArgs
    let yes := mkLambda `hThen .default a[1]! (a[3]!.liftLooseBVars 0 1)
    let no := mkLambda `hElse .default (mkNot a[1]!) (a[4]!.liftLooseBVars 0 1)
    return some ((a.set! 3 yes).set! 4 no)
  -- A reduction proof contains both branches as theorem arguments. Recover
  -- the actual conditional and check its decision and proof in the outer scope.
  if #[`ite_eq_left, `ite_eq_right, `ite_eq_left_of_eq_true, `ite_eq_right_of_eq_false, `ite_congr].contains op then
    let t ← inferType e
    if t.isAppOfArity `Eq 3 then
      let lhs := t.appFn!.appArg!.consumeMData
      let rhs := t.appArg!.consumeMData
      if lhs.isAppOfArity `ite 5 then
        let args := if rhs.isAppOfArity `ite 5 then lhs.getAppArgs ++ rhs.getAppArgs
          else lhs.getAppArgs
        -- Keep every argument not already visited as part of a conditional.
        let rest := e.getAppArgs.filter fun a => !args.contains a
        return some (if rhs.isAppOfArity `ite 5 then rest ++ #[lhs, rhs] else rest.push lhs)
  if #[`Finset.sum_add_distrib, `Finset.prod_pow_eq_pow_sum, `continuous_finsetSum, `Finset.prod_coe_sort].contains op then
    let a := e.getAppArgs
    for s in a do
      if s.isAppOf `Finset.range || s.isAppOf `Finpartition.parts then
        let mut args := a
        for i in [:a.size] do
          let x := a[i]!.consumeMData
          unless x.isLambda do continue
          unless (x.find? needsBound).isSome do continue
          if ← isProof x then continue
          if ← isDefEq x.bindingDomain! (← inferType s).appArg! then
            args := args.set! i (← onRange s x)
        return some args
  -- The derivative summand is evaluated on exactly the set in the conclusion.
  if op == `HasDerivAt.fun_sum then
    let t ← inferType e
    if t.isAppOf `HasDerivAt then
      let sum := t.appFn!.appArg!
      if sum.isAppOfArity `Finset.sum 5 then
        let fn := sum.appArg!
        let scopedFn ← onRange sum.appFn!.appArg! fn
        return some (e.getAppArgs.map fun a => if a == fn then scopedFn else a)
  -- Equality elimination checks the motive at the original point with
  -- reflexivity and at the transported point with the supplied equality.
  if (op == `Eq.rec || op == `Eq.ndrec) && e.getAppNumArgs == 6 then
    let a := e.getAppArgs
    let motive := a[2]!.consumeMData
    if motive.isLambda && (motive.find? needsBound).isSome then
      let refl ← mkEqRefl a[1]!
      let lhs := if op == `Eq.rec then mkApp2 motive a[1]! refl else mkApp motive a[1]!
      let rhs := if op == `Eq.rec then mkApp2 motive a[4]! a[5]! else mkApp motive a[4]!
      return some ((a.set! 2 lhs.headBeta).push rhs.headBeta)
  -- A rewrite by congrArg uses the function at both endpoints of the equality.
  -- Check both applications, the equality proof and the original arguments.
  if op == `congrArg && e.getAppNumArgs == 6 then
    let a := e.getAppArgs
    let fn := a[4]!.consumeMData
    if fn.isLambda && (fn.find? needsBound).isSome then
      let lhs := (mkApp fn a[2]!).headBeta
      let rhs := (mkApp fn a[3]!).headBeta
      return some ((a.set! 4 lhs).push rhs)
  -- Finset.mem_range supplies the bound at each index. In a congruence,
  -- keep the two ranges separate and still visit the proof of equality.
  if (#[`Finset.sum, `Finset.prod].contains op && e.getAppNumArgs == 5) ||
      (#[`Finset.mul_sum, `Finset.sum_mul].contains op && e.getAppNumArgs == 6) then
    let a := e.getAppArgs
    return some (a.set! 4 (← onRange a[3]! a[4]!))
  if #[`Finset.sum_congr, `Finset.prod_congr].contains op && e.getAppNumArgs == 9 then
    let a := e.getAppArgs
    let lhs ← onRange a[2]! a[5]!
    let rhs ← onRange a[3]! a[6]!
    return some ((a.set! 5 lhs).set! 6 rhs)
  -- These equalities use their summands only on the finite sets in
  -- the statement. The range successor case also includes its endpoint.
  if #[`map_sum, `Finset.sum_range_zero, `Finset.sum_range_diag_flip, `Finset.sum_range_succ, `Finset.sum_range_succ', `Finset.sum_range_add].contains op then
    let t ← inferType e
    if t.isAppOfArity `Eq 3 then
      let a := e.getAppArgs
      if a.any (fun x => x.isLambda && (x.find? needsBound).isSome) then
        let rest := a.filter fun x => !(x.isLambda && (t.find? (· == x)).isSome)
        if rest.size < a.size then return some (rest.push t)
  -- The curried function in sum_comm is used only on the two ranges
  -- in its conclusion. Inspect both iterated sums with their actual binders.
  if #[`congr, `congrFun', `congrFun].contains op then
    let t ← inferType e
    if t.isAppOfArity `Eq 3 then
      let a := e.getAppArgs
      let rest := a.filter fun x => !(x.isAppOfArity `Filter.Tendsto 3 &&
        (t.find? (· == x)).isSome)
      if rest.size < a.size then return some (rest.push t)
  if #[`Finset.sum_comm, `Finset.sum_range_diag_flip].contains op then
    let t ← inferType e
    if t.isAppOfArity `Eq 3 then
      let a := e.getAppArgs
      -- The final argument is the bivariate summand. Its applications on
      -- both sides are checked under the binders of the two iterated sums.
      if a.back!.consumeMData.isLambda && t.appArg!.isAppOf `Finset.sum &&
          t.appFn!.appArg!.isAppOf `Finset.sum then
        return some (a.pop.push t)
  if op == `congrArg₂ then
    let t ← inferType e
    if t.isAppOfArity `Eq 3 then
      let a := e.getAppArgs
      let rest := a.filter fun x => !(x.isLambda && (t.find? (· == x)).isSome)
      if rest.size < a.size then return some (rest.push t)
  if op == `Finset.smul_sum && e.getAppNumArgs == 8 then
    let a := e.getAppArgs
    return some (a.set! 6 (← onRange a[7]! a[6]!))
  -- filter_upwards elaborates to modus ponens on two sets belonging
  -- to the same filter. Only its set arguments are evaluated eventually.
  if #[`Filter.mp_mem, `Filter.univ_mem', `Filter.mem_of_superset].contains op then
    let a := e.getAppArgs
    let t ← inferType e
    if t.isAppOfArity `Membership.mem 5 && t.getAppArgs[1]!.isAppOf `Filter then
      let src := t.appFn!.appArg!
      let mut args := a
      for i in [:a.size] do
        let x := a[i]!
        if x.isLambda || x.isAppOf `Set.ofPred then
          if ← withReducibleAndInstances <| isDefEq (← inferType x) t.getAppArgs[0]! then
            args := args.set! i (← underFilter x src)
      return some args
  -- An element of a filter is tested only eventually on that filter.
  if op == `Membership.mem && e.getAppNumArgs == 5 then
    let a := e.getAppArgs
    if a[3]!.isLambda then
      let applied := (mkApp a[3]! a[4]!).headBeta
      if ← withReducibleAndInstances <| isDefEq e applied then return some (a.set! 3 applied)
    if a[3]!.isAppOfArity `Set.ofPred 2 && a[3]!.appArg!.isLambda then
      let applied := (mkApp a[3]!.appArg! a[4]!).headBeta
      if ← withReducibleAndInstances <| isDefEq e applied then
        return some ((a.set! 3 applied))
    if a[1]!.isAppOf `Filter then
      return some (a.set! 4 (← underFilter a[4]! a[3]!))
  if op == `Filter.IsBoundedUnder && e.getAppNumArgs == 5 then
    let a := e.getAppArgs
    return some (a.set! 4 (← underFilter a[4]! a[3]!))
  if op == `Filter.map && e.getAppNumArgs == 4 then
    let a := e.getAppArgs
    return some (a.set! 2 (← underFilter a[2]! a[3]!))
  -- Recover each family and its own source filter from its uniform limit.
  -- In a congruence or composition, inspect both the premise and conclusion.
  let uniformRule := #[`TendstoUniformlyOn.congr, `TendstoUniformlyOn.tendsto_at,
    `UniformContinuous.comp_tendstoUniformlyOn].contains op
  if uniformRule || #[`TendstoUniformly, `TendstoUniformlyOn, `Metric.tendstoUniformly_iff,
      `Metric.tendstoUniformlyOn_iff].contains op then
    let ts ← if op == `TendstoUniformly || op == `TendstoUniformlyOn then pure #[e]
      else if uniformRule then (e.getAppArgs.push e).mapM inferType
      else pure #[← inferType e]
    let mut args := e.getAppArgs
    for t in ts do
      let t := if t.isAppOfArity `Iff 2 then t.appFn!.appArg! else t
      unless t.isAppOfArity `TendstoUniformly 7 || t.isAppOfArity `TendstoUniformlyOn 8 do continue
      let a := t.getAppArgs
      for i in [:args.size] do
        if args[i]! == a[4]! then
          let f := a[4]!.consumeMData.headBeta
          let family ← if a.size == 8 && f.isLambda then
              withLocalDeclD f.bindingName! f.bindingDomain! fun q => do
                mkLambdaFVars #[q] (← onSet (f.bindingBody!.instantiate1 q) a[7]!)
            else pure f
          args := args.set! i (← underFilter family a[6]!)
        -- Only the approximating family can use eventual facts about its index.
        else if a.size == 8 && args[i]! == a[5]! then
          args := args.set! i (← onSet a[5]! a[7]!)
    return some args
  if op == `Filter.Tendsto && (e.getAppNumArgs == 5 || e.getAppNumArgs == 4) then
    let a := e.getAppArgs
    return some (a.set! 2 (← underFilter a[2]! a[3]!))
  -- Both functions in Tendsto.congr' are evaluated on the same source filter.
  -- Its equality proof may elaborate directly to an Eventually predicate.
  if op == `Filter.Tendsto.congr' && e.getAppNumArgs == 8 then
    let mut a := e.getAppArgs
    let t ← inferType e
    if t.isAppOfArity `Filter.Tendsto 5 then
      let src := t.getAppArgs[3]!
      for i in [2:6] do
        let x := a[i]!
        if (x.find? needsBound).isSome then
          a := a.set! i (← underFilter x src)
      return some a
  if op == `Filter.eventually_curry_iff then
    let t ← inferType e
    if t.isAppOfArity `Iff 2 then
      let lhs := t.appFn!.appArg!
      if lhs.isAppOfArity `Filter.Eventually 3 then
        let mut a := e.getAppArgs
        for i in [:a.size] do
          if a[i]! == lhs.appFn!.appArg! then
            a := a.set! i (← underFilter a[i]! lhs.appArg!)
        return some a
  -- Both predicates of monotonicity and modus ponens are evaluated
  -- on the source filter. The implication proof keeps its own binders.
  if #[`Filter.Eventually.mono, `Filter.Eventually.mp, `Filter.Eventually.and].contains op then
    let mut a := e.getAppArgs
    -- A premise can name its filter with a let. In that case recover the
    -- filter from the instantiated conclusion of the same application.
    for h in e.getAppArgs.push e do
      let t ← inferType h
      unless t.isAppOfArity `Filter.Eventually 3 do continue
      let predTy ← inferType t.appFn!.appArg!
      for i in [:a.size] do
        let x := a[i]!
        unless (x.find? needsBound).isSome do continue
        if ← withReducibleAndInstances <| isDefEq (← inferType x) predTy then
          a := a.set! i (← underFilter x t.appArg!)
      return some a
  if op == `HasDerivAt.congr_of_eventuallyEq then
    let mut a := e.getAppArgs
    for h in e.getAppArgs.push e do
      let t ← inferType h
      if t.isAppOfArity `Filter.EventuallyEq 5 then
        let args := t.getAppArgs
        for i in [:a.size] do
          if a[i]! == args[3]! || a[i]! == args[4]! then
            a := a.set! i (← underFilter a[i]! args[2]!)
      if t.isAppOfArity `Filter.Eventually 3 then
        for i in [:a.size] do
          if a[i]! == t.appFn!.appArg! then
            a := a.set! i (← underFilter a[i]! t.appArg!)
    return some a
  if op == `Filter.eventually_of_mem && e.getAppNumArgs == 6 then
    let a := e.getAppArgs
    return some (a.set! 2 (← underFilter a[2]! a[1]!))
  if op == `Filter.Eventually && e.getAppNumArgs == 3 then
    let a := e.getAppArgs
    return some (a.set! 1 (← underFilter a[1]! a[2]!))
  if op == `Filter.EventuallyEq && e.getAppNumArgs == 5 then
    let a := e.getAppArgs
    return some ((a.set! 3 (← underFilter a[3]! a[2]!)).set! 4 (← underFilter a[4]! a[2]!))
  -- In a pointwise composition the inner function is evaluated at this input.
  if (op == `Function.comp || op == `Function.comp_apply) && e.getAppNumArgs == 6 then
    let a := e.getAppArgs
    let inner := (mkApp a[4]! a[5]!).headBeta
    return some (((a.set! 4 inner)).set! 3 (mkApp a[3]! inner).headBeta)
  if op == `tendsto_zero_iff_norm_tendsto_zero then
    let t ← inferType e
    if t.isAppOfArity `Iff 2 && t.appFn!.appArg!.isAppOfArity `Filter.Tendsto 5 then
      let lhs := t.appFn!.appArg!.getAppArgs
      let mut a := e.getAppArgs
      for i in [:a.size] do
        if a[i]! == lhs[2]! then a := a.set! i (← underFilter a[i]! lhs[3]!)
      return some a
  if op == `Function.comp && e.getAppNumArgs == 5 then
    let a := e.getAppArgs
    if a[3]!.consumeMData.isLambda then
      let composed ← withLocalDeclD `i a[0]! fun i => do
        let arg := (mkApp a[4]! i).headBeta
        mkLambdaFVars #[i] (mkApp a[3]! arg).headBeta
      return some (a.set! 3 composed)
  -- The summand is curried in the opposite order to the limit function.
  -- The last five arguments are the family, source, limit, finite set and
  -- pointwise proof. Keep all premises and use the source of this conclusion.
  if #[`tendsto_finsetSum, `tendsto_finsetProd].contains op && e.getAppNumArgs == 11 then
    let a := e.getAppArgs
    let t ← inferType e
    let f := a[6]!.consumeMData
    if f.isLambda && t.isAppOfArity `Filter.Tendsto 5 && t.getAppArgs[3]! == a[7]! then
      let family ← withLocalDeclD f.bindingName! f.bindingDomain! fun i => do
        let g ← underFilter (f.bindingBody!.instantiate1 i) a[7]!
        mkLambdaFVars #[i] g
      return some (a.set! 6 (← onRange a[9]! family))
  -- In a limit combinator, pair each function with its own Tendsto premise.
  unless #[`tendsto_nhds_unique, `Filter.Tendsto.pow, `Filter.Tendsto.ofReal, `Filter.Tendsto.mono_right, `tendsto_nhds,
      `Metric.tendsto_nhds, `tendsto_nhds_of_tendsto_nhdsWithin, `squeeze_zero', `Filter.Tendsto.smul, `Filter.Tendsto.eventually,
      `Filter.Tendsto.eventually_ne, `Filter.Tendsto.comp, `Filter.Tendsto.const_mul, `Filter.Tendsto.mul,
      `Filter.Tendsto.add, `Filter.Tendsto.max, `Filter.Tendsto.min,
      `Filter.Tendsto.sub_const, `Filter.Tendsto.const_sub, `Filter.Tendsto.sub, `Filter.Tendsto.neg, `Filter.Tendsto.div,
      `Filter.Tendsto.div_const, `Filter.Tendsto.norm, `Filter.Tendsto.mul_const,
      `Filter.Tendsto.const_mul_atTop, `Filter.Tendsto.pos_mul_atTop,
      `Filter.Tendsto.mono_left, `Filter.Tendsto.atTop_add, `Filter.Tendsto.neg_mul_atTop, `Filter.Tendsto.isBoundedUnder_le].contains op do return none
  let mut a := e.getAppArgs
  for h in e.getAppArgs.push e do
    let t ← inferType h
    let t := if t.isAppOfArity `Iff 2 then t.appFn!.appArg! else t
    if t.isAppOfArity `Filter.Tendsto 5 then
      let args := t.getAppArgs
      for i in [:a.size] do
        if (a[i]!.find? needsBound).isSome && a[i]! == e.getAppArgs[i]! && (← withReducibleAndInstances <| isDefEq a[i]! args[2]!) then
          a := a.set! i (← underFilter a[i]! args[3]!)
  return some a

-- Open binders one at a time. A later hypothesis, a sibling branch or a
-- bound on different operands cannot certify an earlier occurrence.
private partial def visit (facts : DiscrTree Name) (proofs : Array Expr)
    (certificates : Name → Array Expr) (seen : IO.Ref (Std.HashSet (Option FVarId × Bool × Expr)))
    (lemmas : Array Name) (e : Expr) : MetaM (Option String) := do
  if (e.find? needsBound).isNone then return none
  let ctx ← getLCtx
  let scope := if ctx.isEmpty then none else ctx.lastDecl.map (·.fvarId)
  let key := (scope, false, e)
  if (← seen.get).contains key then return none
  seen.modify (·.insert key)
  if (← seen.get).size % 1024 == 0 then Core.checkSystem "domain traversal"
  match e with
  | .forallE n ty body bi | .lam n ty body bi =>
    if let some msg ← visit facts proofs certificates seen lemmas ty then return some msg
    withLocalDecl n bi ty fun x => do
      let body := body.instantiate1 x
      if ty.isAppOfArity `ite 5 then
        let pf? ← try pure (some (← mkAppM ``halfPlaneNe #[x])) catch _ => pure none
        if let some pf := pf? then
          return ← withLetDecl `hNonzero (← inferType pf) pf fun _ => visit facts proofs certificates seen lemmas body
      if ty.isAppOfArity `Subtype 2 then
        let pf ← mkAppM ``Subtype.property #[x]
        let prop := (← inferType pf).headBeta
        if boundResult prop then
          return ← withLetDecl `hSubtype prop pf fun _ => visit facts proofs certificates seen lemmas body
      if ty.isAppOfArity `LT.lt 4 && ty.getAppArgs[0]!.isConstOf `Real &&
          ty.appFn!.appArg!.isAppOf `abs then
        let pf ← mkAppM ``absLtNe #[x]
        return ← withLetDecl `hNonzero (← inferType pf) pf fun _ => visit facts proofs certificates seen lemmas body
      -- In the other branch of x ≤ y, a nonnegative threshold gives x > 0.
      if ty.isAppOfArity `Not 1 && ty.appArg!.isAppOfArity `LE.le 4 &&
          ty.appArg!.getAppArgs[0]!.isConstOf `Real then
        let y := ty.appArg!.appArg!
        let zero ← mkAppOptM ``OfNat.ofNat #[some (mkConst `Real), some (mkRawNatLit 0), none]
        let goal ← mkAppM ``LE.le #[zero, y]
        if let some hy ← evidence goal lemmas 8 then
          let pf ← mkAppM ``exceedsNonneg #[x, hy]
          return ← withLetDecl `hNonzero (← inferType pf) pf fun _ => visit facts proofs certificates seen lemmas body
      if ty.isAppOfArity `Membership.mem 5 && ty.getAppArgs[0]!.isConstOf `Real then
        let s := ty.appFn!.appArg!
        if s.isAppOf `Set.uIoc || s.isAppOf `Set.Icc then
          let pf ← mkAppM (if s.isAppOf `Set.uIoc then ``ofUIoc else ``ofIcc) #[x]
          return ← withLetDecl `hWindow (← inferType pf) pf fun _ =>
            visit facts proofs certificates seen lemmas body
        if s.isAppOf `Set.Ioc || s.isAppOf `Set.Ico then
          let pf ← mkAppM (if s.isAppOf `Set.Ioc then ``ofIoc else ``ofIco) #[x]
          return ← withLetDecl `hClosed (← inferType pf) pf fun _ =>
            visit facts proofs certificates seen lemmas body
      if ty.isAppOf `Membership.mem && ty.getAppArgs.any (·.isAppOf `Finpartition.parts) then
        let pf ← mkAppM ``memberCardBound #[x]
        return ← withLetDecl `hCard (← inferType pf) pf fun _ => visit facts proofs certificates seen lemmas body
      -- A pointwise congruence proof receives membership in its actual range.
      if ty.isAppOf `Membership.mem && ty.getAppArgs.any (·.isAppOfArity `Finset.range 1) then
        let pf? : Option Expr ← try
          let pf ← mkAppM ``rangeLT #[x]
          pure (some pf)
        catch _ => pure none
        if let some pf := pf? then
          return ← withLetDecl `hRange (← inferType pf) pf fun _ => visit facts proofs certificates seen lemmas body
      visit facts proofs certificates seen lemmas body
  | .letE n ty val body _ =>
    if let some msg ← visit facts proofs certificates seen lemmas ty then return some msg
    if let some msg ← visit facts proofs certificates seen lemmas val then return some msg
    withLetDecl n ty val fun x => visit facts proofs certificates seen lemmas (body.instantiate1 x)
  | .mdata _ body | .proj _ _ body => visit facts proofs certificates seen lemmas body
  | .app f x =>
    -- A redex checks the argument and the body with that actual argument,
    -- so an applied function is not mistaken for a universally quantified one.
    if e.getAppFn.consumeMData.isLambda then
      for arg in e.getAppArgs do
        if let some msg ← visit facts proofs certificates seen lemmas arg then return some msg
      return ← visit facts proofs certificates seen lemmas (mkAppN e.getAppFn.consumeMData e.getAppArgs).headBeta
    -- In a pointwise scalar multiple the operand is used at the
    -- supplied argument. Verify the pointwise action before specializing.
    if e.isAppOfArity `HSMul.hSMul 7 then
      let fn := f.appArg!.consumeMData
      if fn.isLambda && (fn.find? needsBound).isSome then
        let applied := (mkApp fn x).headBeta
        let value? ← observing? (mkAppM ``HSMul.hSMul #[f.appFn!.appArg!, applied])
        if let some value := value? then
          if ← withReducibleAndInstances <| isDefEq e value then
            for arg in e.getAppArgs.set! 5 applied do
              if let some msg ← visit facts proofs certificates seen lemmas arg then return some msg
            return none
    if let some args ← scopedArgs? e then
      for i in [:args.size] do
        if let some msg ← visit facts proofs certificates seen lemmas args[i]! then
          return some s!"{msg} in {e.getAppFn.constName?.getD .anonymous} argument {i}"
      return none
    if needsBound e then
      let goals ←
        if natSub e then pure #[← mkLE x f.appArg!]
        else if e.isAppOf `Nat.pred then pure #[← mkLE (mkNatLit 1) x]
        else if e.isAppOf `Int.toNat then pure #[← mkLE (mkConst `Int.ofNat |>.app (mkNatLit 0)) x]
        else if e.isAppOf `Nat.card then pure #[← mkAppM `Finite #[x]]
        else if e.isAppOf `Module.finrank then
          pure #[mkAppN (mkConst `Module.Finite e.getAppFn.constLevels!) e.getAppArgs]
        else if e.isAppOf `ENNReal.toReal then
          let top ← mkAppOptM `Top.top #[some (← inferType x), none]
          pure #[← mkAppM ``Ne #[x, top]]
        else if analyticBound e then analyticGoals e
        else if e.isAppOf `Real.sqrt || e.isAppOf `Real.log then do
          let zero ← mkAppOptM ``OfNat.ofNat #[some (mkConst `Real), some (mkRawNatLit 0), none]
          pure #[← mkAppM (if e.isAppOf `Real.sqrt then ``LE.le else ``LT.lt) #[zero, x]]
        else if e.isAppOf `Inv.inv then
          if e.getAppArgs[0]!.isAppOf `Matrix then pure #[← mkAppM `IsUnit #[x]]
          else fieldNonzero x
        else if !e.getAppArgs[0]!.isConstOf `Nat then do
          if ← isDefEq (← inferType x) (← inferType f.appArg!) then fieldNonzero x
          else pure #[]
        else pure #[← mkAppM ``Ne #[x, mkNatLit 0], ← mkAppM ``Dvd.dvd #[x, f.appArg!]]
      -- Different numerators can share a denominator. Reuse only kernel-checked
      -- goals in this binder scope, separately from visited expression nodes.
      for goal in goals do
        let certified := (scope, true, goal)
        if (← seen.get).contains certified then continue
        let result ← tryCatchRuntimeEx
          (withCurrHeartbeats <| withTheReader Core.Context
            (fun ctx => { ctx with maxHeartbeats := 3500000 }) do
              return some (← evidence goal lemmas 8 proofs facts))
          (fun _ => pure none)
        -- Local proofs can also certify a denominator, radicand or logarithm
        -- argument in the statement. Retain their branch guards and check
        -- the certificate against the actual operand.
        if result.join.isNone then
          let recovered ← if goal.isAppOf `Ne || goal.isAppOf `LE.le || goal.isAppOf `LT.lt then
            tryCatchRuntimeEx
              (withCurrHeartbeats <| withTheReader Core.Context
                (fun ctx => { ctx with maxHeartbeats := 3500000 }) do
                  let g ← mkFreshExprSyntheticOpaqueMVar goal
                  fromWitnesses g.mvarId! (certificates goal.getAppFn.constName!)
                  let proof ← instantiateMVars g
                  if proof.hasMVar || proof.hasSorry then return false
                  checkWithKernel (mkExpectedPropHint proof goal)
                  return true)
              (fun _ => pure false)
          else pure false
          unless recovered do
            if result.isNone then return some s!"incomplete search for {← ppExpr goal}"
            return some s!"missing proof of {← ppExpr goal}"
        seen.modify (·.insert certified)
    if e.isAppOfArity `MeasureTheory.IntegrableOn 8 ||
        (e.isAppOfArity `MeasureTheory.integral 7 && f.appArg!.isAppOf `MeasureTheory.Measure.restrict) ||
        (e.isAppOfArity `MeasureTheory.Integrable 7 && x.isAppOf `MeasureTheory.Measure.restrict) then
      let args := e.getAppArgs
      let (i, domain) := if e.isAppOf `MeasureTheory.IntegrableOn then (5, args[6]!)
        else if e.isAppOf `MeasureTheory.integral then (6, f.appArg!.appArg!)
        else (5, x.appArg!)
      let fn ← onSet args[i]! domain
      for arg in args.set! i fn do
        if let some msg ← visit facts proofs certificates seen lemmas arg then return some msg
      return none
    -- Check the integral itself above before adding a bound for its integrand.
    if e.isAppOfArity `intervalIntegral 7 ||
        e.isAppOfArity `IntervalIntegrable 7 then
      let args := e.getAppArgs
      let k := args.size - 4
      let j := if e.isAppOf `intervalIntegral then k + 1 else k + 2
      let fn ← onInterval args[k]! args[j]! args[j+1]!
      for arg in args.set! k fn do
        if let some msg ← visit facts proofs certificates seen lemmas arg then return some msg
      return none
    if let some msg ← visit facts proofs certificates seen lemmas f then return some msg
    if let some msg ← visit facts proofs certificates seen lemmas x then
      if let some op := f.getAppFn.constName? then
        if msg.length < 450 then return some s!"{msg} via {op}"
      return some msg
    return none
  | _ => return none

private def missingBound (lemmas : Array Name) (e : Expr) (proofs : Array Expr := #[])
    (facts : DiscrTree Name := {}) (certificates : Name → Array Expr := fun _ => #[]) : MetaM (Option String) := do
  visit facts proofs certificates (← IO.mkRef ∅) lemmas e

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
private def guarded (a b : Nat) (_h : b ≤ a) := a - b
private def unrelated (a b c : Nat) (_h : c ≤ a) := a - b
private def mixed (a b c : Nat) (_h : b ≤ a) := (a - b, a - c)
private def exactQuotient (a b : Nat) (_h : b ≠ 0) (_hd : b ∣ a) := a / b
private def nestedScope (a b : Nat) := fun (_h : b < a) => a - b
private theorem doubleBound (a : Nat) : a ≤ a + a := Nat.le_add_right _ _
private def doubleDiff (a : Nat) := a + a - a
private def reversed (a b : Nat) (_h : a ≤ b) := a - b
private def fieldRatio {K : Type} [Field K] (a b : K) (_h : b ≠ 0) := a / b
private def wrongRatio {K : Type} [Field K] (a b : K) (_h : a ≠ 0) := a / b
private def sharedDenominator {K : Type} [Field K] (a b : K) (_h : b ≠ 0) := (a / b, 1 / b)
private def separateBranches {K : Type} [Field K] (a b : K) [Decidable (b ≠ 0)] :=
  if _h : b ≠ 0 then a / b else 1 / b
private def uncheckedRatio {K : Type} [Field K] (a b : K) := a / b
private noncomputable def positiveScale (x : ℝ) (_hx : 0 < x) : ℂ := 1 / (x : ℂ)
private def branch (a b : ℕ) := if b ≤ a then a - b else b - a
private def wrongBranch (a b : ℕ) := if b ≤ a then b - a else a - b
private def wrongElse (a b : ℕ) := if b ≤ a then 0 else a - b
private noncomputable def emptyGrid (n : ℕ) := if n = 0 then 0 else (1 : ℝ) / n
private noncomputable def singularGrid (n : ℕ) := if n = 0 then (1 : ℝ) / n else 0
private def sumBound (n : ℕ) := ∑ i ∈ Finset.range (n + 1), (n - i)
private def sumTooFar (n : ℕ) := ∑ i ∈ Finset.range (n + 2), (n - i)
private def sumUnrelated (n m : ℕ) := ∑ i ∈ Finset.range n, (m - i)
private noncomputable def sumZero (n : ℕ) := ∑ i ∈ Finset.range n, ((1 : ℝ) / i)
private def half {K : Type} [Field K] [NeZero (2 : K)] (x : K) := x / 2
private def quarter {K : Type} [Field K] [NeZero (2 : K)] (x : K) := x / 4
private def uncheckedHalf {K : Type} [Field K] (x : K) := x / 2
private def familyHalf (size : ℕ → ℕ) (_h : ∀ i, Even (size i)) (j : ℕ) := size j / 2
private def wrongHalf (size : ℕ → ℕ) (_h : Even (size 0)) (j : ℕ) := size j / 2
private def exactHalf (a : ℕ) (_ha : Even a) := a / 2
private noncomputable def puncturedPoint (x : ℝ) (_hx : x ∈ ({0} : Set ℝ)ᶜ) := 1 / x ^ 2
private noncomputable def wrongPuncture (x : ℝ) (_hx : x ∈ ({1} : Set ℝ)ᶜ) := 1 / x ^ 2
private def puncturedTail : Prop :=
  Filter.Tendsto (fun x : ℝ => 1 / x ^ 2) (nhdsWithin 0 {(0 : ℝ)}ᶜ) (nhds 0)
open MeasureTheory in
private def growingWindow (a : ℝ) (f : ℝ → ℝ)
    (_h : ∀ b, a ≤ b → IntervalIntegrable f volume a b) : Prop :=
  Filter.Tendsto (fun b => ∫ x in a..b, f x) Filter.atTop (nhds 0)
open MeasureTheory in
private def wrongEnd (a : ℝ) (f : ℝ → ℝ)
    (_h : ∀ b, a ≤ b → IntervalIntegrable f volume a b) : Prop :=
  Filter.Tendsto (fun b => ∫ x in a..b, f x) Filter.atBot (nhds 0)
private def onTail : Prop :=
  Filter.Tendsto (fun n : ℕ => (1 : ℂ) / n) Filter.atTop (nhds 0)
private def atZero : Prop :=
  Filter.Tendsto (fun n : ℕ => (1 : ℂ) / n) (pure 0) (nhds 0)
private def otherDenom (k : ℕ) : Prop :=
  Filter.Tendsto (fun _ : ℕ => (1 : ℂ) / k) Filter.atTop (nhds 0)
private def onRight : Prop :=
  Filter.Tendsto (fun x : ℝ => (1 : ℂ) / x) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0)
private noncomputable def positiveCoordinate (q : {p : ℝ × ℝ // 0 < p.1}) := 1 / q.val.1 ^ 2
private noncomputable def wrongCoordinate (q : {p : ℝ × ℝ // 0 < p.1}) := 1 / q.val.2 ^ 2
private def mappedLimit : Prop :=
  (Filter.map (fun x : ℝ => 1 / x) (nhdsWithin 0 (Set.Ioi 0))).NeBot
private def mappedZero : Prop :=
  (Filter.map (fun x : ℝ => 1 / x) (pure 0)).NeBot
private noncomputable def instRatio (x : ℝ) [_h : NeZero x] := 1 / (x : ℂ)
private noncomputable def cauchyDiv (x : ℝ) (_h : x ≠ 0) := x.cauchy⁻¹
private noncomputable def otherCauchy (x y : ℝ) (_h : y ≠ 0) := x.cauchy⁻¹
private noncomputable def nestedSubtype (p : ℕ × {x : ℝ // x ≠ 0}) := p.2.val⁻¹
private noncomputable def otherSubtype (p : ℕ × {x : ℝ // x ≠ 1}) := p.2.val⁻¹
private noncomputable def invInv (x : ℝ) (_hx : x ≠ 0) := (x⁻¹)⁻¹
private noncomputable def invInvBad (x y : ℝ) (_hy : y ≠ 0) := (x⁻¹)⁻¹
private def castTwo {K : Type*} [Field K] [NeZero (2 : K)] := (Nat.rawCast 2 : K)⁻¹
private def badCastTwo {K : Type*} [Field K] := (Nat.rawCast 2 : K)⁻¹
private noncomputable def gapComplex (x y : ℝ) (_h : |y| < x) :=
  1 / ((x : ℂ) ^ 2 + 3 * (y : ℂ) ^ 2)
private noncomputable def gapComplexBad (x y : ℂ) (_h : x ≠ 0) := 1 / (x ^ 2 + 3 * y ^ 2)
private noncomputable def aboveThreshold (x y : ℝ) :=
  let t := |y|
  if x ≤ t then 0 else 1 / (2 * x)
private noncomputable def arbitraryThreshold (x y : ℝ) :=
  if x ≤ y then 0 else 1 / (2 * x)
private noncomputable def broadened (d a b : ℝ) (_ha : a ≠ 0) (_hb : 0 < b) :=
  1 / ((d : ℂ) ^ 2 + ((a : ℂ) * (b : ℂ)) ^ 2) +
  1 / ((d : ℂ) + Complex.I * ((a : ℂ) * (b : ℂ))) +
  1 / (-(d : ℂ) + Complex.I * ((a : ℂ) * (b : ℂ))) +
  1 / ((d : ℂ) + ((a : ℂ) * (d : ℂ) + Complex.I * ((a : ℂ) * (b : ℂ))))
private noncomputable def missingWidth (d a b : ℝ) (_ha : a ≠ 0) :=
  1 / ((d : ℂ) + Complex.I * ((a : ℂ) * (b : ℂ)))
private noncomputable def offRealAxis (d e : ℝ) (z : ℂ) (_hz : z.im ≠ 0) :=
  1 / Complex.normSq (z - (d : ℂ)) + 1 / Complex.normSq ((d : ℂ) - (e : ℂ) + z)
private noncomputable def possiblePole (d : ℝ) (z : ℂ) (_hz : z ≠ 0) :=
  1 / Complex.normSq (z - (d : ℂ))
private noncomputable def filtered (s : Finset ℝ) := ∑ x ∈ s with x ≠ 0, 1 / x
private noncomputable def filteredBad (s : Finset ℝ) := ∑ x ∈ s with x ≠ 1, 1 / x
private def atWidth (w : ℕ → ℝ)
    (_hw : Filter.Tendsto w Filter.atTop (nhdsWithin 0 (Set.Ioi 0))) : Prop :=
  Filter.Tendsto (fun n => 1 / w n) Filter.atTop (nhds 0)
private def wrongWidth (w : ℕ → ℝ)
    (_hw : Filter.Tendsto w Filter.atTop (nhdsWithin 0 (Set.Ioi 0))) : Prop :=
  Filter.Tendsto (fun n => 1 / w n) (pure 0) (nhds 0)
private def uniformWidths : Prop :=
  TendstoUniformly (fun q : ℝ × ℝ => fun x : ℝ => Real.sqrt q.1 * x) (fun _ => 0)
    ((nhdsWithin (0 : ℝ) (Set.Ioi 0)).curry (nhdsWithin 0 (Set.Ioi 0)))
private def acOnWindow (a b : ℝ) (f : ℝ → ℝ) (_hn : ∀ x ∈ Set.uIcc a b, f x ≠ 0) : Prop :=
  AbsolutelyContinuousOnInterval (fun x => (f x)⁻¹) a b
private def wrongAcWindow (a b c : ℝ) (f : ℝ → ℝ) (_hn : ∀ x ∈ Set.uIcc a c, f x ≠ 0) : Prop :=
  AbsolutelyContinuousOnInterval (fun x => (f x)⁻¹) a b
private def uniformOnPositive : Prop :=
  TendstoUniformlyOn (fun q : ℝ => fun x : ℝ => 1 / (q * x)) (fun x => 1 / x)
    (nhdsWithin 0 (Set.Ioi 0)) (Set.Ioi 0)
private def wrongUniformSet : Prop :=
  TendstoUniformlyOn (fun _ : ℝ => fun x : ℝ => 1 / x) (fun _ => 0)
    Filter.atTop (Set.Ici 0)
open Filter MeasureTheory in
private def orderedBounds (l : Filter ℝ) (D : ℝ → ℝ → ℝ)
    (_hn : ∀ᶠ q in l, ∀ p, D q p ≠ 0)
    (_hi : ∀ᶠ q in l, IntervalIntegrable (fun p => 1 / D q p) volume 0 1) : Prop :=
  ∀ᶠ q in l, (∫ p in (0 : ℝ)..1, 1 / D q p) = 0
open Filter MeasureTheory in
private def wrongBoundFilter (l k : Filter ℝ) (D : ℝ → ℝ → ℝ)
    (_hn : ∀ᶠ q in k, ∀ p, D q p ≠ 0)
    (_hi : ∀ᶠ q in l, IntervalIntegrable (fun p => 1 / D q p) volume 0 1) : Prop :=
  ∀ᶠ q in l, (∫ p in (0 : ℝ)..1, 1 / D q p) = 0
private def badUniformLimit : Prop :=
  TendstoUniformly (fun w : ℝ => fun x : ℝ => w * x) (fun x => Real.sqrt x)
    (nhdsWithin 0 (Set.Ioi 0))
private def onProduct : Prop :=
  Filter.Tendsto (fun q : ℝ × ℝ => 1 / (q.1 * q.2))
    ((nhdsWithin 0 (Set.Ioi 0)).curry (nhdsWithin 0 (Set.Ioi 0))) (nhds 0)
private def wrongProduct : Prop :=
  Filter.Tendsto (fun q : ℝ × ℝ => 1 / q.2)
    ((nhdsWithin 0 (Set.Ioi 0)).curry (pure 0)) (nhds 0)
private noncomputable def gapRatio (x y : ℝ) (_h : |y| < x) := 1 / (x ^ 2 + y ^ 2)
private noncomputable def weightedGapRatio (x y : ℝ) (_h : |y| < x) := 1 / (x ^ 2 + 3 * y ^ 2)
private noncomputable def unguardedGap (x y : ℝ) := 1 / (x ^ 2 + y ^ 2)
private noncomputable def awayFromPoles (d z : ℂ) (_h : d ^ 2 - z ^ 2 ≠ 0) :=
  1 / (z - d) - 1 / (z + d)
private noncomputable def wrongPoles (d z w : ℂ) (_h : d ^ 2 - w ^ 2 ≠ 0) :=
  1 / (z - d) - 1 / (z + d)
private noncomputable def familyNorm (f : ℕ → ℂ) (_h : ∀ n, f n ≠ 0) (i : ℕ) :=
  1 / Complex.normSq (f i)
private noncomputable def wrongFamily (f g : ℕ → ℂ) (_h : ∀ n, g n ≠ 0) (i : ℕ) :=
  1 / Complex.normSq (f i)
private theorem branchRewrite (x : ℝ) (h : x = 0) :
    (if x = 0 then 0 else 1 / x) = 0 := ite_eq_left h
private theorem wrongBranchRewrite (x y : ℝ) (h : x = 0) :
    (if x = 0 then 0 else 1 / y) = 0 := ite_eq_left h
private theorem primitiveCongr (a b : ℝ) (f g : ℝ → ℝ)
    (hf : AbsolutelyContinuousOnInterval f a b) (_h : ∀ x ∈ Set.uIcc a b, g x ≠ 0)
    (heq : Set.EqOn f (fun x => (g x)⁻¹) (Set.uIcc a b)) :
    AbsolutelyContinuousOnInterval (fun x => (g x)⁻¹) a b :=
  hf.congr heq
private theorem wrongPrimitiveCongr (a b c : ℝ) (f g : ℝ → ℝ)
    (hf : AbsolutelyContinuousOnInterval f a b) (_h : ∀ x ∈ Set.uIcc a c, g x ≠ 0)
    (heq : Set.EqOn f (fun x => (g x)⁻¹) (Set.uIcc a b)) :
    AbsolutelyContinuousOnInterval (fun x => (g x)⁻¹) a b :=
  hf.congr heq

private theorem rewriteSafe (a b : ℝ) (h : a = b) (_ha : a ≠ 0) (_hb : b ≠ 0) :
    1 / a = 1 / b := congrArg (fun x : ℝ => 1 / x) h
private theorem rewriteMissing (a b : ℝ) (h : a = b) :
    1 / a = 1 / b := congrArg (fun x : ℝ => 1 / x) h
private theorem normWindow (a b C : ℝ) (f : ℝ → ℝ)
    (_hd : ∀ x ∈ Set.uIcc a b, DifferentiableAt ℝ f x)
    (h : ∀ x ∈ Set.uIoc a b, ‖deriv f x‖ ≤ C) :
    ‖∫ x in a..b, deriv f x‖ ≤ C * |b - a| :=
  intervalIntegral.norm_integral_le_of_norm_le_const h
private theorem wrongNormWindow (a b c C : ℝ) (f : ℝ → ℝ)
    (_hd : ∀ x ∈ Set.uIcc a c, DifferentiableAt ℝ f x)
    (h : ∀ x ∈ Set.uIoc a b, ‖deriv f x‖ ≤ C) :
    ‖∫ x in a..b, deriv f x‖ ≤ C * |b - a| :=
  intervalIntegral.norm_integral_le_of_norm_le_const h
private theorem metricPuncturedLimit :
    Filter.Tendsto (fun x : ℝ => 1 / x) (nhdsWithin 0 {(0 : ℝ)}ᶜ) (nhds 0) ↔
      ∀ ε > 0, Filter.Eventually (fun x : ℝ => dist (1 / x) 0 < ε) (nhdsWithin 0 {0}ᶜ) :=
  Metric.tendsto_nhds
private theorem metricUnrestrictedLimit :
    Filter.Tendsto (fun x : ℝ => 1 / x) (nhds 0) (nhds 0) ↔
      ∀ ε > 0, Filter.Eventually (fun x : ℝ => dist (1 / x) 0 < ε) (nhds 0) :=
  Metric.tendsto_nhds
private theorem sumLimit (s : Finset ℕ) (a : ℕ → ℝ)
    (h : ∀ i ∈ s, Filter.Tendsto (fun x : ℝ => a i / x)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0)) :
    Filter.Tendsto (fun x : ℝ => ∑ i ∈ s, a i / x)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (∑ _i ∈ s, (0 : ℝ))) :=
  tendsto_finsetSum s h
private theorem wrongSumLimit (s : Finset ℕ) (a : ℕ → ℝ)
    (h : ∀ i ∈ s, Filter.Tendsto (fun x : ℝ => a i / x)
      (nhds 0) (nhds 0)) :
    Filter.Tendsto (fun x : ℝ => ∑ i ∈ s, a i / x)
      (nhds 0) (nhds (∑ _i ∈ s, (0 : ℝ))) :=
  tendsto_finsetSum s h
private theorem tailRewrite :
    Filter.Eventually (fun n : ℕ => (1 : ℝ) / n = 1 / n) Filter.atTop := by
  filter_upwards [Filter.eventually_gt_atTop (0 : ℕ)] with n _
  rfl
private theorem commuteBound (n : ℕ) :
    (∑ _i ∈ Finset.range n, ∑ j ∈ Finset.range n, (n - j) + _i) =
    ∑ j ∈ Finset.range n, ∑ _i ∈ Finset.range n, (n - j) + _i := by rw [Finset.sum_comm]
private theorem commuteTooFar (n : ℕ) :
    (∑ _i ∈ Finset.range n, ∑ j ∈ Finset.range (n+2), (n - j) + _i) =
    ∑ j ∈ Finset.range (n+2), ∑ _i ∈ Finset.range n, (n - j) + _i := by rw [Finset.sum_comm]
private theorem sumRewrite (n : ℕ) :
    (∑ i ∈ Finset.range (n + 1), (n - i)) = ∑ i ∈ Finset.range (n + 1), (n - i) :=
  Finset.sum_congr rfl fun _ _ => rfl
private theorem sumRewriteBad (n : ℕ) :
    (∑ i ∈ Finset.range (n + 2), (n - i)) = ∑ i ∈ Finset.range (n + 2), (n - i) :=
  Finset.sum_congr rfl fun _ _ => rfl
private def divergent {ι : Type} (l : Filter ι) (f : ι → ℝ)
    (_h : Filter.Tendsto f l Filter.atTop) : Prop :=
  Filter.Tendsto (fun i => 1 / f i) l (nhds 0)
private def wrongDivergent {ι : Type} (l k : Filter ι) (f : ι → ℝ)
    (_h : Filter.Tendsto f k Filter.atTop) : Prop :=
  Filter.Tendsto (fun i => 1 / f i) l (nhds 0)
private def eventualRatio {ι : Type} (l : Filter ι) (f : ι → ℝ)
    (_h : Filter.Eventually (fun i => f i ≠ 0) l) : Prop :=
  Filter.Tendsto (fun i => 1 / f i) l (nhds 0)
private def wrongEventual {ι : Type} (l : Filter ι) (f g : ι → ℝ)
    (_h : Filter.Eventually (fun i => f i ≠ 0) l) : Prop :=
  Filter.Tendsto (fun i => 1 / g i) l (nhds 0)
open MeasureTheory in
private def eventualIntegral (l : Filter ℕ) (f : ℕ → ℝ → ℝ) (a b : ℝ)
    (_h : Filter.Eventually (fun i => IntervalIntegrable (fun x => f i x / 2) volume a b) l) : Prop :=
  Filter.Tendsto (fun i => ∫ x in a..b, f i x / 2) l (nhds 0)
open MeasureTheory in
private def wrongIntegralFilter (l k : Filter ℕ) (f : ℕ → ℝ → ℝ) (a b : ℝ)
    (_h : Filter.Eventually (fun i => IntervalIntegrable (fun x => f i x / 2) volume a b) k) : Prop :=
  Filter.Tendsto (fun i => ∫ x in a..b, f i x / 2) l (nhds 0)
open MeasureTheory in
private def undefinedIntegrand (l : Filter ℕ) (f : ℕ → ℝ → ℝ) (a b y : ℝ)
    (_h : Filter.Eventually (fun i => IntervalIntegrable (fun x => f i x / y) volume a b) l) : Prop :=
  Filter.Tendsto (fun i => ∫ x in a..b, f i x / y) l (nhds 0)
private noncomputable def endpoints (f : ℝ → ℝ) (a b : ℝ)
    (_h : ∀ x ∈ Set.uIcc a b, f x ≠ 0) := (f a)⁻¹ + (f b)⁻¹
private noncomputable def outsideInterval (f : ℝ → ℝ) (a b c : ℝ)
    (_h : ∀ x ∈ Set.uIcc a b, f x ≠ 0) := (f c)⁻¹
private def openRay (f : ℝ → ℝ) (a : ℝ) (_h : ∀ x ∈ Set.Ici a, f x ≠ 0) : Prop :=
  Set.EqOn (fun x => (f x)⁻¹) f (Set.Ioi a)
private def otherRayStart (f : ℝ → ℝ) (a b : ℝ) (_h : ∀ x ∈ Set.Ici a, f x ≠ 0) : Prop :=
  Set.EqOn (fun x => (f x)⁻¹) f (Set.Ioi b)
open MeasureTheory in
private def restrictedRay (a : ℝ) (f : ℝ → ℝ) (_h : ∀ x ∈ Set.Ici a, f x ≠ 0) : Prop :=
  ∀ᵐ x ∂volume.restrict (Set.Ioi a), (f x)⁻¹ ≠ 0
open MeasureTheory in
private def otherRestrictedRay (a b : ℝ) (f : ℝ → ℝ) (_h : ∀ x ∈ Set.Ici a, f x ≠ 0) : Prop :=
  ∀ᵐ x ∂volume.restrict (Set.Ioi b), (f x)⁻¹ ≠ 0
private def closedRayTail (a : ℝ) (f : ℝ → ℝ) (_h : ∀ x ∈ Set.Ici a, f x ≠ 0) : Prop :=
  Filter.Tendsto (fun x => (f x)⁻¹) Filter.atTop (nhds 0)
private def wrongRayTail (a : ℝ) (f : ℝ → ℝ) (_h : ∀ x ∈ Set.Ici a, f x ≠ 0) : Prop :=
  Filter.Tendsto (fun x => (f x)⁻¹) Filter.atBot (nhds 0)
private def continuousWithinPositive (x : ℝ) (_hx : 0 < x) : Prop :=
  ContinuousWithinAt (fun t : ℝ => t⁻¹) (Set.Ioi 0) x
private def continuousOutsidePoint (x : ℝ) : Prop :=
  ContinuousWithinAt (fun t : ℝ => t⁻¹) (Set.Ioi 0) x
private def withinPositive (x : ℝ) (_hx : 0 < x) : Prop :=
  HasDerivWithinAt (fun t : ℝ => t⁻¹) (0 : ℝ) (Set.Ioi 0) x
private def outsidePoint (x : ℝ) : Prop :=
  HasDerivWithinAt (fun t : ℝ => t⁻¹) (0 : ℝ) (Set.Ioi 0) x
private def eqOnPositive : Prop :=
  Set.EqOn (fun x : ℝ => Real.log x) (fun _ => 0) (Set.Ioi 0)
private def wrongEqOn : Prop :=
  Set.EqOn (fun _ : ℝ => 0) (fun x => Real.log x) (Set.Ioi (-1))
private def halfOpenInterval (f : ℝ → ℝ) (a b : ℝ)
    (_h : ∀ x ∈ Set.Icc a b, f x ≠ 0) : Prop :=
  Set.EqOn (fun x => (f x)⁻¹) f (Set.Ioc a b)
private def otherInterval (f : ℝ → ℝ) (a b c : ℝ)
    (_h : ∀ x ∈ Set.Icc a b, f x ≠ 0) : Prop :=
  Set.EqOn (fun x => (f x)⁻¹) f (Set.Ico a c)
private def continuousOnPositive : Prop :=
  ContinuousOn (fun x : ℝ => x⁻¹) (Set.Ioi 0)
private def wrongContinuousOn : Prop :=
  ContinuousOn (fun x : ℝ => x⁻¹) (Set.Ioi (-1))
private def guardedTail {ι : Type*} (l : Filter ι) (f : ι → ℝ) : Prop :=
  Filter.Eventually (fun i => f i ≠ 0) l ∧ Filter.Tendsto (fun i => (f i)⁻¹) l (nhds 0)
private def wrongGuardedTail {ι : Type*} (l k : Filter ι) (f : ι → ℝ) : Prop :=
  Filter.Eventually (fun i => f i ≠ 0) l ∧ Filter.Tendsto (fun i => (f i)⁻¹) k (nhds 0)
private def pairedTail {ι : Type} (l : Filter ι) (f g : ι → ℝ)
    (_h : Filter.Eventually (fun i => 0 < f i ∧ g i ≠ 0) l) : Prop :=
  Filter.Tendsto (fun i => 1 / f i + 1 / g i) l (nhds 0)
private def swappedTail {ι : Type} (l k : Filter ι) (f g : ι → ℝ)
    (_h : Filter.Eventually (fun i => 0 < f i ∧ g i ≠ 0) k) : Prop :=
  Filter.Tendsto (fun i => 1 / f i + 1 / g i) l (nhds 0)
private def partialQuotient (a b : Nat) (_h : b ≠ 0) := a / b
private def guardedInv {K : Type} [Field K] (x : K) (_h : x ≠ 0) := x⁻¹
private def wrongInv {K : Type} [Field K] (x y : K) (_h : y ≠ 0) := x⁻¹
private noncomputable def invBranch (x : ℝ) := if x = 0 then 0 else x⁻¹
private noncomputable def realRoot (x : ℝ) (_h : 0 ≤ x) := Real.sqrt x
private noncomputable def negativeRoot (x : ℝ) (_h : x < 0) := Real.sqrt x
private noncomputable def positiveLog (x : ℝ) (_h : 0 < x) := Real.log x
private noncomputable def nonzeroLog (x : ℝ) (_h : x ≠ 0) := Real.log x
private noncomputable def goodSum (f : ℕ → ℝ) (_h : Summable f) := ∑' i, f i
private noncomputable def wrongSum (f g : ℕ → ℝ) (_h : Summable g) := ∑' i, f i
private noncomputable def goodProd (f : ℕ → ℝ) (_h : Multipliable f) := ∏' i, f i
private noncomputable def detProduct (f : ℕ → ℂ) (_h : Summable fun i => ‖f i‖) :=
  ∏' i, (1 + f i)
private noncomputable def wrongDetProduct (f g : ℕ → ℂ) (_h : Summable fun i => ‖g i‖) :=
  ∏' i, (1 + f i)
private noncomputable def invNorm := (Real.sqrt 3 : ℂ)⁻¹
private noncomputable def badProd (f : ℕ → ℝ) := ∏' i, f i
open MeasureTheory in
private noncomputable def goodIntegral (f : ℝ → ℝ) (_h : Integrable f) := ∫ x, f x
open MeasureTheory in
private noncomputable def wrongMeasure (μ ν : Measure ℝ) (f : ℝ → ℝ)
    (_h : Integrable f μ) := ∫ x, f x ∂ν
open MeasureTheory in
private noncomputable def goodInterval (a b : ℝ) (f : ℝ → ℝ)
    (_h : IntervalIntegrable f volume a b) := ∫ x in a..b, f x
open MeasureTheory in
private noncomputable def goodSubinterval (a b c d : ℝ) (f : ℝ → ℝ)
    (_h : IntervalIntegrable f volume a b) (_hc : c ∈ Set.uIcc a b) (_hd : d ∈ Set.uIcc a b) :=
  ∫ x in d..c, f x
open MeasureTheory in
private noncomputable def wrongSubinterval (a b c d e : ℝ) (f : ℝ → ℝ)
    (_h : IntervalIntegrable f volume a b) (_hc : c ∈ Set.uIcc a b) (_hd : d ∈ Set.uIcc a e) :=
  ∫ x in c..d, f x
open MeasureTheory in
private noncomputable def wrongSubintervalMeasure (μ ν : Measure ℝ) (a b c d : ℝ) (f : ℝ → ℝ)
    (_h : IntervalIntegrable f μ a b) (_hc : c ∈ Set.uIcc a b) (_hd : d ∈ Set.uIcc a b) :=
  ∫ x in c..d, f x ∂ν
private noncomputable def smoothInterval (a b : ℝ) :=
  ∫ x in a..b, Real.sin x ^ 2 * Real.cos x ^ 2
open MeasureTheory in
private noncomputable def arbitraryMeasure (μ : Measure ℝ) (a b : ℝ) :=
  ∫ x in a..b, Real.sin x ^ 2 ∂μ
open MeasureTheory in
private noncomputable def wrongInterval (a b c : ℝ) (f : ℝ → ℝ)
    (_h : IntervalIntegrable f volume a b) := ∫ x in a..c, f x
open MeasureTheory in
private noncomputable def incompleteCodomain {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (f : ℝ → E) (_h : Integrable f) := ∫ x, f x
open MeasureTheory in
private theorem guardedIdentity (f : ℝ → ℝ) (_h : Integrable f) : (∫ x, f x) = ∫ x, f x := rfl
open MeasureTheory in
private theorem unguardedIdentity (f : ℝ → ℝ) : (∫ x, f x) = ∫ x, f x := rfl

open MeasureTheory in
private theorem transportedIdentity (f g : ℝ → ℝ) (h : Integrable g) (he : g = f) :
    (∫ x, f x) = ∫ x, f x := by
  have _hi : Integrable f := he ▸ h
  rfl
open MeasureTheory in
private theorem unrelatedIdentity (f g : ℝ → ℝ) (h : Integrable g) :
    (∫ x, f x) = ∫ x, f x := by
  have _hi : Integrable g := h
  rfl
open MeasureTheory in
private noncomputable def guardedWindow (a b δ : ℝ) (f : ℝ → ℝ) (_hab : a ≤ b)
    (_hd : 0 < δ) (_hs : ∀ p ∈ Set.Icc a b, δ ≤ |f p|)
    (_hi : IntervalIntegrable (fun p => (f p)⁻¹) volume a b) := ∫ p in a..b, (f p)⁻¹
open MeasureTheory in
private noncomputable def wrongWindow (a b c δ : ℝ) (f : ℝ → ℝ) (_hab : a ≤ b)
    (_hd : 0 < δ) (_hs : ∀ p ∈ Set.Icc a c, δ ≤ |f p|)
    (_hi : IntervalIntegrable (fun p => (f p)⁻¹) volume a b) := ∫ p in a..b, (f p)⁻¹
private def positiveRay : Prop :=
  MeasureTheory.IntegrableOn (fun x : ℝ => (x ^ 2)⁻¹) (Set.Ioi 1)
private def translatedRay : Prop :=
  MeasureTheory.IntegrableOn (fun x : ℝ => ((x + 1) ^ 2)⁻¹) ((fun x => x + 1) ⁻¹' Set.Ioi 1)
private def wrongRay : Prop :=
  MeasureTheory.IntegrableOn (fun x : ℝ => ((x - 2) ^ 2)⁻¹) (Set.Ioi 1)
private def unsafeRay : Prop :=
  MeasureTheory.IntegrableOn (fun x : ℝ => (x ^ 2)⁻¹) (Set.Ioi (-1))
open MeasureTheory in
private def l2Guard (f : ℝ → ℝ) : Prop :=
  MemLp f 2 volume ∧ Real.sqrt (∫ x, ‖f x‖ ^ 2) ≤ 1
open MeasureTheory in
private def wrongL2Guard (f g : ℝ → ℝ) : Prop :=
  MemLp g 2 volume ∧ Real.sqrt (∫ x, ‖f x‖ ^ 2) ≤ 1
open MeasureTheory in
open scoped Matrix.Norms.Operator in
private def matrixL2Guard {ι : Type*} [Fintype ι] (f : ℝ → Matrix ι ι ℂ) (μ : Measure ℝ) : Prop :=
  MemLp f 2 μ ∧ Real.sqrt (∫ x, ‖f x‖ ^ 2 ∂μ) ≤ 1
open MeasureTheory in
open scoped Matrix.Norms.Operator in
private def wrongMatrixL2Guard {ι : Type*} [Fintype ι] (f : ℝ → Matrix ι ι ℂ) (μ ν : Measure ℝ) : Prop :=
  MemLp f 2 μ ∧ Real.sqrt (∫ x, ‖f x‖ ^ 2 ∂ν) ≤ 1
private noncomputable def remaining (m n : ℕ) (_h : n ≤ m) :=
  Real.sqrt ((m : ℝ) - n)
private noncomputable def beyond (m n : ℕ) (_h : m ≤ n) :=
  Real.sqrt ((m : ℝ) - n)
private noncomputable def gapRoot (u v x : ℝ) (_h : |v| < |u|) :=
  Real.sqrt (x ^ 2 + (u ^ 2 - v ^ 2))
private noncomputable def wrongGapRoot (u v x : ℝ) (_h : |u| < |v|) :=
  Real.sqrt (x ^ 2 + (u ^ 2 - v ^ 2))
open MeasureTheory in
private def scaledWindow (c a b : ℝ) (f : ℝ → ℝ → ℝ)
    (_hi : ∀ p ∈ Set.uIcc a b, IntervalIntegrable (f p) volume 0 1) : Prop :=
  IntervalIntegrable (c • fun p => ∫ θ in (0 : ℝ)..1, f p θ) volume a b
open MeasureTheory in
private def otherScaledWindow (c a b d : ℝ) (f : ℝ → ℝ → ℝ)
    (_hi : ∀ p ∈ Set.uIcc a b, IntervalIntegrable (f p) volume 0 1) : Prop :=
  IntervalIntegrable (c • fun p => ∫ θ in (0 : ℝ)..1, f p θ) volume a d
private noncomputable def offAxis (x y γ : ℝ) (_hγ : γ ≠ 0) :=
  ((x : ℂ) + (γ : ℂ) * Complex.I - (y : ℂ))⁻¹
private noncomputable def onAxis (x y γ : ℝ) (_hx : x ≠ 0) :=
  ((x : ℂ) + (γ : ℂ) * Complex.I - (y : ℂ))⁻¹
private noncomputable def conjugateGap (z : ℂ) (x : ℝ) (_h : z.im ≠ 0) :=
  (starRingEnd ℂ z - (x : ℂ))⁻¹
private noncomputable def realGap (z : ℂ) (x : ℝ) (_h : z.re ≠ 0) :=
  (starRingEnd ℂ z - (x : ℂ))⁻¹
private noncomputable def familyDeriv (f : ℕ → ℝ → ℝ) (x : ℝ)
    (_h : ∀ i, HasDerivAt (f i) 1 x) (i : ℕ) := deriv (f i) x
private noncomputable def otherDeriv (f : ℕ → ℝ → ℝ) (x y : ℝ)
    (_h : ∀ i, HasDerivAt (f i) 1 x) (i : ℕ) := deriv (f i) y
private noncomputable def familySeries (f : ℕ → ℕ → ℝ) (s : ℕ → ℝ)
    (_h : ∀ i, HasSum (f i) (s i)) (i : ℕ) := ∑' j, f i j
private noncomputable def otherSeries (f g : ℕ → ℕ → ℝ) (s : ℕ → ℝ)
    (_h : ∀ i, HasSum (f i) (s i)) (i : ℕ) := ∑' j, g i j
open MeasureTheory in
private noncomputable def sumIntegral (f : ℕ → ℝ → ℝ) (s : Finset ℕ) (a b : ℝ)
    (_h : ∀ i ∈ s, IntervalIntegrable (f i) volume a b) :=
  ∫ x in a..b, ∑ i ∈ s, f i x
open MeasureTheory in
private noncomputable def wrongSumIntegral (f : ℕ → ℝ → ℝ) (s t : Finset ℕ) (a b : ℝ)
    (_h : ∀ i ∈ s, IntervalIntegrable (f i) volume a b) :=
  ∫ x in a..b, ∑ i ∈ t, f i x
open MeasureTheory in
private noncomputable def restrictedFamily (f : ℕ → ℝ → ℝ) (s : Set ℝ) (i : ℕ)
    (_h : ∀ j, IntegrableOn (f j) s) := ∫ x in s, f i x
open MeasureTheory in
private noncomputable def otherRestriction (f : ℕ → ℝ → ℝ) (s t : Set ℝ) (i : ℕ)
    (_h : ∀ j, IntegrableOn (f j) s) := ∫ x in t, f i x
open MeasureTheory in
private theorem onUnit (f : ℝ → ℝ) (h : Continuous f) :
    IntegrableOn f (Set.Icc 0 1) volume := h.integrableOn_Icc
open MeasureTheory in
private noncomputable def unitIntegral (f : ℝ → ℝ) (_h : Continuous f) :=
  ∫ x in Set.Icc (0 : ℝ) 1, f x
open MeasureTheory in
private noncomputable def otherSetIntegral (f : ℝ → ℝ) (_h : Continuous f) :=
  ∫ x in Set.Icc (0 : ℝ) 2, f x
open MeasureTheory in
private noncomputable def otherMeasureIntegral (f : ℝ → ℝ) (_h : Continuous f) (μ : Measure ℝ) :=
  ∫ x in Set.Icc (0 : ℝ) 1, f x ∂μ
private noncomputable def goodDeriv (f : ℝ → ℝ) (x : ℝ) (_h : DifferentiableAt ℝ f x) := deriv f x
private noncomputable def wrongPoint (f : ℝ → ℝ) (x y : ℝ) (_h : DifferentiableAt ℝ f x) := deriv f y
private noncomputable def goodFDeriv (f : ℝ → ℝ) (x : ℝ) (_h : DifferentiableAt ℝ f x) := fderiv ℝ f x
private noncomputable def badFDeriv (f : ℝ → ℝ) (x : ℝ) := fderiv ℝ f x
open MeasureTheory in
private theorem projectIntegral (f : ℝ → ℝ) (μ : Measure ℝ)
    (h : Integrable f μ ∧ (∫ x, f x ∂μ) = 0) : Integrable f μ := h.1
open MeasureTheory in
private theorem projectWrongMeasure (f : ℝ → ℝ) (μ ν : Measure ℝ)
    (h : Integrable f μ ∧ (∫ x, f x ∂ν) = 0) : Integrable f μ := h.1
open MeasureTheory in
private theorem wrongRestrictedIntegral (f g : ℝ → ℝ) (a b : ℝ)
    (_h : ∀ x ∈ Set.Ioi b, g x ≠ 0) (hf : IntegrableOn f (Set.Ioi a))
    (he : Set.EqOn f (fun x => (g x)⁻¹) (Set.Ioi a)) :
    IntegrableOn (fun x => (g x)⁻¹) (Set.Ioi a) ∧
      (∫ x in Set.Ioi a, f x) = ∫ x in Set.Ioi a, (g x)⁻¹ := by
  have hi := hf.congr_fun he measurableSet_Ioi
  exact ⟨hi, setIntegral_congr_fun measurableSet_Ioi he⟩
open MeasureTheory in
private theorem restrictedIntegral (f g : ℝ → ℝ) (a : ℝ)
    (_h : ∀ x ∈ Set.Ioi a, g x ≠ 0) (hf : IntegrableOn f (Set.Ioi a))
    (he : Set.EqOn f (fun x => (g x)⁻¹) (Set.Ioi a)) :
    IntegrableOn (fun x => (g x)⁻¹) (Set.Ioi a) ∧
      (∫ x in Set.Ioi a, f x) = ∫ x in Set.Ioi a, (g x)⁻¹ := by
  have hi := hf.congr_fun he measurableSet_Ioi
  exact ⟨hi, setIntegral_congr_fun measurableSet_Ioi he⟩
private theorem orderedWindow (a b : ℝ) (hab : a ≤ b) (f : ℝ → ℝ)
    (_h : ∀ x ∈ Set.Icc a b, f x ≠ 0) :
    (∫ x in a..b, (f x)⁻¹) = ∫ x in Set.Ioc a b, (f x)⁻¹ :=
  intervalIntegral.integral_of_le hab
private theorem wrongOrderedWindow (a b c : ℝ) (hab : a ≤ b) (f : ℝ → ℝ)
    (_h : ∀ x ∈ Set.Icc a c, f x ≠ 0) :
    (∫ x in a..b, (f x)⁻¹) = ∫ x in Set.Ioc a b, (f x)⁻¹ :=
  intervalIntegral.integral_of_le hab
open MeasureTheory in
private theorem singletonWindow (a : ℝ) (f : ℝ → ℝ)
    (_h : ∀ x ∈ Set.uIcc a a, f x ≠ 0) :
    (∫ x in a..a, (f x)⁻¹) = 0 :=
  intervalIntegral.integral_same
private theorem otherSingleton (a b : ℝ) (f : ℝ → ℝ)
    (_h : ∀ x ∈ Set.uIcc b b, f x ≠ 0) :
    (∫ x in a..a, (f x)⁻¹) = 0 :=
  intervalIntegral.integral_same
open MeasureTheory in
private theorem productOnWindow (f g : ℝ → ℝ) (a b : ℝ)
    (hf : IntervalIntegrable f volume a b) (hg : Continuous g)
    (hne : ∀ x ∈ Set.uIcc a b, g x ≠ 0) :
    IntervalIntegrable (fun x => f x * (g x)⁻¹) volume a b :=
  hf.mul_continuousOn (hg.continuousOn.inv₀ hne)
open MeasureTheory in
private theorem productWithoutBound (f g : ℝ → ℝ) (a b c : ℝ)
    (hf : IntervalIntegrable f volume a b) (_hne : ∀ x ∈ Set.uIcc a c, g x ≠ 0)
    (hg : ContinuousOn (fun x => (g x)⁻¹) (Set.uIcc a b)) :
    IntervalIntegrable (fun x => f x * (g x)⁻¹) volume a b :=
  hf.mul_continuousOn hg
private theorem usedNonzero (x y : ℝ) (h : x = y) (hy : y ≠ 0) : x⁻¹ = x⁻¹ := by
  have _hn : x ≠ 0 := h.trans_ne hy
  rfl
private theorem unrelatedNonzero (x y : ℝ) (h : x ≠ y) (hy : y ≠ 0) : x⁻¹ = x⁻¹ := by
  have _hn : y ≠ 0 := hy
  have _hne := h.symm
  rfl
private theorem usedRadicand (x y : ℝ) (h : x = y) (hy : 0 ≤ y) : Real.sqrt x = Real.sqrt x := by
  have _hx : 0 ≤ x := h.symm ▸ hy
  rfl
private theorem wrongRadicand (x y : ℝ) (hy : 0 ≤ y) : Real.sqrt x = Real.sqrt x := by
  have _hy := hy
  rfl
private theorem proofZeroDiv (n : Nat) : ∃ _ : Nat, True := ⟨n / 0, True.intro⟩
private theorem proofUnderflow : ∃ _ : Nat, True := ⟨(0 : Nat) - 1, True.intro⟩
private theorem proofSigned : ∃ _ : Int, True := ⟨(0 : Int) - 1, True.intro⟩
private theorem boundary (n : Nat) : 0 - n = 0 := Nat.zero_sub n

run_cmd do
  unless (← edited "@@ -1 +5 @@\n@@ -7,2 +9,0 @@" 5 6) &&
      (← edited "@@ -7,2 +9,0 @@" 8 10) &&
      !(← edited "@@ -7,2 +9,0 @@" 8 9) &&
      !(← edited "@@ -4 +1,4 @@" 5 8) do
    throwError "domain review scope regression"
  for (name, expected) in #[
      (``underflow, true), (``signed, false), (``ordinary, false),
      (``symbolic, false), (``zeroDiv, true), (``wrapped, true), (``inRange, false),
      (``clipped, true), (``nonnegative, false), (``zeroMod, true),
      (``quotient, false), (``zeroPower, false)] do
    let .defnInfo d ← getConstInfo name | throwError "missing fixture {name}"
    unless (d.value.find? literalViolation).isSome == expected do
      throwError "unexpected domain classification for {name}"
  for (name, expected) in #[
      (``restrictedRay, true), (``otherRestrictedRay, false),
      (``closedRayTail, true), (``wrongRayTail, false),
      (``continuousWithinPositive, true), (``continuousOutsidePoint, false),
      (``withinPositive, true), (``outsidePoint, false),
      (``eqOnPositive, true), (``wrongEqOn, false),
      (``growingWindow, true), (``wrongEnd, false),
      (``halfOpenInterval, true), (``otherInterval, false),
      (``continuousOnPositive, true), (``wrongContinuousOn, false),
      (``guardedTail, true), (``wrongGuardedTail, false),
      (``pairedTail, true), (``swappedTail, false),
      (``divergent, true), (``wrongDivergent, false), (``eventualRatio, true), (``wrongEventual, false),
      (``gapRatio, true), (``weightedGapRatio, true), (``unguardedGap, false), (``familyNorm, true), (``wrongFamily, false),
      (``sharedDenominator, true), (``separateBranches, false),
      (``puncturedPoint, true), (``wrongPuncture, false),
      (``aboveThreshold, true), (``arbitraryThreshold, false),
      (``broadened, true), (``missingWidth, false), (``offRealAxis, true), (``possiblePole, false),
      (``awayFromPoles, true), (``wrongPoles, false),
      (``branch, true), (``wrongBranch, false), (``wrongElse, false),
      (``emptyGrid, true), (``singularGrid, false),
      (``sumBound, true), (``sumTooFar, false), (``sumUnrelated, false), (``sumZero, false),
      (``half, true), (``quarter, true), (``uncheckedHalf, false),
      (``exactHalf, true), (``familyHalf, true), (``wrongHalf, false), (``positiveScale, true), (``onTail, true), (``puncturedTail, true), (``atZero, false), (``onRight, true), (``otherDenom, false),
      (``fieldRatio, true), (``wrongRatio, false), (``uncheckedRatio, false),
      (``reversed, false), (``partialQuotient, false), (``guarded, true), (``nestedScope, true), (``unrelated, false), (``mixed, false),
      (``symbolic, false), (``ordinary, true), (``underflow, false), (``quotient, false),
      (``exactQuotient, true), (``clipped, false), (``nonnegative, true)] do
    let .defnInfo d ← getConstInfo name | throwError "missing fixture {name}"
    let missing ← liftTermElabM <| missingBound #[] d.value
    unless missing.isNone == expected do
      throwError "domain proof regression for {name}: {missing}"
  for (name, expected) in #[
      (``scaledWindow, true), (``otherScaledWindow, false), (``offAxis, true), (``onAxis, false),
      (``conjugateGap, true), (``realGap, false),
      (``familyDeriv, true), (``otherDeriv, false), (``familySeries, true), (``otherSeries, false),
      (``sumIntegral, true), (``wrongSumIntegral, false),
      (``openRay, true), (``otherRayStart, false),
      (``endpoints, true), (``outsideInterval, false),
      (``eventualIntegral, true), (``wrongIntegralFilter, false), (``undefinedIntegrand, false),
      (``restrictedFamily, true), (``otherRestriction, false),
      (``remaining, true), (``beyond, false),
      (``matrixL2Guard, true), (``wrongMatrixL2Guard, false),
      (``l2Guard, true), (``wrongL2Guard, false), (``gapRoot, true), (``wrongGapRoot, false),
      (``positiveCoordinate, true), (``wrongCoordinate, false), (``mappedLimit, true), (``mappedZero, false),
      (``cauchyDiv, true), (``otherCauchy, false),
      (``nestedSubtype, true), (``otherSubtype, false),
      (``invInv, true), (``invInvBad, false), (``castTwo, true), (``badCastTwo, false),
      (``instRatio, true), (``gapComplex, true), (``gapComplexBad, false),
      (``filtered, true), (``filteredBad, false), (``atWidth, true), (``wrongWidth, false),
      (``uniformWidths, true), (``badUniformLimit, false),
      (``orderedBounds, true), (``wrongBoundFilter, false),
      (``acOnWindow, true), (``wrongAcWindow, false),
      (``uniformOnPositive, true), (``wrongUniformSet, false),
      (``onProduct, true), (``wrongProduct, false),
      (``guardedInv, true), (``wrongInv, false), (``invBranch, true),
      (``realRoot, true), (``negativeRoot, false), (``positiveLog, true), (``nonzeroLog, false),
      (``goodSum, true), (``wrongSum, false), (``goodProd, true), (``badProd, false),
      (``detProduct, true), (``wrongDetProduct, false), (``invNorm, true),
      (``goodIntegral, true), (``wrongMeasure, false), (``incompleteCodomain, false),
      (``goodSubinterval, true), (``wrongSubinterval, false), (``wrongSubintervalMeasure, false),
      (``smoothInterval, true), (``arbitraryMeasure, false), (``goodInterval, true), (``wrongInterval, false),
      (``guardedWindow, true), (``wrongWindow, false),
      (``positiveRay, true), (``translatedRay, true), (``wrongRay, false), (``unsafeRay, false),
      (``goodDeriv, true), (``wrongPoint, false), (``goodFDeriv, true), (``badFDeriv, false)] do
    let .defnInfo d ← getConstInfo name | throwError "missing fixture {name}"
    let missing ← liftTermElabM <| missingBound #[] d.value
    unless missing.isNone == expected do
      throwError "domain proof regression for {name}: {missing}"
  for (name, expected) in #[(``usedNonzero, true), (``unrelatedNonzero, false),
      (``usedRadicand, true), (``wrongRadicand, false)] do
    let .thmInfo t ← getConstInfo name | throwError "missing scalar fixture {name}"
    let env ← getEnv
    let missing ← liftTermElabM <| missingBound #[] t.type
      (certificates := fun kind => witnesses env t.value (·.isAppOf kind))
    unless missing.isNone == expected do
      throwError "scalar proof regression for {name}: {missing}"
  for (name, expected) in #[(``guardedIdentity, true), (``unguardedIdentity, false),
      (``transportedIdentity, true), (``unrelatedIdentity, false)] do
    let .thmInfo t ← getConstInfo name | throwError "missing identity fixture {name}"
    let proofs := witnesses (← getEnv) t.value
    for term in #[t.type, t.value] do
      let missing ← liftTermElabM <| missingBound #[] term proofs
      unless missing.isNone == expected do
        throwError "domain identity regression for {name}: {missing}"
  for (name, expected) in #[(``rewriteSafe, true), (``rewriteMissing, false),
      (``primitiveCongr, true), (``wrongPrimitiveCongr, false),
      (``branchRewrite, true), (``wrongBranchRewrite, false),
      (``normWindow, true), (``wrongNormWindow, false),
      (``projectIntegral, true), (``projectWrongMeasure, false),
      (``restrictedIntegral, true), (``wrongRestrictedIntegral, false),
      (``orderedWindow, true), (``wrongOrderedWindow, false),
      (``singletonWindow, true), (``otherSingleton, false),
      (``productOnWindow, true), (``productWithoutBound, false),
      (``metricPuncturedLimit, true), (``metricUnrestrictedLimit, false),
      (``sumLimit, true), (``wrongSumLimit, false),
      (``tailRewrite, true), (``commuteBound, true), (``commuteTooFar, false),
      (``sumRewrite, true), (``sumRewriteBad, false)] do
    let .thmInfo t ← getConstInfo name | throwError "missing fixture {name}"
    let missing ← liftTermElabM <| missingBound #[] t.value
    unless missing.isNone == expected do
      throwError "domain rewrite regression for {name}: {missing}"
  for (name, expected) in #[(``unitIntegral, true), (``otherSetIntegral, false),
      (``otherMeasureIntegral, false)] do
    let .defnInfo d ← getConstInfo name | throwError "missing fixture {name}"
    let missing ← liftTermElabM do
      let pf ← regularityLemma ``onUnit
      let (_, _, conclusion) ← forallMetaTelescope (← inferType pf)
      let facts ← DiscrTree.insert ({} : DiscrTree Name) conclusion ``onUnit
      missingBound #[] d.value #[] facts
    unless missing.isNone == expected do
      throwError "indexed restricted integral regression for {name}: {missing}"
  let .defnInfo diff ← getConstInfo ``doubleDiff | throwError "missing difference fixture"
  let lemmas := boundLemmas (← getEnv) (mkConst ``doubleBound)
  unless (← liftTermElabM <| missingBound lemmas diff.value).isNone do
    throwError "failed to specialize bound lemma"
  let .defnInfo power ← getConstInfo ``zeroPower | throwError "missing power fixture"
  unless (power.value.find? reviewOperation).isSome do throwError "missed zero power"
  for (name, expected) in #[ (``proofZeroDiv, true), (``proofUnderflow, true), (``proofSigned, false)] do
    let .thmInfo t ← getConstInfo name | throwError "missing proof fixture {name}"
    unless (t.type.find? literalViolation).isNone && (t.value.find? literalViolation).isSome == expected do
      throwError "unexpected proof-only domain classification for {name}"
  for n in #[``Nat.sub_eq_zero_of_le, ``Real.log_neg_eq_log, ``Real.log_abs,
      ``tsum_eq_zero_of_not_summable, ``Function.invFun, ``Filter.limUnder,
      ``div_zero, ``inv_zero, ``ENNReal.toReal_top, ``MeasureTheory.integral_undef,
      ``Matrix.nonsing_inv_apply_not_isUnit, ``intervalIntegral.integral_undef,
      ``MeasureTheory.integral_of_not_completeSpace, ``tprod_eq_one_of_not_multipliable,
      ``fderiv_zero_of_not_differentiableAt] do
    unless ((review (mkConst n)).any forbiddenDependency) do
      throwError "missed unconditional domain dependency {n}"
  let .thmInfo t ← getConstInfo ``boundary | throwError "missing theorem fixture"
  unless (review t.value).contains `Nat.zero_sub && (t.type.find? natSub).isSome do
    throwError "missed natural subtraction or its proof dependency"

end Tests

-- Show the full distribution in the Actions summary. The step log retains the
-- declaration names, source positions, and the individual failed goals.
private def reportDomains (count checked unresolved : Nat) (byModule : Std.HashMap String Nat) :
    IO Unit := do
  let some file ← IO.getEnv "GITHUB_STEP_SUMMARY" | return
  IO.FS.withFile file .append fun h => do
    h.putStrLn "### Mathematical domain obligations\n"
    h.putStrLn s!"{count} declarations scanned, {checked} candidates, **{unresolved} unresolved** in {byModule.size} modules."
    if byModule.isEmpty then return
    h.putStrLn "\n| Module | Unresolved declarations |\n|---|---:|"
    let rows := byModule.toList.mergeSort fun a b =>
      if a.2 == b.2 then a.1 < b.1 else a.2 > b.2
    for (mod, n) in rows do
      let label := ((mod.replace "`" "").replace "|" "&#124;").replace "\n" " "
      h.putStrLn s!"| `{label}` | {n} |"

-- The audit traverses every imported project proof, independently of the diff.
set_option maxHeartbeats 4000000 in
run_cmd do
  let env ← getEnv
  let names := env.header.moduleNames
  let modules := env.allImportedModuleNames.map fun n => n.getRoot == `LeanCondensedMatter
  -- An unimported source file would otherwise evade both the build and this scan.
  if (← IO.getEnv "CI").isSome then
    let sources ← IO.Process.run { cmd := "git", args := #["ls-files", "--",
      "LeanCondensedMatter.lean", "LeanCondensedMatter/*.lean"] }
    let imported := Std.HashSet.ofList names.toList
    for path in sources.splitOn "\n" do
      unless path.endsWith ".lean" do continue
      let mod := ((path.dropEnd 5).toString.replace "/" ".").toName
      unless imported.contains mod do logError m!"unscanned project module: {path}"
  let facts ← liftTermElabM <| withCurrHeartbeats <| analyticFacts env modules
  let base ← if (← IO.getEnv "CI").isSome then pure none else IO.getEnv "DOMAIN_BASE"
  let mut patches : Std.HashMap String String := {}
  let mut count : Nat := 0
  let mut pending := #[]
  let mut unresolved := 0
  let mut byModule : Std.HashMap String Nat := {}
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
    let site := s!"{names[idx.toNat]!}:{loc.range.pos.line} {name}"
    for (part, term) in terms do
      -- Literal violations are unconditional, even in proofs outside the diff.
      if let some bad := term.find? literalViolation then
        logError m!"{site} [{part}] literal outside domain: {bad}"
      else if part != "proof" then
        if let some op := term.find? reviewOperation then
          logError m!"{site} [{part}] forbidden operation: {op.getAppFn.constName?.getD .anonymous}"
      let deps := review term
      unless deps.isEmpty do
        logError m!"{site} [{part}] forbidden domain dependencies: {deps}"
    let checkBounds := terms.any fun (_, e) => (e.find? needsBound).isSome
    unless checkBounds do continue
    -- Share the library-wide index, but give each candidate its own elaborator
    -- state. Lean's worker pool (-j) bounds concurrent proof searches.
    let worker ← Command.wrapAsync (cancelTk? := (← read).cancelTk?) fun () => do
      modify fun s => { s with messages := {} }
      let mut findings : Array String := #[]
      let lemmas := (terms.foldl (fun acc (_, t) => acc ++ boundLemmas env t) #[]).toList.eraseDups.toArray
      let proofs := match info with
        | .thmInfo th => if terms.any (fun (_, t) => (t.find? analyticBound).isSome) then
            let ws := (witnesses env th.value).toList.eraseDups.toArray
            if th.type.getForallBody.isAppOf `And && witnessKind th.type.getForallBody then
              ws.push (mkConst name (th.levelParams.map Level.param))
            else ws
          else #[]
        | _ => #[]
      let collect (kind : Name) : Thunk (Array Expr) := Thunk.mk fun _ =>
        match info with
        | .thmInfo th => (witnesses env th.value (·.isAppOf kind)).toList.eraseDups.toArray
        | _ => #[]
      let ne := collect `Ne
      let le := collect `LE.le
      let lt := collect `LT.lt
      let certificates := fun kind => (if kind == `Ne then ne else if kind == `LE.le then le else lt).get
      for (part, term) in terms do
        -- Bound the whole traversal as well as each goal. A large generated proof
        -- must fail its own check without consuming the time for the entire library.
        let failure ← liftTermElabM <| tryCatchRuntimeEx
          (withCurrHeartbeats <| withTheReader Core.Context
            (fun ctx => { ctx with maxHeartbeats := 1000000000 }) <|
              missingBound lemmas term proofs facts certificates)
          (fun ex => do
            if ex.isMaxHeartbeat then return some "audit failed: traversal heartbeat limit exceeded"
            return some s!"audit failed: {← ex.toMessageData.toString}")
        if let some msg := failure then
          findings := findings.push s!"{part}: {msg}"
      return (findings, (← get).messages)
    pending := pending.push (names[idx.toNat]!.toString, loc, site, ← (worker ()).asTask)
  -- Join in declaration order, preserving diagnostics and propagating exceptions.
  let checked := pending.size
  for (mod, loc, site, task) in pending do
    let (findings, msgs) ← MonadExcept.ofExcept (← IO.wait task)
    modify fun s => { s with messages := s.messages ++ msgs }
    if findings.isEmpty then continue
    unresolved := unresolved + 1
    byModule := byModule.insert mod (byModule.getD mod 0 + 1)
    if let some base := base then
      let path := (mod.replace "." "/") ++ ".lean"
      unless patches.contains path do
        let patch ← IO.Process.run {cmd := "git", args := #["diff", "--no-color", "--no-renames",
          "--no-ext-diff", "--no-textconv", "-U0", base, "--", path]}
        patches := patches.insert path patch
      unless ← edited patches[path]! loc.range.pos.line loc.range.endPos.line do
        logInfo m!"Unresolved domain obligation: {site} {findings}"
        continue
    logError m!"{site}: {String.intercalate "; " findings.toList}"
  if count == 0 then throwError "no project declarations scanned"
  reportDomains count checked unresolved byModule
  logInfo m!"Mathematical domains: scanned {count} declarations. Checked {checked} candidates, {unresolved} unresolved."

end LeanCondensedMatter.DomainAudit
