import LeanCondensedMatter.Math.Analysis.Dyson.Series
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic

set_option linter.style.header false

/-!
## Dyson remainders and coupling derivatives

The factorial bound controls truncation errors and gives an infinite radius of convergence
in the real coupling parameter. The ordered coefficients determine all derivatives at zero.
-/

/-- Scaling by a number in [0,1] gains at least its p-th power from degree p onward. -/
theorem Real.mul_pow_div_factorial_le_pow_mul {r x : ℝ} (hr : 0 ≤ r) (hr1 : r ≤ 1)
    (hx : 0 ≤ x) (n p : ℕ) :
    (r * x) ^ (n + p) / (n + p).factorial ≤
      r ^ p * (x ^ (n + p) / (n + p).factorial) := by
  rw [mul_pow, pow_add r, mul_assoc, mul_div_assoc, mul_div_assoc]
  exact mul_le_of_le_one_left (by positivity) (pow_le_one₀ hr hr1)

namespace Dyson

open Set

noncomputable section

variable {A : Type*} [NormedRing A] [NormedAlgebra ℂ A] [CompleteSpace A]

/-- The remainder after retaining all Dyson terms of degree less than `p` is bounded by the
corresponding tail of the factorial majorant. -/
theorem norm_evolution_sub_partialSum_le_of_bound
    {V : ℝ → A} {β M : ℝ} (hOne : ‖(1 : A)‖ ≤ 1)
    (h : ∀ s ∈ Icc (0 : ℝ) β, ‖V s‖ ≤ M)
    (lam : ℂ) {τ : ℝ} (hτ : τ ∈ Icc (0 : ℝ) β) (p : ℕ)
    (hi : IntervalIntegrable V MeasureTheory.volume 0 τ) :
    ‖evolution V lam τ - ∑ n ∈ Finset.range p, lam ^ n • coeff V n τ‖ ≤
      ∑' n : ℕ, (‖lam‖ * M * τ) ^ (n + p) / (n + p).factorial := by
  have htail := (hasSum_nat_add_iff' p).2 (hasSum_evolution_of_bound hOne h lam hτ hi)
  have hmajorant := (summable_nat_add_iff p).2 (Real.summable_pow_div_factorial (‖lam‖ * M * τ))
  exact htail.norm_le_of_bounded hmajorant.hasSum fun n =>
    norm_term_le_of_bound hOne h lam (n + p) hτ hi

/-- On the unit coupling ball, the remainder after degrees less than `p` is bounded
by the coupling norm to power `p` times a coupling-independent factorial tail. -/
theorem norm_evolution_sub_partialSum_le_pow_mul_of_bound
    {V : ℝ → A} {β M : ℝ} (hOne : ‖(1 : A)‖ ≤ 1)
    (h : ∀ s ∈ Icc (0 : ℝ) β, ‖V s‖ ≤ M)
    (lam : ℂ) (hlam : ‖lam‖ ≤ 1) {τ : ℝ} (hτ : τ ∈ Icc (0 : ℝ) β) (p : ℕ)
    (hi : IntervalIntegrable V MeasureTheory.volume 0 τ) :
    ‖evolution V lam τ - ∑ n ∈ Finset.range p, lam ^ n • coeff V n τ‖ ≤
      ‖lam‖ ^ p * ∑' n : ℕ, (M * τ) ^ (n + p) / (n + p).factorial := by
  refine (norm_evolution_sub_partialSum_le_of_bound hOne h lam hτ p hi).trans ?_
  have hleft := (summable_nat_add_iff p).2 (Real.summable_pow_div_factorial (‖lam‖ * M * τ))
  have hbase := (summable_nat_add_iff p).2 (Real.summable_pow_div_factorial (M * τ))
  rw [← tsum_mul_left]
  exact hleft.tsum_le_tsum
    (fun n => by
      rw [mul_assoc ‖lam‖ M τ]
      exact Real.mul_pow_div_factorial_le_pow_mul (norm_nonneg lam) hlam
        (mul_nonneg ((norm_nonneg _).trans (h τ hτ)) hτ.1) n p)
    (hbase.mul_left _)

/-- The Dyson expansion in a real parameter along any complex direction has infinite radius. -/
theorem hasFPowerSeriesOnBall_evolution_of_bound
    {V : ℝ → A} {β M τ : ℝ} (hOne : ‖(1 : A)‖ ≤ 1)
    (h : ∀ s ∈ Icc (0 : ℝ) β, ‖V s‖ ≤ M)
    (hτ : τ ∈ Icc (0 : ℝ) β) (κ : ℂ)
    (hi : IntervalIntegrable V MeasureTheory.volume 0 τ) :
    HasFPowerSeriesOnBall (fun x : ℝ => evolution V ((x : ℂ) * κ) τ)
      (fun n => ContinuousMultilinearMap.mkPiRing ℝ (Fin n) (κ ^ n • coeff V n τ)) 0 ⊤ := by
  refine ⟨?_, by simp, ?_⟩
  · apply ge_of_eq
    apply FormalMultilinearSeries.radius_eq_top_of_summable_norm
    intro r
    refine Summable.of_nonneg_of_le (fun n => mul_nonneg (norm_nonneg _) (by positivity))
      (fun n => ?_) (Real.summable_pow_div_factorial (‖((r : ℝ) : ℂ) * κ‖ * M * τ))
    rw [ContinuousMultilinearMap.norm_mkPiRing, mul_comm]
    simpa only [norm_smul, norm_pow, norm_mul, mul_pow, Complex.norm_real,
      Real.norm_eq_abs, abs_of_nonneg r.coe_nonneg, mul_assoc] using
      norm_term_le_of_bound hOne h (((r : ℝ) : ℂ) * κ) n hτ hi
  · intro x _
    rw [zero_add]
    refine (hasSum_evolution_of_bound hOne h ((x : ℂ) * κ) hτ hi).congr_fun fun n => ?_
    change (∏ _ : Fin n, x) • (κ ^ n • coeff V n τ) = ((x : ℂ) * κ) ^ n • coeff V n τ
    simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [← IsScalarTower.smul_assoc, Complex.real_smul, Complex.ofReal_pow, mul_pow]

/-- All derivatives at zero are the factorial-scaled ordered coefficients. -/
theorem iteratedDeriv_evolution_linear_coupling_zero_of_bound
    {V : ℝ → A} {β M τ : ℝ} (hOne : ‖(1 : A)‖ ≤ 1)
    (h : ∀ s ∈ Icc (0 : ℝ) β, ‖V s‖ ≤ M)
    (hτ : τ ∈ Icc (0 : ℝ) β) (κ : ℂ) (n : ℕ)
    (hi : IntervalIntegrable V MeasureTheory.volume 0 τ) :
    iteratedDeriv n (fun x : ℝ => evolution V ((x : ℂ) * κ) τ) 0 =
      n.factorial • (κ ^ n • coeff V n τ) := by
  rw [iteratedDeriv_eq_iteratedFDeriv,
    ← (hasFPowerSeriesOnBall_evolution_of_bound hOne h hτ κ hi).factorial_smul (1 : ℝ) n]
  change n.factorial • ((∏ _ : Fin n, (1 : ℝ)) • (κ ^ n • coeff V n τ)) = _
  simp

/-- A Dyson evolution whose complex scalar coupling depends linearly on a real parameter is
differentiable at zero. The derivative is the exact first Dyson coefficient multiplied by the
linear coupling constant. -/
theorem hasDerivAt_evolution_linear_coupling_zero_of_bound
    {V : ℝ → A} {β M τ : ℝ} (hOne : ‖(1 : A)‖ ≤ 1)
    (h : ∀ s ∈ Icc (0 : ℝ) β, ‖V s‖ ≤ M)
    (hτ : τ ∈ Icc (0 : ℝ) β) (κ : ℂ)
    (hi : IntervalIntegrable V MeasureTheory.volume 0 τ) :
    HasDerivAt
      (fun lam : ℝ => evolution V ((lam : ℂ) * κ) τ)
      ((-κ) • ∫ σ in (0 : ℝ)..τ, V σ)
      0 := by
  have hd := (hasFPowerSeriesOnBall_evolution_of_bound hOne h hτ κ hi).hasFPowerSeriesAt.analyticAt
  have h1 := iteratedDeriv_evolution_linear_coupling_zero_of_bound hOne h hτ κ 1 hi
  rw [iteratedDeriv_one, Nat.factorial_one, one_smul, pow_one,
    coeff_one V τ (Admissible.of_bound h hτ hi), smul_neg, ← neg_smul] at h1
  exact hd.differentiableAt.hasDerivAt.congr_deriv h1


end
end Dyson
