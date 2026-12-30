import LeanCondensedMatter.Math.Analysis.Dyson.Series
import Mathlib.Analysis.Calculus.Deriv.Basic
set_option linter.style.header false

/-!
## First-variation bounds for generic Dyson evolution

This module isolates the quantitative estimate needed to differentiate the bounded Dyson evolution
with respect to its scalar coupling. After removing the zeroth and first weighted coefficients, the
remaining series starts at order two and is controlled termwise by the shifted factorial majorant.

The theorem remains in the state-independent `Analysis.Dyson` layer. Physical coupling conventions,
Planck's constant, and interaction-picture observables belong to downstream `QuantumTheory`
specializations.
-/

/-- Scaling by a number in [0,1] gains at least its p-th power from degree p onward. -/
theorem Real.mul_pow_div_factorial_le_pow_mul {r x : ℝ} (hr : 0 ≤ r) (hr1 : r ≤ 1)
    (hx : 0 ≤ x) (n p : ℕ) :
    (r * x) ^ (n + p) / (n + p).factorial ≤
      r ^ p * (x ^ (n + p) / (n + p).factorial) := by
  rw [mul_pow, pow_add r, mul_assoc, mul_div_assoc, mul_div_assoc]
  exact mul_le_of_le_one_left (by positivity) (pow_le_one₀ hr hr1)

namespace Dyson

open Filter Set
open scoped Topology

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
  rw [hasDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro ε hε
  have htail := (summable_nat_add_iff 2).2 (Real.summable_pow_div_factorial (M * τ))
  let C : ℝ := ∑' n : ℕ, (M * τ) ^ (n + 2) / (n + 2).factorial
  have habs : Tendsto (fun lam : ℝ => |lam|) (𝓝 0) (𝓝 0) := by
    simpa [Real.norm_eq_abs] using (continuous_norm.tendsto (0 : ℝ))
  have hscaled : Tendsto (fun lam : ℝ => |lam| * ‖κ‖) (𝓝 0) (𝓝 0) := by
    simpa using habs.mul_const ‖κ‖
  have hsmall : ∀ᶠ lam : ℝ in 𝓝 0, |lam| * ‖κ‖ ≤ 1 :=
    hscaled (Iic_mem_nhds zero_lt_one)
  have hlimit : Tendsto (fun lam : ℝ => |lam| * (‖κ‖ ^ 2 * C)) (𝓝 0) (𝓝 0) := by
    simpa using habs.mul_const (‖κ‖ ^ 2 * C)
  filter_upwards [hsmall, hlimit (Iic_mem_nhds hε)] with lam hlam hbound
  have hlam' : ‖((lam : ℂ) * κ)‖ ≤ 1 := by
    simpa using hlam
  have hrem := norm_evolution_sub_partialSum_le_pow_mul_of_bound
    hOne h ((lam : ℂ) * κ) hlam' hτ 2 hi
  have hscalar : lam • (-κ) = -((lam : ℂ) * κ) := by
    simpa [Algebra.smul_def] using (mul_neg (lam : ℂ) κ)
  have hlin :
      lam • ((-κ) • ∫ σ in (0 : ℝ)..τ, V σ) =
        ((lam : ℂ) * κ) • coeff V 1 τ := by
    rw [← IsScalarTower.smul_assoc, hscalar, coeff_one V τ (Admissible.of_bound h hτ hi), smul_neg, neg_smul]
  have hrem' :
      ‖evolution V ((lam : ℂ) * κ) τ -
          evolution V (((0 : ℝ) : ℂ) * κ) τ -
          lam • ((-κ) • ∫ σ in (0 : ℝ)..τ, V σ)‖ ≤
        (|lam| * ‖κ‖) ^ 2 * C := by
    rw [hlin]
    simpa [C, Finset.sum_range_succ, sub_eq_add_neg, add_comm, add_left_comm, add_assoc]
      using hrem
  simp only [sub_zero, Real.norm_eq_abs]
  refine hrem'.trans ?_
  calc
    (|lam| * ‖κ‖) ^ 2 * C = |lam| * (‖κ‖ ^ 2 * C) * |lam| := by ring
    _ ≤ ε * |lam| := mul_le_mul_of_nonneg_right hbound (abs_nonneg lam)

end
end Dyson
