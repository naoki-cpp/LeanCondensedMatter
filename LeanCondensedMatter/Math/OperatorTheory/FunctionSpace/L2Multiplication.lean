import Mathlib.MeasureTheory.Function.Holder
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Tactic.Ring
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

set_option linter.style.header false

/-!
# Bounded multiplication operators on complex `L²`

This module owns the measure-space-independent multiplication-operator infrastructure used by the
continuum quantum-mechanics and second-quantization layers. For any measure `μ`, an essentially
bounded complex function acts on `L²(μ, ℂ)` by pointwise multiplication, and Hölder's inequality
makes this action a bounded operator.

Real-valued essentially bounded functions give symmetric multiplication operators. Only bounded
multipliers are treated here; genuinely unbounded multiplication operators require explicit domains
and belong to the unbounded-operator layer.
-/

namespace L2Multiplication

noncomputable section

open MeasureTheory
open scoped ENNReal MeasureTheory InnerProductSpace

variable {α : Type*} [MeasurableSpace α]

/-- Complex square-integrable functions for a measure `μ`. -/
abbrev ComplexL2 (μ : Measure α) := ↥(Lp ℂ 2 μ)

/-- Essentially bounded complex multipliers for a measure `μ`. -/
abbrev ComplexLInf (μ : Measure α) := ↥(Lp ℂ ∞ μ)

/-- Multiplication by an `L∞` function as a bounded operator on `L²`.

Pointwise this is `ψ ↦ f ψ`. The construction uses Mathlib's heterogeneous `Lp` multiplication
with exponents `∞`, `2`, and `2`. -/
noncomputable def multiplicationOperator
    (μ : Measure α) (f : ComplexLInf μ) : ComplexL2 μ →L[ℂ] ComplexL2 μ :=
  LinearMap.mkContinuous
    { toFun := fun ψ => (f • ψ : ComplexL2 μ)
      map_add' := by
        intro ψ φ
        exact Lp.add_smul f ψ φ
      map_smul' := by
        intro c ψ
        exact (Lp.smul_comm c f ψ).symm }
    ‖f‖
    (fun ψ => Lp.norm_smul_le f ψ)

/-- The multiplication operator has operator norm at most the `L∞` norm of its multiplier. -/
theorem multiplicationOperator_norm_le
    (μ : Measure α) (f : ComplexLInf μ) :
    ‖multiplicationOperator μ f‖ ≤ ‖f‖ := by
  apply ContinuousLinearMap.opNorm_le_bound
  · exact norm_nonneg f
  · intro ψ
    exact Lp.norm_smul_le f ψ

/-- The bounded multiplication operator agrees almost everywhere with pointwise multiplication of
representatives. -/
private theorem multiplicationOperator_coeFn
    (μ : Measure α) (f : ComplexLInf μ) (ψ : ComplexL2 μ) :
    (multiplicationOperator μ f ψ : α → ℂ) =ᵐ[μ]
      fun x => f x * ψ x := by
  exact Lp.coeFn_lpSMul (r := (2 : ℝ≥0∞)) f ψ

/-- The `L²` expectation of a bounded multiplication operator is the integral of the pointwise
inner-product density. -/
theorem inner_multiplicationOperator_eq_integral
    (μ : Measure α) (f : ComplexLInf μ) (ψ : ComplexL2 μ) :
    inner ℂ ψ (multiplicationOperator μ f ψ) =
      ∫ x, inner ℂ (ψ x) (f x * ψ x) ∂μ := by
  rw [MeasureTheory.L2.inner_def]
  apply integral_congr_ae
  filter_upwards [multiplicationOperator_coeFn μ f ψ] with x hx
  rw [hx]

/-- Multiplication by a bounded real function is symmetric on complex `L²`. -/
theorem realMultiplicationOperator_symmetric
    (μ : Measure α) (f : α → ℝ)
    (hf : MemLp (fun x => (f x : ℂ)) ∞ μ)
    (ψ φ : ComplexL2 μ) :
    inner ℂ (multiplicationOperator μ (hf.toLp (fun x => (f x : ℂ))) ψ) φ =
      inner ℂ ψ (multiplicationOperator μ (hf.toLp (fun x => (f x : ℂ))) φ) := by
  rw [MeasureTheory.L2.inner_def, MeasureTheory.L2.inner_def]
  apply integral_congr_ae
  filter_upwards
      [multiplicationOperator_coeFn μ (hf.toLp (fun x => (f x : ℂ))) ψ,
       multiplicationOperator_coeFn μ (hf.toLp (fun x => (f x : ℂ))) φ,
       hf.coeFn_toLp] with x hψ hφ hf'
  rw [hψ, hφ, hf']
  simp [RCLike.inner_apply, mul_assoc]; ring

/-- The imaginary part of a real-multiplier matrix element is the weighted
imaginary part of the pointwise inner product. -/
theorem inner_realMultiplicationOperator_im
    (μ : Measure α) (f : α → ℝ)
    (hf : MemLp (fun x => (f x : ℂ)) ∞ μ)
    (u w : ComplexL2 μ) :
    (inner ℂ (multiplicationOperator μ (hf.toLp (fun x => (f x : ℂ))) u) w).im =
      ∫ x, f x * (inner ℂ (u x) (w x)).im ∂μ := by
  let v := multiplicationOperator μ (hf.toLp (fun x => (f x : ℂ))) u
  change (inner ℂ v w).im = _
  have hi := Complex.imCLM.integral_comp_comm (MeasureTheory.L2.integrable_inner (𝕜 := ℂ) v w)
  change (∫ x, (inner ℂ (v x) (w x)).im ∂μ) =
    (∫ x, inner ℂ (v x) (w x) ∂μ).im at hi
  rw [MeasureTheory.L2.inner_def, ← hi]
  apply integral_congr_ae
  filter_upwards [multiplicationOperator_coeFn μ (hf.toLp (fun x => (f x : ℂ))) u,
    hf.coeFn_toLp] with x hv hf'
  change v x = _ at hv
  rw [hv, hf']
  simp [RCLike.inner_apply, Complex.mul_re, Complex.mul_im]; ring

/-- The inner product of two real multipliers applied to the same vector is real. -/
theorem inner_realMultiplicationOperators_im_eq_zero
    (μ : Measure α) (f g : α → ℝ)
    (hf : MemLp (fun x => (f x : ℂ)) ∞ μ) (hg : MemLp (fun x => (g x : ℂ)) ∞ μ)
    (u : ComplexL2 μ) :
    (inner ℂ (multiplicationOperator μ (hf.toLp (fun x => (f x : ℂ))) u)
      (multiplicationOperator μ (hg.toLp (fun x => (g x : ℂ))) u)).im = 0 := by
  rw [inner_realMultiplicationOperator_im, ← integral_zero α]
  apply integral_congr_ae
  filter_upwards [multiplicationOperator_coeFn μ (hg.toLp (fun x => (g x : ℂ))) u,
    hg.coeFn_toLp] with x hx hg'
  rw [hx, hg']
  change f x * (inner ℂ (u x) ((g x : ℂ) • u x)).im = 0
  have h : (inner ℂ (u x) (u x)).im = 0 := inner_self_im (𝕜 := ℂ) (u x)
  simp only [inner_smul_right, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    h, mul_zero, zero_mul, add_zero]

/-- Multiplication on complex `L²` depends complex-linearly on the `L∞` multiplier, after
forgetting continuity of each individual operator. -/
noncomputable def multiplicationLinear (μ : Measure α) :
    ComplexLInf μ →ₗ[ℂ] (ComplexL2 μ →ₗ[ℂ] ComplexL2 μ) where
  toFun := fun f => (multiplicationOperator μ f).toLinearMap
  map_add' := by
    intro f g
    apply LinearMap.ext
    intro ψ
    change (f + g) • ψ = f • ψ + g • ψ
    exact Lp.smul_add f g ψ
  map_smul' := by
    intro c f
    apply LinearMap.ext
    intro ψ
    change (c • f) • ψ = c • (f • ψ)
    exact Lp.smul_assoc c f ψ

end
end L2Multiplication
