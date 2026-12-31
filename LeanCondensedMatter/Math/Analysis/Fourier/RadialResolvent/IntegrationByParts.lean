import LeanCondensedMatter.Math.Analysis.Fourier.RadialResolvent.Basic
import LeanCondensedMatter.Math.Analysis.Fourier.PolarRadialKernels.IntegrationByParts
import Mathlib.Tactic.FunProp

set_option linter.style.header false

/-!
# Quadratic radial resolvent Fourier integration and UV-limit bridge

Finite-interval integration by parts and a conditional improper Fourier limit for a fixed
complex quadratic spectral center.
-/

namespace RadialResolvent

noncomputable section

open PolarRadialKernels
open MeasureTheory
open scoped Interval

/-- Integration by parts takes globally defined weights. Extend the denominator by
one off the integration set, so that its inverse is only evaluated at regular points. -/
private theorem regular_weight (v : ℝ) (center : ℂ) (s : Set ℝ)
    (hden : ∀ p ∈ s, center - ((v ^ 2 * p ^ 2 : ℝ) : ℂ) ≠ 0) :
    ∃ W : ℝ → ℂ, (∀ p ∈ s, W p = (center - ((v ^ 2 * p ^ 2 : ℝ) : ℂ))⁻¹) ∧
      ∀ p ∈ s, HasDerivWithinAt W (2 * (v : ℂ) ^ 2 * (p : ℂ) * (W p) ^ 2) s p := by
  classical
  let D (p : ℝ) := if p ∈ s then center - ((v ^ 2 * p ^ 2 : ℝ) : ℂ) else 1
  have he (p : ℝ) (hp : p ∈ s) : D p = center - ((v ^ 2 * p ^ 2 : ℝ) : ℂ) :=
    ite_eq_left hp
  have hn (p : ℝ) : D p ≠ 0 := by
    by_cases hp : p ∈ s
    · rw [he p hp]
      exact hden p hp
    · simpa only [D, ite_eq_right hp] using (one_ne_zero : (1 : ℂ) ≠ 0)
  refine ⟨fun p => (D p)⁻¹, fun p hp => congrArg Inv.inv (he p hp), ?_⟩
  intro p hp
  have hd := (hasDerivAt_denominator v p center).hasDerivWithinAt.congr_of_mem he hp
  apply (hd.inv (hn p)).congr_deriv
  simp only [div_eq_mul_inv, inv_pow, neg_mul, neg_neg]

private theorem intervalIntegrable_kernel (v c a b : ℝ) (center : ℂ)
    (hden : ∀ p ∈ Set.uIcc a b, center - ((v ^ 2 * p ^ 2 : ℝ) : ℂ) ≠ 0) :
    IntervalIntegrable (fun p : ℝ => (p : ℂ) * polarFourierAngularKernel 0 (p * c) *
      (center - ((v ^ 2 * p ^ 2 : ℝ) : ℂ))⁻¹) volume a b := by
  have hd : Continuous (fun p : ℝ => center - ((v ^ 2 * p ^ 2 : ℝ) : ℂ)) := by fun_prop
  exact ((Complex.continuous_ofReal.mul ((continuous_polarFourierAngularKernel 0).comp
    (continuous_id.mul continuous_const))).continuousOn.mul
      (hd.continuousOn.inv₀ hden)).intervalIntegrable

/-- Integration by parts moves the radial derivative onto the resolvent. -/
theorem integral_fourierKernel_by_parts
    (v c a b : ℝ) (center : ℂ)
    (hden : ∀ p ∈ Set.uIcc a b, (center - ((v ^ 2 * p ^ 2 : ℝ) : ℂ)) ≠ 0) :
    (Complex.I * (c : ℂ)) *
        (∫ p in a..b, (p : ℂ) *
          polarFourierAngularKernel 0 (p * c) *
            ((center - ((v ^ 2 * p ^ 2 : ℝ) : ℂ)))⁻¹) =
      ((b : ℂ) * polarFourierAngularKernel 1 (b * c) *
        ((center - ((v ^ 2 * b ^ 2 : ℝ) : ℂ)))⁻¹) -
      ((a : ℂ) * polarFourierAngularKernel 1 (a * c) *
        ((center - ((v ^ 2 * a ^ 2 : ℝ) : ℂ)))⁻¹) -
      (∫ p in a..b,
        (p : ℂ) * polarFourierAngularKernel 1 (p * c) *
          ((2 : ℂ) * (v : ℂ) ^ 2 * (p : ℂ) *
            ((center - ((v ^ 2 * p ^ 2 : ℝ) : ℂ)))⁻¹ ^ 2)) := by
  have hK (n : ℕ) : Continuous (fun p : ℝ => (p : ℂ) * polarFourierAngularKernel n (p * c)) :=
    Complex.continuous_ofReal.mul ((continuous_polarFourierAngularKernel n).comp
      (continuous_id.mul continuous_const))
  have hd : Continuous (fun p : ℝ => center - ((v ^ 2 * p ^ 2 : ℝ) : ℂ)) := by fun_prop
  have _hi := intervalIntegrable_kernel v c a b center hden
  have hc : Continuous (fun p : ℝ => (2 : ℂ) * (v : ℂ) ^ 2 * (p : ℂ)) :=
    continuous_const.mul Complex.continuous_ofReal
  have _hrem := ((hK 1).continuousOn.mul (hc.continuousOn.mul
    ((hd.continuousOn.inv₀ hden).pow 2))).intervalIntegrable (μ := volume)
  obtain ⟨W, he, hw⟩ := regular_weight v center _ hden
  let G (p : ℝ) := (2 : ℂ) * (v : ℂ) ^ 2 * (p : ℂ) * W p ^ 2
  have hW : ContinuousOn W (Set.uIcc a b) := fun p hp => (hw p hp).continuousWithinAt
  have hG : ContinuousOn G (Set.uIcc a b) := hc.continuousOn.mul (hW.pow 2)
  have _hiW := ((hK 0).continuousOn.mul hW).intervalIntegrable (μ := volume)
  have _hiG := ((hK 1).continuousOn.mul hG).intervalIntegrable (μ := volume)
  have h := integral_polarFourierZerothAngularKernel_mul_weight_by_parts c a b W G hw
    hG.intervalIntegrable
  rw [he b Set.right_mem_uIcc, he a Set.left_mem_uIcc] at h
  convert h using 2
  · apply intervalIntegral.integral_congr
    intro p hp
    dsimp only
    rw [he p hp]
  · apply intervalIntegral.integral_congr
    intro p hp
    dsimp only [G]
    rw [he p hp]

/-- A cutoff limit theorem for a quadratic Fourier resolvent,
assuming exactly the two ultraviolet conditions isolated by the preceding
finite-interval integration-by-parts theorem. This statement keeps the
complex spectral center fixed while its radial integration cutoff increases.
-/
theorem tendsto_fourierTail_of_integrableOn
    (v c a : ℝ) (center : ℂ) (hc : c ≠ 0)
    (hden : ∀ p ∈ Set.Ici a, (center - ((v ^ 2 * p ^ 2 : ℝ) : ℂ)) ≠ 0)
    (hint : IntegrableOn (fun p : ℝ =>
      (p : ℂ) * polarFourierAngularKernel 1 (p * c) *
        ((2 : ℂ) * (v : ℂ) ^ 2 * (p : ℂ) *
          ((center - ((v ^ 2 * p ^ 2 : ℝ) : ℂ)))⁻¹ ^ 2))
      (Set.Ioi a))
    (hboundary : Filter.Tendsto (fun b : ℝ =>
      (b : ℂ) * polarFourierAngularKernel 1 (b * c) *
        ((center - ((v ^ 2 * b ^ 2 : ℝ) : ℂ)))⁻¹)
      Filter.atTop (nhds 0)) :
    have hd (b : ℝ) (hb : a ≤ b) (p : ℝ) (hp : p ∈ Set.uIcc a b) :
        center - ((v ^ 2 * p ^ 2 : ℝ) : ℂ) ≠ 0 := by
      rw [Set.uIcc_of_le hb] at hp
      exact hden p hp.1
    have _hi (b : ℝ) (hb : a ≤ b) := intervalIntegrable_kernel v c a b center (hd b hb)
    Filter.Tendsto
      (fun b : ℝ => ∫ p in a..b,
        (p : ℂ) * polarFourierAngularKernel 0 (p * c) *
          ((center - ((v ^ 2 * p ^ 2 : ℝ) : ℂ)))⁻¹)
      Filter.atTop
      (nhds ((-((a : ℂ) *
          polarFourierAngularKernel 1 (a * c) *
          ((center - ((v ^ 2 * a ^ 2 : ℝ) : ℂ)))⁻¹) -
        ∫ p in Set.Ioi a, (p : ℂ) *
          polarFourierAngularKernel 1 (p * c) *
          ((2 : ℂ) * (v : ℂ) ^ 2 * (p : ℂ) *
            ((center - ((v ^ 2 * p ^ 2 : ℝ) : ℂ)))⁻¹ ^ 2)) /
        (Complex.I * (c : ℂ)))) := by
  intro hd hi
  obtain ⟨W, he, hw⟩ := regular_weight v center _ hden
  let G (p : ℝ) := (2 : ℂ) * (v : ℂ) ^ 2 * (p : ℂ) * W p ^ 2
  have hW : ContinuousOn W (Set.Ici a) := fun p hp => (hw p hp).continuousWithinAt
  have _hiW (b : ℝ) (hb : a ≤ b) : IntervalIntegrable (fun p : ℝ =>
      (p : ℂ) * polarFourierAngularKernel 0 (p * c) * W p) volume a b := by
    have hsub : Set.uIcc a b ⊆ Set.Ici a := by
      rw [Set.uIcc_of_le hb]
      exact Set.Icc_subset_Ici_self
    exact ((Complex.continuous_ofReal.mul ((continuous_polarFourierAngularKernel 0).comp
      (continuous_id.mul continuous_const))).continuousOn.mul (hW.mono hsub)).intervalIntegrable
  have hG : ContinuousOn G (Set.Ici a) :=
    (continuous_const.mul Complex.continuous_ofReal).continuousOn.mul (hW.pow 2)
  have heq : Set.EqOn (fun p : ℝ => (p : ℂ) * polarFourierAngularKernel 1 (p * c) *
      ((2 : ℂ) * (v : ℂ) ^ 2 * (p : ℂ) *
        ((center - ((v ^ 2 * p ^ 2 : ℝ) : ℂ)))⁻¹ ^ 2))
      (fun p : ℝ => (p : ℂ) * polarFourierAngularKernel 1 (p * c) * G p) (Set.Ioi a) := by
    intro p hp
    dsimp only [G]
    rw [he p (Set.Ioi_subset_Ici_self hp)]
  have hiG := hint.congr_fun heq measurableSet_Ioi
  have hb : Filter.Tendsto
      (fun p : ℝ => (p : ℂ) * polarFourierAngularKernel 1 (p * c) * W p)
      Filter.atTop (nhds 0) := by
    refine hboundary.congr' ((Filter.eventually_ge_atTop a).mono ?_)
    intro p hp
    dsimp only
    rw [he p hp]
  have hrem := setIntegral_congr_fun (μ := volume) (s := Set.Ioi a) measurableSet_Ioi heq
  rw [hrem, ← he a Set.self_mem_Ici]
  refine (tendsto_integral_polarFourierZerothAngularKernel_of_by_parts c a hc W G hw hG hiG hb).congr'
    ((Filter.eventually_ge_atTop a).mono ?_)
  intro b hb
  apply intervalIntegral.integral_congr
  intro p hp
  dsimp only
  rw [Set.uIcc_of_le hb] at hp
  rw [he p hp.1]

end

end RadialResolvent
