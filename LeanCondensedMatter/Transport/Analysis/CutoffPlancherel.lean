import LeanCondensedMatter.Math.Analysis.Fourier.DiskGrid
import LeanCondensedMatter.Math.Analysis.Fourier.Plancherel
import LeanCondensedMatter.Transport.Analysis.MomentumGrid
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

set_option linter.style.header false

/-!
# Plancherel for physical momentum with a sharp disk cutoff

The two-dimensional inverse transform uses `exp(+i p·r/ℏ)` and the measure
`d²p/(2πℏ)²`. Changing the position variable cancels one copy of that prefactor.
-/

noncomputable section

namespace QuantumTheory.Transport

open DiskGrid
open MeasureTheory FourierTransform PolarRadialKernels

private theorem cutoff_fourier_repr (h R : ℝ) [NeZero h] (hR : 0 ≤ R)
    (f : (Fin 2 → ℝ) → ℂ) (hf : Continuous f) (w : ℂ) :
    let e := Complex.measurableEquivPi
    let F := (Metric.closedBall (0 : ℂ) R).indicator (fun z => f (e z))
    finiteCutoffMomentumPolarInverseFourier h R (fun p θ => f (polarPoint2D p θ)) (e w) =
      (momentumMeasurePrefactor h : ℂ) * 𝓕 F ((-(2 * Real.pi * h)⁻¹) • w) := by
  intro e F
  let K (k : Fin 2 → ℝ) := Complex.exp (Complex.I * ((dotProduct k (e w) / h : ℝ) : ℂ)) * f k
  have hK : Continuous K := by dsimp [K, dotProduct]; fun_prop
  let B := Metric.closedBall (0 : ℂ) R
  have _hdisk : Integrable K (volume.restrict (Complex.measurableEquivPi '' B)) :=
    integrableOn_momentumDisk hK R
  have he : Continuous e := Complex.basisOneI.equivFun.toContinuousLinearEquiv.continuous
  have hpull : Integrable (fun z => K (e z)) (volume.restrict B) :=
    (hK.comp he).continuousOn.integrableOn_compact (isCompact_closedBall _ _)
  have _hind := (integrable_indicator_iff Metric.isClosed_closedBall.measurableSet).2 hpull
  have hF : Integrable F := (integrable_indicator_iff Metric.isClosed_closedBall.measurableSet).2
    ((hf.comp he).continuousOn.integrableOn_compact (isCompact_closedBall _ _))
  have _hphase : Integrable (fun z : ℂ =>
      Complex.exp ((↑(-2 * Real.pi * inner ℝ z ((-(2 * Real.pi * h)⁻¹) • w)) : ℂ) *
        Complex.I) • F z) := by
    simpa only [Circle.smul_def, Real.fourierChar_apply, mul_neg, neg_mul] using
      (Real.fourierIntegral_convergent_iff ((-(2 * Real.pi * h)⁻¹) • w)).2 hF
  rw [finiteCutoffMomentumPolarInverseFourier_eq_integral _ _ (fun p θ => f (polarPoint2D p θ)) _
    (hf.comp (continuous_polarPoint2D continuous_fst continuous_snd))]
  congr 1
  have hpol := integral_momentumDisk_eq_polar R hR K hK
  simp only [K, ← mul_assoc] at hpol
  rw [← hpol, momentumDisk, Complex.volume_preserving_equiv_pi.setIntegral_image_emb
    Complex.measurableEquivPi.measurableEmbedding, Real.fourier_eq']
  rw [← integral_indicator Metric.isClosed_closedBall.measurableSet]
  apply integral_congr_ae
  filter_upwards with z
  by_cases hz : z ∈ Metric.closedBall (0 : ℂ) R
  · simp only [F, Set.indicator_of_mem hz, smul_eq_mul]
    congr 2
    rw [real_inner_smul_right, real_inner_eq_re_inner ℂ, RCLike.inner_apply]
    simp only [e, Complex.measurableEquivPi_apply, dotProduct, Fin.sum_univ_two,
      Matrix.cons_val_zero, Matrix.cons_val_one, RCLike.re_eq_complex_re, Complex.mul_re, Complex.conj_re, Complex.conj_im]
    push_cast
    field_simp [(NeZero.ne h), Real.pi_ne_zero]
    ring
  · simp [F, Set.indicator_of_notMem hz]

/-- Plancherel for the physical two-dimensional hard-disk inverse Fourier integral.
The full position-space mass has one (not two) copies of the momentum measure prefactor. -/
theorem integral_norm_sq_finiteCutoffMomentumPolarInverseFourier (h R : ℝ) [NeZero h]
    (hR : 0 ≤ R) (f : (Fin 2 → ℝ) → ℂ) (hf : Continuous f) :
    Integrable (fun r => ‖finiteCutoffMomentumPolarInverseFourier h R (fun p θ => f (polarPoint2D p θ)) r‖^2) ∧
    (∫ r, ‖finiteCutoffMomentumPolarInverseFourier h R (fun p θ => f (polarPoint2D p θ)) r‖^2) =
      momentumMeasurePrefactor h * ∫ k in momentumDisk R, ‖f k‖^2 := by
  have hh := NeZero.ne h
  let e := Complex.measurableEquivPi
  let B := Metric.closedBall (0 : ℂ) R
  let F := B.indicator (fun z => f (e z))
  have hB : MeasurableSet B := Metric.isClosed_closedBall.measurableSet
  have hc : Continuous (fun z => f (e z)) := hf.comp Complex.basisOneI.equivFun.toContinuousLinearEquiv.continuous
  have h1 : Integrable F := (integrable_indicator_iff hB).2 (hc.continuousOn.integrableOn_compact (isCompact_closedBall _ _))
  have hsq : Integrable (fun z => ‖f (e z)‖^2) (volume.restrict B) :=
    (hc.norm.pow 2).continuousOn.integrableOn_compact (isCompact_closedBall _ _)
  have h2 : MemLp F 2 := (memLp_indicator_iff_restrict hB.nullMeasurableSet).2 <|
    (memLp_two_iff_integrable_sq_norm hc.aestronglyMeasurable).2 hsq
  have ht (z : ℂ) := cutoff_fourier_repr h R hR f hf z
  change ∀ z : ℂ, _ = (momentumMeasurePrefactor h : ℂ) * 𝓕 F ((-(2 * Real.pi * h)⁻¹) • z) at ht
  have hm : MemLp (𝓕 F) 2 := (memLp_congr_ae (FourierPlancherel.fourier_ae_eq_L2 F h1 h2)).2 (Lp.memLp _)
  have hs := (memLp_two_iff_integrable_sq_norm hm.aestronglyMeasurable).1 hm
  have hshift := hs.comp_smul (R := -(2 * Real.pi * h)⁻¹)
    (neg_ne_zero.mpr (inv_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) Real.pi_ne_zero) hh)))
  have hscaled := hshift.const_mul (‖(momentumMeasurePrefactor h : ℂ)‖ ^ 2)
  have hnorm (z : ℂ) : ‖finiteCutoffMomentumPolarInverseFourier h R
      (fun p θ => f (polarPoint2D p θ)) (Complex.measurableEquivPi z)‖^2 =
      ‖(momentumMeasurePrefactor h : ℂ)‖ ^ 2 * ‖𝓕 F ((-(2 * Real.pi * h)⁻¹) • z)‖ ^ 2 := by
    rw [ht, norm_mul, mul_pow]
  have hpull : Integrable (fun z : ℂ => ‖finiteCutoffMomentumPolarInverseFourier h R
      (fun p θ => f (polarPoint2D p θ)) (Complex.measurableEquivPi z)‖^2) := by
    simp only [hnorm]
    exact hscaled
  refine ⟨(Complex.volume_preserving_equiv_pi.integrable_comp_emb
    Complex.measurableEquivPi.measurableEmbedding).1 hpull, ?_⟩
  have _hdisk : Integrable (fun k => ‖f k‖^2) (volume.restrict (Complex.measurableEquivPi '' B)) :=
    integrableOn_momentumDisk (hf.norm.pow 2) R
  have _hind := (integrable_indicator_iff hB).2 hsq
  have _hF := (memLp_two_iff_integrable_sq_norm h2.aestronglyMeasurable).1 h2
  rw [← Complex.volume_preserving_equiv_pi.integral_comp Complex.measurableEquivPi.measurableEmbedding]
  simp_rw [hnorm]
  rw [integral_const_mul, Measure.integral_comp_smul (μ := volume) (fun z : ℂ => ‖𝓕 F z‖^2),
    Complex.finrank_real_complex, FourierPlancherel.integral_norm_fourier_sq F h1 h2]
  have heq : (fun z => ‖F z‖^2) = B.indicator (fun z => ‖f (e z)‖^2) := by
    funext z
    by_cases hz : z ∈ B <;> simp [F, hz]
  rw [heq, integral_indicator hB, momentumDisk, Complex.volume_preserving_equiv_pi.setIntegral_image_emb
    Complex.measurableEquivPi.measurableEmbedding]
  simp only [momentumMeasurePrefactor, Complex.norm_real, Real.norm_eq_abs, smul_eq_mul, ← mul_assoc]
  congr 1
  rw [abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)]
  field_simp [Real.pi_ne_zero, hh]

end QuantumTheory.Transport
