import Mathlib.Analysis.Fourier.LpSpace

set_option linter.style.header false

/-!
# Plancherel for integrable square-integrable functions

The classical Fourier integral of an `L¹ ∩ L²` function agrees almost everywhere with
Mathlib's Fourier transform on `L²`. The proof pairs with smooth compactly supported tests.
-/

noncomputable section

open scoped ContDiff
open MeasureTheory FourierTransform SchwartzMap

namespace FourierPlancherel

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- For an integrable square-integrable symbol the Fourier integral represents
the Fourier–Plancherel transform, even for a sharp cutoff. -/
theorem fourier_ae_eq_L2 (f : E → ℂ) (h1 : Integrable f) (h2 : MemLp f 2) :
    𝓕 f =ᵐ[volume] (𝓕 (h2.toLp f) : Lp ℂ 2 (volume : Measure E)) := by
  let u := h2.toLp f
  let v := 𝓕 u
  have hc : Continuous (𝓕 f) :=
    VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar (innerSL ℝ).continuous₂ h1
  have hv := (Lp.memLp v).locallyIntegrable (by norm_num)
  apply ae_eq_of_integral_contDiff_smul_eq hc.locallyIntegrable hv
  intro g hg hgc
  have _hleft : Integrable (fun x => g x • 𝓕 f x) :=
    hc.locallyIntegrable.integrable_smul_left_of_hasCompactSupport hg.continuous hgc
  have _hright := hv.integrable_smul_left_of_hasCompactSupport hg.continuous hgc
  let t := (hgc.comp_left (show Complex.ofRealCLM 0 = 0 by simp)).toSchwartzMap
    (show ContDiff ℝ ∞ (Complex.ofRealCLM ∘ g) by fun_prop)
  have _htu : Integrable (fun x => 𝓕 t x • u x) := (𝓕 t).memLp 2 |>.integrable_mul (Lp.memLp u)
  have _htv : Integrable (fun x => t x • v x) := (t.memLp 2).integrable_mul (Lp.memLp v)
  have _hft : Integrable (fun x => f x * 𝓕 t x) := h2.integrable_mul ((𝓕 t).memLp 2)
  have _htf : Integrable (fun x => 𝓕 f x * t x) :=
    (hc.mul t.continuous).integrable_of_hasCompactSupport
      (HasCompactSupport.mul_left (by exact hgc.comp_left (show Complex.ofRealCLM 0 = 0 by simp)))
  have test := congrArg (fun D : 𝓢'(E, ℂ) => D t) (Lp.fourier_toTemperedDistribution_eq u)
  simp only [TemperedDistribution.fourier_apply, Lp.toTemperedDistribution_apply] at test
  change (∫ x, (𝓕 t x) • u x) = ∫ x, t x • v x at test
  have hinner : Integrable (fun x =>
      f x • VectorFourier.fourierIntegral Real.fourierChar volume (innerₗ E) t x) := _hft
  have _hflip : Integrable (fun x =>
      f x • VectorFourier.fourierIntegral Real.fourierChar volume (innerₗ E).flip t x) := by
    rw [flip_innerₗ]
    exact hinner
  have swap := VectorFourier.integral_fourierIntegral_smul_eq_flip (L := innerₗ E) (ν := volume)
    Real.continuous_fourierChar continuous_inner h1 t.integrable
  rw [flip_innerₗ] at swap
  change (∫ x, 𝓕 f x * t x) = ∫ x, f x * 𝓕 t x at swap
  calc
    _ = ∫ x, 𝓕 f x * t x := by simp [t, Complex.real_smul, mul_comm]
    _ = _ := swap
    _ = ∫ x, (𝓕 t x) • u x := by
      apply integral_congr_ae
      filter_upwards [h2.coeFn_toLp] with x hx
      change _ = 𝓕 t x * (h2.toLp f) x
      rw [hx, mul_comm]
    _ = _ := test
    _ = _ := by simp [t, v, u, Complex.real_smul]

private theorem integral_norm_sq (u : Lp ℂ 2 (volume : Measure E)) :
    (∫ x, ‖u x‖^2) = ‖u‖^2 := by
  have _hu := (Lp.memLp u).norm.integrable_sq
  have _hcast : Integrable (fun x => (‖u x‖ : ℂ) ^ 2) := by
    simp only [← Complex.ofReal_pow]
    exact _hu.ofReal (𝕜 := ℂ)
  have _hi := L2.integrable_inner (𝕜 := ℂ) u u
  have h := L2.inner_def (𝕜 := ℂ) u u
  simp only [inner_self_eq_norm_sq_to_K] at h
  exact_mod_cast h.symm

/-- Plancherel in the integral normalization used for the unbundled symbol. -/
theorem integral_norm_fourier_sq (f : E → ℂ) (h1 : Integrable f) (h2 : MemLp f 2) :
    (∫ x, ‖𝓕 f x‖^2) = ∫ x, ‖f x‖^2 := by
  have ha := fourier_ae_eq_L2 f h1 h2
  have _hf := h2.norm.integrable_sq
  have _hu := (Lp.memLp (h2.toLp f)).norm.integrable_sq
  have hF := Lp.memLp (𝓕 (h2.toLp f) : Lp ℂ 2 (volume : Measure E))
  have _hF := hF.norm.integrable_sq
  have _hFourier := ((memLp_congr_ae ha).mpr hF).norm.integrable_sq
  calc
    _ = ∫ x, ‖(𝓕 (h2.toLp f) : Lp ℂ 2 (volume : Measure E)) x‖^2 := by
      apply integral_congr_ae
      filter_upwards [ha] with x hx using congrArg (fun z : ℂ => ‖z‖^2) hx
    _ = _ := integral_norm_sq _
    _ = ‖h2.toLp f‖^2 := by rw [Lp.norm_fourier_eq]
    _ = _ := (integral_norm_sq _).symm
    _ = _ := by
      apply integral_congr_ae
      filter_upwards [h2.coeFn_toLp] with x hx using congrArg (fun z : ℂ => ‖z‖^2) hx

end FourierPlancherel
