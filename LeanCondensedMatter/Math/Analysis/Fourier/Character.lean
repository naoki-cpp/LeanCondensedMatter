import Mathlib.MeasureTheory.Integral.IntervalAverage
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Algebra.Group.AddChar

set_option linter.style.header false

/-! # Translation averages of characters

A positive shift samples the negative Fourier index of the interval representative.
-/

open MeasureTheory
open scoped Real

/-- A character diagonalizes weighted translation averages with integrable weighted character. -/
theorem AddChar.integral_mul_translate {G : Type*} [AddMonoid G] [MeasurableSpace G]
    {μ : Measure G} (χ : AddChar G ℂ) (K : G → ℂ) (x : G)
    (hK : Integrable (fun y => K y * χ y) μ) :
    (∫ y, K y * χ (x + y) ∂μ) = (∫ y, K y * χ y ∂μ) * χ x := by
  have hmul (y : G) : K y * χ (x + y) = K y * χ y * χ x := by
    rw [χ.map_add_eq_mul, mul_comm (χ x), ← mul_assoc]
  have _hshift : Integrable (fun y => K y * χ (x + y)) μ :=
    (hK.mul_const (χ x)).congr (Filter.Eventually.of_forall fun y => (hmul y).symm)
  rw [← integral_mul_const]
  exact integral_congr_ae (Filter.Eventually.of_forall hmul)

namespace AngularHarmonics

local instance : Fact (0 < 2 * π) := ⟨Real.two_pi_pos⟩

/-- The interval mean of a circle function is its normalized Haar integral. -/
theorem intervalAverage_eq_integral_haarAddCircle (f : AddCircle (2 * π) → ℝ)
    (hf : Integrable f AddCircle.haarAddCircle) :
    (⨍ θ in (0 : ℝ)..(2 * Real.pi), f θ) = ∫ θ, f θ ∂AddCircle.haarAddCircle := by
  have hv : Integrable f := by
    rw [AddCircle.volume_eq_smul_haarAddCircle]
    exact hf.smul_measure ENNReal.ofReal_ne_top
  have hi : IntervalIntegrable (fun θ : ℝ => f θ) volume 0 (0 + 2 * π) := by
    apply (intervalIntegrable_iff_integrableOn_Ioc_of_le (by positivity)).mpr
    exact (AddCircle.measurePreserving_mk (2 * π) 0).integrable_comp_of_integrable hv
  have _hi : IntervalIntegrable (fun θ : ℝ => f θ) volume 0 (2 * π) := by
    simpa only [zero_add] using hi
  rw [interval_average_eq_div, sub_zero, AddCircle.integral_haarAddCircle,
    ← AddCircle.intervalIntegral_preimage (2 * π) 0 f, zero_add, smul_eq_mul, div_eq_inv_mul]

/-- The mean is the constant Fourier coefficient of the interval representative. -/
theorem intervalAverage_eq_fourierCoeffOn_zero (f : ℝ → ℝ)
    (hf : IntervalIntegrable f volume 0 (2 * π)) :
    ↑(⨍ θ in (0 : ℝ)..(2 * Real.pi), f θ) = fourierCoeffOn Real.two_pi_pos (fun θ => (f θ : ℂ)) 0 := by
  have hc : IntervalIntegrable (fun x => (f x : ℂ)) volume 0 (2 * π) :=
    ⟨hf.1.ofReal, hf.2.ofReal⟩
  have _hi : IntervalIntegrable (fun x => fourier (-0) (x : AddCircle (2 * π - 0)) •
      (f x : ℂ)) volume 0 (2 * π) := by simpa using hc
  have hmode : Set.EqOn (fun x : ℝ => fourier (-0) (x : AddCircle (2 * π - 0)) •
      (f x : ℂ)) (fun x => (f x : ℂ)) (Set.uIcc 0 (2 * π)) := fun x _ => by simp
  rw [fourierCoeffOn_eq_integral, intervalIntegral.integral_congr hmode]
  simp only [intervalIntegral.integral_ofReal, interval_average_eq_div, sub_zero,
    Complex.real_smul, Complex.ofReal_mul, div_eq_inv_mul, mul_one]

/-- On the full turn the Fourier character has angular frequency exactly `n`. -/
theorem fourier_two_pi_apply (n : ℤ) (x : ℝ) :
    fourier n (x : AddCircle (2 * π)) = Complex.exp (↑((n : ℝ) * x) * Complex.I) := by
  rw [fourier_coe_apply]
  push_cast
  field_simp [Real.pi_ne_zero]

/-- Positive translations act on mode `n` by the coefficient at `-n`. -/
theorem integral_mul_fourier_translate {a b : ℝ} (hab : a < b)
    (K : ℝ → ℂ) (hK : IntervalIntegrable K volume a b) (n : ℤ) (x : ℝ) :
    (1 / (b - a)) • (∫ y in a..b, K y *
      fourier n ((x + y : ℝ) : AddCircle (b - a))) =
    fourierCoeffOn hab K (-n) * fourier n (x : AddCircle (b - a)) := by
  let χ : AddChar ℝ ℂ :=
    { toFun := fun t => fourier n (t : AddCircle (b - a))
      map_zero_eq_one' := by simp
      map_add_eq_mul' := fun u v => by
        simp only [AddCircle.coe_add, fourier_apply, smul_add, AddCircle.toCircle_add, Circle.coe_mul] }
  have hχ : Continuous (fun t : ℝ => fourier n (t : AddCircle (b - a))) := by
    simp only [fourier_coe_apply]
    fun_prop
  have hi := hK.mul_continuousOn hχ.continuousOn
  have _hs := hK.mul_continuousOn
    (hχ.comp (continuous_const (y := x) |>.add continuous_id)).continuousOn
  have _ht := hi.mul_const (χ x)
  have _hi : IntervalIntegrable (fun t => fourier (- -n) (t : AddCircle (b - a)) • K t)
      volume a b := by simpa only [neg_neg, smul_eq_mul, mul_comm] using hi
  have hmode : Set.EqOn (fun t : ℝ => fourier (- -n) (t : AddCircle (b - a)) • K t)
      (fun t => K t * fourier n (t : AddCircle (b - a))) (Set.uIcc a b) :=
    fun t _ => by simp only [neg_neg, smul_eq_mul, mul_comm]
  have hshift : Set.EqOn (fun y => K y * fourier n ((x + y : ℝ) : AddCircle (b - a)))
      (fun y => K y * fourier n (y : AddCircle (b - a)) * fourier n (x : AddCircle (b - a)))
      (Set.uIcc a b) := by
    intro y _
    change K y * χ (x + y) = K y * χ y * χ x
    rw [χ.map_add_eq_mul, mul_comm (χ x), ← mul_assoc]
  rw [fourierCoeffOn_eq_integral, intervalIntegral.integral_congr hmode,
    intervalIntegral.integral_congr hshift, intervalIntegral.integral_mul_const, smul_mul_assoc]

/-- Every finite trigonometric polynomial is transformed mode by mode, with no
degree bound. Both signs of the frequency and the constant mode are allowed. -/
theorem integral_mul_fourier_sum_translate {a b : ℝ} (hab : a < b)
    (K : ℝ → ℂ) (hK : IntervalIntegrable K volume a b)
    (s : Finset ℤ) (c : ℤ → ℂ) (x : ℝ) :
    (1 / (b - a)) • (∫ y in a..b, K y *
      ∑ n ∈ s, fourier n ((x + y : ℝ) : AddCircle (b - a)) * c n) =
    ∑ n ∈ s, fourierCoeffOn hab K (-n) * fourier n (x : AddCircle (b - a)) * c n := by
  have hmode (n : ℤ) : IntervalIntegrable (fun y => K y *
      fourier n ((x + y : ℝ) : AddCircle (b - a))) volume a b :=
    hK.mul_continuousOn (by simp only [fourier_coe_apply]; fun_prop)
  let F (n : ℤ) (y : ℝ) := K y * fourier n ((x + y : ℝ) : AddCircle (b - a)) * c n
  have hf (n : ℤ) : IntervalIntegrable (F n) volume a b := (hmode n).mul_const _
  have _hsum : IntervalIntegrable (fun y => ∑ n ∈ s, F n y) volume a b := by
    simpa only [← Finset.sum_apply] using IntervalIntegrable.sum s (fun n _ => hf n)
  have hsum : Set.EqOn (fun y => K y *
      ∑ n ∈ s, fourier n ((x + y : ℝ) : AddCircle (b - a)) * c n)
      (fun y => ∑ n ∈ s, F n y) (Set.uIcc a b) :=
    fun y _ => by simp only [F, Finset.mul_sum, mul_assoc]
  rw [intervalIntegral.integral_congr hsum]
  rw [intervalIntegral.integral_finsetSum, Finset.smul_sum]
  · refine Finset.sum_congr rfl fun n _ => ?_
    unfold F
    rw [intervalIntegral.integral_mul_const, ← smul_mul_assoc,
      integral_mul_fourier_translate hab K hK]
  · exact fun n _ => hf n

/-- Real projections of a translated mode include both cosine and sine responses. -/
theorem intervalAverage_mul_fourier_translate (W : ℝ → ℝ)
    (hW : IntervalIntegrable W volume 0 (2 * π))
    (n : ℤ) (x : ℝ) (L : ℂ →L[ℝ] ℝ) :
    (⨍ y in (0 : ℝ)..(2 * Real.pi), W y * L (fourier n ((x + y : ℝ) : AddCircle (2 * π)))) =
      L (fourierCoeffOn Real.two_pi_pos (fun y => (W y : ℂ)) (-n) *
        fourier n (x : AddCircle (2 * π))) := by
  have hc := hW.smul_continuousOn (g := fun y => fourier n ((x + y : ℝ) : AddCircle (2 * π)))
    (by simp only [fourier_two_pi_apply]; fun_prop)
  simp only [Complex.real_smul] at hc
  have hW' : IntervalIntegrable (fun y => (W y : ℂ)) volume 0 (2 * π) :=
    ⟨hW.1.ofReal, hW.2.ofReal⟩
  have h := integral_mul_fourier_translate Real.two_pi_pos (fun y => (W y : ℂ)) hW' n x
  simp only [fourier_coe_apply, sub_zero] at h hc ⊢
  have hmap {g : ℝ → ℂ} (hg : IntervalIntegrable g volume 0 (2 * π)) :
      IntervalIntegrable (fun t => L (g t)) volume 0 (2 * π) :=
    ⟨L.integrable_comp hg.1, L.integrable_comp hg.2⟩
  have _hL := hmap hc
  rw [← h, map_smul, ← L.intervalIntegral_comp_comm hc,
    interval_average_eq_div, sub_zero, smul_eq_mul, one_div, inv_mul_eq_div]
  simp_rw [← Complex.real_smul, map_smul, smul_eq_mul]

end AngularHarmonics
