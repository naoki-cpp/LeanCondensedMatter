import Mathlib.MeasureTheory.Integral.IntervalAverage
import LeanCondensedMatter.Math.Analysis.Fourier.CircleMean
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Algebra.Group.AddChar

set_option linter.style.header false

/-! # Translation averages of characters

A positive shift samples the negative Fourier index of the interval representative.
-/

open MeasureTheory
open scoped Real

/-- A character diagonalizes weighted translation averages for any measure. -/
theorem AddChar.integral_mul_translate {G : Type*} [AddMonoid G] [MeasurableSpace G]
    {μ : Measure G} (χ : AddChar G ℂ) (K : G → ℂ) (x : G) :
    (∫ y, K y * χ (x + y) ∂μ) = (∫ y, K y * χ y ∂μ) * χ x := by
  simp_rw [χ.map_add_eq_mul, mul_comm (χ x), ← mul_assoc]
  exact integral_mul_const _ _

namespace AngularHarmonics

local instance : Fact (0 < 2 * π) := ⟨Real.two_pi_pos⟩

/-- The interval mean of a circle function is its normalized Haar integral. -/
theorem circleMean_eq_integral_haarAddCircle (f : AddCircle (2 * π) → ℝ) :
    (⨍ θ in (0 : ℝ)..(2 * Real.pi), f θ) = ∫ θ, f θ ∂AddCircle.haarAddCircle := by
  rw [interval_average_eq_div, sub_zero, AddCircle.integral_haarAddCircle,
    ← AddCircle.intervalIntegral_preimage (2 * π) 0 f, zero_add, smul_eq_mul, div_eq_inv_mul]

/-- The mean is the constant Fourier coefficient of the interval representative. -/
theorem circleMean_eq_fourierCoeffOn_zero (f : ℝ → ℝ) :
    ↑(⨍ θ in (0 : ℝ)..(2 * Real.pi), f θ) = fourierCoeffOn Real.two_pi_pos (fun θ => (f θ : ℂ)) 0 := by
  rw [fourierCoeffOn_eq_integral, sub_zero, neg_zero]
  simp only [fourier_zero, one_smul, intervalIntegral.integral_ofReal, interval_average_eq_div, sub_zero,
    Complex.real_smul, Complex.ofReal_mul, div_eq_inv_mul, mul_one]

/-- On the full turn the Fourier character has angular frequency exactly `n`. -/
theorem fourier_two_pi_apply (n : ℤ) (x : ℝ) :
    fourier n (x : AddCircle (2 * π)) = Complex.exp (↑((n : ℝ) * x) * Complex.I) := by
  rw [fourier_coe_apply]
  push_cast
  field_simp [Real.pi_ne_zero]

/-- Positive translations act on mode `n` by the coefficient at `-n`. -/
theorem integral_mul_fourier_translate {a b : ℝ} (hab : a < b)
    (K : ℝ → ℂ) (n : ℤ) (x : ℝ) :
    (1 / (b - a)) • (∫ y in a..b, K y *
      fourier n ((x + y : ℝ) : AddCircle (b - a))) =
    fourierCoeffOn hab K (-n) * fourier n (x : AddCircle (b - a)) := by
  let χ : AddChar ℝ ℂ :=
    { toFun := fun t => fourier n (t : AddCircle (b - a))
      map_zero_eq_one' := by simp
      map_add_eq_mul' := fun u v => by
        simp only [fourier_coe_apply, Complex.ofReal_add, mul_add, add_div, Complex.exp_add] }
  rw [fourierCoeffOn_eq_integral, neg_neg]
  simp only [smul_eq_mul, mul_comm (fourier n (_ : AddCircle (b - a))) (K _)]
  rw [intervalIntegral.integral_of_le hab.le,
    intervalIntegral.integral_of_le hab.le, smul_mul_assoc]
  exact congrArg (fun z : ℂ => (1 / (b - a)) • z)
    (χ.integral_mul_translate (μ := volume.restrict (Set.Ioc a b)) K x)

/-- Every finite trigonometric polynomial is transformed mode by mode, with no
degree bound. Both signs of the frequency and the constant mode are allowed. -/
theorem integral_mul_fourier_sum_translate {a b : ℝ} (hab : a < b)
    (K : ℝ → ℂ) (hK : IntervalIntegrable K volume a b)
    (s : Finset ℤ) (c : ℤ → ℂ) (x : ℝ) :
    (1 / (b - a)) • (∫ y in a..b, K y *
      ∑ n ∈ s, fourier n ((x + y : ℝ) : AddCircle (b - a)) * c n) =
    ∑ n ∈ s, fourierCoeffOn hab K (-n) * fourier n (x : AddCircle (b - a)) * c n := by
  simp_rw [Finset.mul_sum, ← mul_assoc]
  rw [intervalIntegral.integral_finsetSum, Finset.smul_sum]
  · refine Finset.sum_congr rfl fun n _ => ?_
    rw [intervalIntegral.integral_mul_const, ← smul_mul_assoc,
      integral_mul_fourier_translate hab]
  · exact fun n _ => (hK.mul_continuousOn (by simp only [fourier_coe_apply]; fun_prop)).mul_const _

/-- Real projections of a translated mode include both cosine and sine responses. -/
theorem circleMean_mul_fourier_translate (W : ℝ → ℝ)
    (hW : IntervalIntegrable W volume 0 (2 * π))
    (n : ℤ) (x : ℝ) (L : ℂ →L[ℝ] ℝ) :
    (⨍ y in (0 : ℝ)..(2 * Real.pi), W y * L (fourier n ((x + y : ℝ) : AddCircle (2 * π)))) =
      L (fourierCoeffOn Real.two_pi_pos (fun y => (W y : ℂ)) (-n) *
        fourier n (x : AddCircle (2 * π))) := by
  have hc := hW.smul_continuousOn (g := fun y => fourier n ((x + y : ℝ) : AddCircle (2 * π)))
    (by simp only [fourier_two_pi_apply]; fun_prop)
  simp only [Complex.real_smul] at hc
  have h := integral_mul_fourier_translate Real.two_pi_pos (fun y => (W y : ℂ)) n x
  simp only [fourier_coe_apply, sub_zero] at h hc ⊢
  rw [← h, map_smul, ← L.intervalIntegral_comp_comm hc,
    interval_average_eq_div, sub_zero, smul_eq_mul, one_div, inv_mul_eq_div]
  simp_rw [← Complex.real_smul, map_smul, smul_eq_mul]

end AngularHarmonics
