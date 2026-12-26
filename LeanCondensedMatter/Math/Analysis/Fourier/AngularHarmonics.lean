import Mathlib.LinearAlgebra.Matrix.Trace
import LeanCondensedMatter.Math.Analysis.Fourier.Character
import Mathlib.Data.Fin.VecNotation
import Mathlib.MeasureTheory.Integral.IntervalAverage
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.Tactic

set_option linter.style.header false

/-! # Finite Fourier sums and full-angle integrals

Frequencies are signed integers. The quadratic projection uses the five modes
from -2 through 2. Its Cartesian coefficients are recovered from opposite modes.
-/

noncomputable section

open MeasureTheory AngularHarmonics
open scoped Interval

/-- Frequencies of a quadratic polynomial restricted to the unit circle. -/
def AngularHarmonics.quadraticModes : Finset ℤ := {0, 1, -1, 2, -2}

@[simp] theorem AngularHarmonics.card_quadraticModes : quadraticModes.card = 5 := by decide

@[simp] theorem AngularHarmonics.zero_mem_quadraticModes : 0 ∈ quadraticModes := by decide

namespace Finsupp

variable {E F : Type*} [AddCommGroup E] [Module ℂ E] [AddCommGroup F] [Module ℂ F]

/-- Evaluate the selected modes of a trigonometric polynomial. Use c.support for all modes. -/
def fourierSum (c : ℤ →₀ E) (s : Finset ℤ) (θ : ℝ) : E :=
  ∑ k ∈ s, fourier k (θ : AddCircle (2 * Real.pi)) • c k

theorem fourierSum_mapRange (s : Finset ℤ) (c : ℤ →₀ E) (f : E →ₗ[ℂ] F) (θ : ℝ) :
    (c.mapRange f (map_zero f)).fourierSum s θ = f (c.fourierSum s θ) := by
  simp only [fourierSum, mapRange_apply, map_sum, map_smul]

/-- Cartesian cosine coefficient at positive frequency k. -/
def cosMode (c : ℤ →₀ E) (k : ℤ) : E := c k + c (-k)

/-- Cartesian sine coefficient at positive frequency k. -/
def sinMode (c : ℤ →₀ E) (k : ℤ) : E := Complex.I • (c k - c (-k))

theorem cosMode_mapRange (c : ℤ →₀ E) (f : E →ₗ[ℂ] F) (k : ℤ) :
    (c.mapRange f (map_zero f)).cosMode k = f (c.cosMode k) := by
  simp [cosMode]

theorem sinMode_mapRange (c : ℤ →₀ E) (f : E →ₗ[ℂ] F) (k : ℤ) :
    (c.mapRange f (map_zero f)).sinMode k = f (c.sinMode k) := by
  simp [sinMode]

/-- Convert Cartesian tensor coefficients to the five signed Fourier modes. -/
def ofQuadratic (u : E) (a b : Fin 2 → E) : ℤ →₀ E :=
  single 0 u +
  single 1 ((2 : ℂ)⁻¹ • (a 0 - Complex.I • b 0)) +
  single (-1) ((2 : ℂ)⁻¹ • (a 0 + Complex.I • b 0)) +
  single 2 ((2 : ℂ)⁻¹ • (a 1 - Complex.I • b 1)) +
  single (-2) ((2 : ℂ)⁻¹ • (a 1 + Complex.I • b 1))

variable (u : E) (a b : Fin 2 → E)

@[simp] theorem ofQuadratic_zero : ofQuadratic u a b 0 = u := by
  norm_num [ofQuadratic, single_apply]

@[simp] theorem cosMode_ofQuadratic_1 :
    (ofQuadratic u a b).cosMode 1 = a 0 := by
  norm_num [cosMode, ofQuadratic, single_apply]
  module

@[simp] theorem cosMode_ofQuadratic_2 :
    (ofQuadratic u a b).cosMode 2 = a 1 := by
  norm_num [cosMode, ofQuadratic, single_apply]
  module

@[simp] theorem sinMode_ofQuadratic_1 :
    (ofQuadratic u a b).sinMode 1 = b 0 := by
  norm_num [sinMode, ofQuadratic, single_apply]
  match_scalars <;> ring_nf
  simp [Complex.I_sq]

@[simp] theorem sinMode_ofQuadratic_2 :
    (ofQuadratic u a b).sinMode 2 = b 1 := by
  norm_num [sinMode, ofQuadratic, single_apply]
  match_scalars <;> ring_nf
  simp [Complex.I_sq]

/-- Recover the Cartesian formula used in tensor and Pauli calculations. -/
theorem fourierSum_quadratic (c : ℤ →₀ E) (θ : ℝ) :
    c.fourierSum AngularHarmonics.quadraticModes θ = c 0 + (Real.cos θ : ℂ) • c.cosMode 1 + (Real.sin θ : ℂ) • c.sinMode 1 +
      ((Real.cos θ : ℂ) ^ 2 - (Real.sin θ : ℂ) ^ 2) • c.cosMode 2 +
      ((Real.cos θ : ℂ) * (Real.sin θ : ℂ)) • ((2 : ℂ) • c.sinMode 2) := by
  simp only [fourierSum, quadraticModes, fourier_two_pi_apply, Complex.exp_ofReal_mul_I]
  norm_num [Finset.sum_insert, cosMode, sinMode, Complex.cos_two_mul', Complex.sin_two_mul]
  module

end Finsupp

namespace AngularHarmonics

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]

/-- Orthogonality extracts any selected mode of a finite Fourier sum. -/
theorem integral_fourierSum_mode (c : ℤ → E) (s : Finset ℤ) {k : ℤ} (hk : k ∈ s) :
    (∫ θ in (0 : ℝ)..(2 * Real.pi),
      fourier (-k) (θ : AddCircle (2 * Real.pi)) •
        ∑ j ∈ s, fourier j (θ : AddCircle (2 * Real.pi)) • c j) =
      (2 * Real.pi : ℝ) • c k := by
  letI : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩
  simp only [Finset.smul_sum, smul_smul]
  rw [intervalIntegral.integral_finsetSum]
  · have h (j : ℤ) :
        (∫ θ in (0 : ℝ)..(2 * Real.pi),
          fourier (-k) (θ : AddCircle (2 * Real.pi)) * fourier j (θ : AddCircle (2 * Real.pi))) =
          (2 * Real.pi : ℝ) • ((Pi.single j 1 : ℤ → ℂ) k) := by
      have hc := fourierCoeff_eq_intervalIntegral (T := 2 * Real.pi) (fourier j) k 0
      rw [fourierCoeff_fourier] at hc
      simp only [zero_add, one_div, smul_eq_mul] at hc
      exact (inv_smul_eq_iff₀ Real.two_pi_pos.ne').mp hc.symm
    rw [Finset.sum_eq_single_of_mem k hk]
    · rw [intervalIntegral.integral_smul_const, h, Pi.single_eq_same, smul_assoc, one_smul]
    · intro j _ hj
      rw [intervalIntegral.integral_smul_const, h, Pi.single_eq_of_ne (Ne.symm hj),
        smul_zero, zero_smul]
  · intro j _
    apply Continuous.intervalIntegrable
    simp only [fourier_two_pi_apply]
    fun_prop

end AngularHarmonics

/-- The angular integral is the zero-frequency coefficient times the period. -/
theorem Finsupp.integral_fourierSum {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [CompleteSpace E] (c : ℤ →₀ E) {s : Finset ℤ} (hs : 0 ∈ s) :
    (∫ θ in (0 : ℝ)..(2 * Real.pi), c.fourierSum s θ) = (2 * Real.pi : ℝ) • c 0 := by
  simpa only [Finsupp.fourierSum, neg_zero, fourier_zero, one_smul] using
    AngularHarmonics.integral_fourierSum_mode c s hs

namespace AngularHarmonics

open scoped Matrix

/-- The full-turn average of R A Rᵀ retains the scalar and antisymmetric parts.
The integral is stated entrywise with the full angular measure. -/
theorem integral_rotation_conjugation (A : Matrix (Fin 2) (Fin 2) ℂ) (i j : Fin 2) :
    let R (t : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
      !![Real.cos t, -Real.sin t; Real.sin t, Real.cos t]
    (∫ t in (0 : ℝ)..(2 * Real.pi), (R t * A * (R t)ᵀ) i j) =
      ((2 * Real.pi : ℝ) : ℂ) *
        (((A.trace • (1 : Matrix (Fin 2) (Fin 2) ℂ) + A - Aᵀ) i j) / 2) := by
  intro R
  let f (t : ℝ) := (R t * A * (R t)ᵀ) i j
  let B := A.trace • (1 : Matrix (Fin 2) (Fin 2) ℂ) + A - Aᵀ
  have hp : Function.Periodic f (2 * Real.pi) := by
    intro t
    simp only [f, R, Real.cos_add_two_pi, Real.sin_add_two_pi]
  have hr (u v : Fin 2) : Continuous (fun t => R t u v) := by
    fin_cases u <;> fin_cases v
    · exact Complex.continuous_ofReal.comp Real.continuous_cos
    · exact (Complex.continuous_ofReal.comp Real.continuous_sin).neg
    · exact Complex.continuous_ofReal.comp Real.continuous_sin
    · exact Complex.continuous_ofReal.comp Real.continuous_cos
  have hc : Continuous f := by
    simp only [f, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two]
    fun_prop
  have hpair (t : ℝ) : f t + f (t + Real.pi / 2) = B i j := by
    have h : (Real.sin t : ℂ) ^ 2 + (Real.cos t : ℂ) ^ 2 = 1 := by
      exact_mod_cast Real.sin_sq_add_cos_sq t
    have e : f t + f (t + Real.pi / 2) =
        ((Real.sin t : ℂ) ^ 2 + (Real.cos t : ℂ) ^ 2) * B i j := by
      fin_cases i <;> fin_cases j <;>
        simp only [f, R, Matrix.mul_apply, Fin.sum_univ_two, Matrix.transpose_apply,
          Real.cos_add, Real.sin_add, Real.cos_pi_div_two, Real.sin_pi_div_two] <;>
        simp [B, Matrix.trace_fin_two, -Complex.sin_sq_add_cos_sq] <;> ring
    rw [e, h, one_mul]
  have shift : (∫ t in (0 : ℝ)..(2 * Real.pi), f (t + Real.pi / 2)) =
      ∫ t in (0 : ℝ)..(2 * Real.pi), f t := by
    rw [intervalIntegral.integral_comp_add_right, zero_add, add_comm (2 * Real.pi)]
    simpa only [zero_add] using hp.intervalIntegral_add_eq (Real.pi / 2) 0
  have hc' : Continuous (fun t => f (t + Real.pi / 2)) := hc.comp (continuous_id.add continuous_const)
  have he : (∫ t in (0 : ℝ)..(2 * Real.pi), f t + f (t + Real.pi / 2)) =
      (∫ t in (0 : ℝ)..(2 * Real.pi), f t) +
      (∫ t in (0 : ℝ)..(2 * Real.pi), f (t + Real.pi / 2)) :=
    intervalIntegral.integral_add (hc.intervalIntegrable 0 (2 * Real.pi))
    (hc'.intervalIntegrable 0 (2 * Real.pi))
  simp_rw [hpair, shift] at he
  rw [intervalIntegral.integral_const, sub_zero, Complex.real_smul] at he
  change (∫ t in (0 : ℝ)..(2 * Real.pi), f t) = ((2 * Real.pi : ℝ) : ℂ) * (B i j / 2)
  linear_combination -he / 2

/-- An integrand antisymmetric under reflection about the midpoint of a
full circle has vanishing integral. This is independent of Fourier phases. -/
theorem integral_fullPeriod_eq_zero_of_reflection_neg
    {𝕜 : Type*} [RCLike 𝕜]
    (f : ℝ → 𝕜) (hneg : ∀ θ, f (2 * Real.pi - θ) = -f θ) :
    (∫ θ : ℝ in (0 : ℝ)..(2 * Real.pi), f θ) = 0 := by
  have hsub :
      (∫ θ : ℝ in (0 : ℝ)..(2 * Real.pi), f (2 * Real.pi - θ)) =
        ∫ θ : ℝ in (0 : ℝ)..(2 * Real.pi), f θ := by
    simpa using
      (intervalIntegral.integral_comp_sub_left
        (f := f) (a := (0 : ℝ)) (b := 2 * Real.pi) (2 * Real.pi))
  simp_rw [hneg, intervalIntegral.integral_neg] at hsub
  exact CharZero.neg_eq_self_iff.mp hsub

/-- The normalized quadratic cosine moment. -/
theorem intervalAverage_quadraticCosine (a b c : ℝ) :
    (⨍ θ in (0 : ℝ)..(2 * Real.pi), a + b * Real.cos θ + c * Real.cos θ ^ 2) = a + c / 2 := by
  rw [interval_average_eq_div, sub_zero]
  repeat' rw [intervalIntegral.integral_add
    (by apply Continuous.intervalIntegrable; fun_prop)
    (by apply Continuous.intervalIntegrable; fun_prop)]
  simp [intervalIntegral.integral_const_mul]
  field_simp [ne_of_gt Real.pi_pos]

/-- Mean square of a Cartesian projection on the circle. -/
theorem intervalAverage_mul_cos_sq (a : ℝ) :
    (⨍ θ in (0 : ℝ)..(2 * Real.pi), (a * Real.cos θ) ^ 2) = a ^ 2 / 2 := by
  simpa only [mul_pow, zero_mul, zero_add] using intervalAverage_quadraticCosine 0 0 (a ^ 2)

/-- The first cosine harmonic has zero mean. -/
theorem intervalAverage_affineCosine (a b : ℝ) :
    (⨍ θ in (0 : ℝ)..(2 * Real.pi), a + b * Real.cos θ) = a := by
  simpa only [zero_mul, add_zero, zero_div] using intervalAverage_quadraticCosine a b 0

/-- The normalized mean of a product of two affine cosine harmonics. -/
theorem intervalAverage_mul_affineCosine (a b c d : ℝ) :
    (⨍ θ in (0 : ℝ)..(2 * Real.pi), (a + b * Real.cos θ) * (c + d * Real.cos θ)) =
      a * c + b * d / 2 := by
  have h : (fun θ => (a + b * Real.cos θ) * (c + d * Real.cos θ)) =
      fun θ => a * c + (a * d + b * c) * Real.cos θ + b * d * Real.cos θ ^ 2 := by
    funext θ
    ring
  rw [h, intervalAverage_quadraticCosine]


/-- Each selected Fourier coefficient is bounded by the uniform norm. -/
theorem norm_le_of_fourierSum {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [CompleteSpace E] (c : ℤ →₀ E) (s : Finset ℤ) {M : ℝ}
    (h : ∀ θ, ‖c.fourierSum s θ‖ ≤ M) {k : ℤ} (hk : k ∈ s) : ‖c k‖ ≤ M := by
  have hb := intervalIntegral.norm_integral_le_of_norm_le_const
    (a := (0 : ℝ)) (b := 2 * Real.pi) (C := M)
    (f := fun θ => fourier (-k) (θ : AddCircle (2 * Real.pi)) • c.fourierSum s θ)
    (fun θ _ => by
      rw [norm_smul, fourier_two_pi_apply, Complex.norm_exp_ofReal_mul_I, one_mul]
      exact h θ)
  unfold Finsupp.fourierSum at hb
  rw [integral_fourierSum_mode c s hk, norm_smul, Real.norm_eq_abs, sub_zero,
    abs_of_pos Real.two_pi_pos] at hb
  apply (mul_le_mul_iff_right₀ Real.two_pi_pos).mp
  simpa only [mul_comm M] using hb

/-- The coefficient mass costs at most one uniform bound per frequency. -/
theorem norm_sum_le_of_fourierSum {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [CompleteSpace E] (c : ℤ →₀ E) (s : Finset ℤ) {M : ℝ}
    (h : ∀ θ, ‖c.fourierSum s θ‖ ≤ M) : ∑ k ∈ s, ‖c k‖ ≤ s.card * M := by
  simpa only [Finset.sum_const, nsmul_eq_mul] using
    (Finset.sum_le_sum (s := s) fun k hk => norm_le_of_fourierSum c s h hk)

end AngularHarmonics

end
