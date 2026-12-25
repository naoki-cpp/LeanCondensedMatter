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

namespace Finsupp

variable {E F : Type*} [AddCommGroup E] [Module ℂ E] [AddCommGroup F] [Module ℂ F]

/-- Synthesis on a frequency set. Taking s = c.support gives the full polynomial. -/
def fourierSum (c : ℤ →₀ E) (s : Finset ℤ) (θ : ℝ) : E :=
  ∑ k ∈ s, fourier k (θ : AddCircle (2 * Real.pi)) • c k

/-- Projection onto frequencies of absolute value at most two. -/
def fourier₂ (c : ℤ →₀ E) : ℝ → E := c.fourierSum {0, 1, -1, 2, -2}

/-- Translation multiplies the kth coefficient by its character. -/
def phaseShift (c : ℤ →₀ E) (a : ℝ) : ℤ →₀ E :=
  onFinset c.support (fun k => fourier k (a : AddCircle (2 * Real.pi)) • c k)
    (fun k hk => mem_support_iff.mpr fun h => hk (by simp [h]))

theorem fourierSum_add (c : ℤ →₀ E) (s : Finset ℤ) (θ a : ℝ) :
    c.fourierSum s (θ + a) = (c.phaseShift a).fourierSum s θ := by
  simp only [fourierSum, phaseShift, onFinset_apply, fourier_two_pi_apply,
    mul_add, Complex.ofReal_add, add_mul, Complex.exp_add, smul_smul]

theorem fourierSum_mapRange (c : ℤ →₀ E) (f : E →ₗ[ℂ] F) (s : Finset ℤ) (θ : ℝ) :
    (c.mapRange f (map_zero f)).fourierSum s θ = f (c.fourierSum s θ) := by
  simp only [fourierSum, mapRange_apply, map_sum, map_smul]

theorem fourier₂_mapRange (c : ℤ →₀ E) (f : E →ₗ[ℂ] F) (θ : ℝ) :
    (c.mapRange f (map_zero f)).fourier₂ θ = f (c.fourier₂ θ) :=
  c.fourierSum_mapRange f _ θ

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
theorem fourier₂_eq (c : ℤ →₀ E) (θ : ℝ) :
    c.fourier₂ θ = c 0 + (Real.cos θ : ℂ) • c.cosMode 1 + (Real.sin θ : ℂ) • c.sinMode 1 +
      ((Real.cos θ : ℂ) ^ 2 - (Real.sin θ : ℂ) ^ 2) • c.cosMode 2 +
      ((Real.cos θ : ℂ) * (Real.sin θ : ℂ)) • ((2 : ℂ) • c.sinMode 2) := by
  simp only [fourier₂, fourierSum, fourier_two_pi_apply, Complex.exp_ofReal_mul_I]
  norm_num [Finset.sum_insert, cosMode, sinMode, Complex.cos_two_mul', Complex.sin_two_mul]
  module

end Finsupp

namespace Finsupp

local instance : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]

/-- Orthogonality extracts the constant mode from any finite set containing zero. -/
theorem integral_fourierSum (c : ℤ →₀ E) (s : Finset ℤ) (hs : 0 ∈ s) :
    (∫ θ : ℝ in (0 : ℝ)..(2 * Real.pi), c.fourierSum s θ) = (2 * Real.pi : ℝ) • c 0 := by
  unfold fourierSum
  rw [intervalIntegral.integral_finsetSum]
  · rw [Finset.sum_eq_single_of_mem 0 hs]
    · simp
    · intro k _ hk
      have h := fourierCoeff_eq_intervalIntegral (T := 2 * Real.pi) (fourier k) 0 0
      rw [fourierCoeff_fourier, Pi.single_eq_of_ne (Ne.symm hk)] at h
      simp only [zero_add, neg_zero, fourier_zero, one_smul, one_div] at h
      have hz := (smul_eq_zero.mp h.symm).resolve_left (inv_ne_zero Real.two_pi_pos.ne')
      rw [intervalIntegral.integral_smul_const, hz, zero_smul]
  · intro k _
    apply Continuous.intervalIntegrable
    simp only [fourier_two_pi_apply]
    fun_prop

theorem integral_fourier₂ (c : ℤ →₀ E) :
    (∫ θ : ℝ in (0 : ℝ)..(2 * Real.pi), c.fourier₂ θ) = (2 * Real.pi : ℝ) • c 0 :=
  c.integral_fourierSum {0, 1, -1, 2, -2} (by simp)

end Finsupp

namespace AngularHarmonics

/-- Bilinear angular projection for the Cartesian `xy` response under a planar
rotation. The constant angular coefficient is the antisymmetric part of the
radial rank-two trace tensor, not its `xy` entry alone. -/
def rotatedTensorXY
    (tensor : Fin 2 → Fin 2 → ℂ) : (ℤ →₀ ℂ) :=
  Finsupp.ofQuadratic ((tensor 0 1 - tensor 1 0) / 2)
      ![0, (tensor 0 1 + tensor 1 0) / 2]
      ![0, (tensor 0 0 - tensor 1 1) / 2]

/-- A rotated `xy` rank-two tensor contains only the constant and second
angular harmonics. Its angular average projects onto the antisymmetric
`xy-yx` sector. -/
theorem eval_rotatedTensorXY
    (tensor : Fin 2 → Fin 2 → ℂ) (angle : ℝ) :
    (rotatedTensorXY tensor).fourier₂ angle =
      (((Real.cos angle : ℝ) : ℂ) ^ 2) * tensor 0 1 -
        (((Real.sin angle : ℝ) : ℂ) ^ 2) * tensor 1 0 +
        (((Real.cos angle : ℝ) : ℂ) * ((Real.sin angle : ℝ) : ℂ)) *
          (tensor 0 0 - tensor 1 1) := by
  have htrig :
      (((Real.sin angle : ℝ) : ℂ) ^ 2) +
        (((Real.cos angle : ℝ) : ℂ) ^ 2) = 1 := by
    exact_mod_cast Real.sin_sq_add_cos_sq angle
  simp only [rotatedTensorXY, Matrix.cons_val_zero, Matrix.cons_val_one,
    Finsupp.fourier₂_eq, Finsupp.ofQuadratic_zero, Finsupp.cosMode_ofQuadratic_1,
    Finsupp.sinMode_ofQuadratic_1, Finsupp.cosMode_ofQuadratic_2, Finsupp.sinMode_ofQuadratic_2,
    smul_eq_mul, mul_zero,
    add_zero]
  linear_combination -((tensor 0 1 - tensor 1 0) / 2) * htrig

/-- Full angular projection inside an arbitrary weighted radial interval integral.
Only the constant harmonic survives, with no assumptions on the radial weight or
coefficients beyond those used by ordinary interval integration. -/
theorem intervalIntegral_weighted_fourierSum (s : Finset ℤ) (hs : 0 ∈ s)
    (a b : ℝ) (weight : ℝ → ℂ)
    (coefficients : ℝ → (ℤ →₀ ℂ)) :
    (∫ radius in a..b,
        ∫ angle in (0 : ℝ)..(2 * Real.pi),
          weight radius * (coefficients radius).fourierSum s angle) =
      (((2 * Real.pi : ℝ) : ℂ)) *
        ∫ radius in a..b, weight radius * (coefficients radius) 0 := by
  calc
    _ = ∫ radius in a..b,
          (((2 * Real.pi : ℝ) : ℂ)) *
            (weight radius * (coefficients radius) 0) := by
      apply intervalIntegral.integral_congr
      intro radius _
      dsimp only
      rw [intervalIntegral.integral_const_mul, (coefficients radius).integral_fourierSum s hs]
      simp; ring
    _ = _ := by rw [intervalIntegral.integral_const_mul]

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


/-- A uniform bound controls the coefficients in the Cartesian expansion.
The factor two converts the second sine mode to its Cartesian coefficient. -/
theorem norm_sum_le_of_fourier₂ (c : (ℤ →₀ ℂ))
    (M : ℝ) (h : ∀ θ, ‖c.fourier₂ θ‖ ≤ M) :
    ‖c 0‖ + ‖c.cosMode 1‖ + ‖c.sinMode 1‖ +
      2 * ‖c.cosMode 2‖ + ‖(2 * c.sinMode 2)‖ ≤ 9 * M := by
  let a := c.fourier₂ 0
  let b := c.fourier₂ Real.pi
  let d := c.fourier₂ (Real.pi/2)
  let e := c.fourier₂ (-(Real.pi/2))
  have hax : a = c 0 + c.cosMode 1 + c.cosMode 2 := by simp [a, Finsupp.fourier₂_eq]
  have hbx : b = c 0 - c.cosMode 1 + c.cosMode 2 := by simp [b, Finsupp.fourier₂_eq, sub_eq_add_neg]
  have hdy : d = c 0 + c.sinMode 1 - c.cosMode 2 := by simp [d, Finsupp.fourier₂_eq, sub_eq_add_neg]
  have hey : e = c 0 - c.sinMode 1 - c.cosMode 2 := by simp [e, Finsupp.fourier₂_eq, sub_eq_add_neg]
  have h2 (u v w : ℂ) (hu : ‖u‖ ≤ M) (hv : ‖v‖ ≤ M) (hw : 2 * w = u - v) : ‖w‖ ≤ M := by
    have hn := (congrArg norm hw).le.trans ((norm_sub_le u v).trans (add_le_add hu hv))
    rw [norm_mul, Complex.norm_ofNat] at hn
    linarith
  have h4 (w : ℂ) (hw : 4 * w = a+b+d+e ∨ 4 * w = (a+b)-(d+e)) : ‖w‖ ≤ M := by
    have hab := (norm_add_le a b).trans (add_le_add (h 0) (h Real.pi))
    have hde := (norm_add_le d e).trans (add_le_add (h _) (h _))
    have hn : ‖4*w‖ ≤ (M+M)+(M+M) := by
      rcases hw with hp | hm
      · rw [hp, add_assoc (a+b)]
        exact (norm_add_le _ _).trans (add_le_add hab hde)
      · rw [hm]
        exact (norm_sub_le _ _).trans (add_le_add hab hde)
    rw [norm_mul, Complex.norm_ofNat] at hn
    linarith
  have hx := h2 a b (c.cosMode 1) (h _) (h _) (by rw [hax,hbx]; ring)
  have hy := h2 d e (c.sinMode 1) (h _) (h _) (by rw [hdy,hey]; ring)
  have hc := h4 (c 0) (Or.inl (by rw [hax,hbx,hdy,hey]; ring))
  have hz := h4 (c.cosMode 2) (Or.inr (by rw [hax,hbx,hdy,hey]; ring))
  let t := Real.pi/4
  have hsum : (2 * c.sinMode 2) = c.fourier₂ t + c.fourier₂ (t+Real.pi) - 2*c 0 := by
    have hs : (((Real.sin t : ℝ) : ℂ) ^ 2) = (1/2 : ℂ) := by
      have hv : Real.sin t ^ 2 = 1/2 := by
        rw [show Real.sin t = Real.sqrt 2 / 2 from Real.sin_pi_div_four]
        nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
      rw [← Complex.ofReal_pow, hv]
      norm_num
    have hcs : Real.cos t = Real.sin t := by simp [t, Real.sin_pi_div_four, Real.cos_pi_div_four]
    simp only [Finsupp.fourier₂_eq, Real.sin_add_pi, Real.cos_add_pi, hcs, Complex.ofReal_neg, smul_eq_mul]
    linear_combination -(2 * (2 * c.sinMode 2)) * hs
  have hm : ‖(2 * c.sinMode 2)‖ ≤ 4*M := by
    rw [hsum]
    have hn := (norm_sub_le (c.fourier₂ t + c.fourier₂ (t+Real.pi)) (2*c 0)).trans
      (add_le_add (norm_add_le _ _) (le_refl _))
    rw [norm_mul, Complex.norm_ofNat] at hn
    linarith [h t,h (t + Real.pi)]
  linarith


end AngularHarmonics

end
