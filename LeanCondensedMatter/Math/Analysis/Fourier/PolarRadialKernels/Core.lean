import LeanCondensedMatter.Math.Analysis.Fourier.AngularHarmonics
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.LinearAlgebra.Matrix.DotProduct
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

set_option linter.style.header false

/-!
# Dimensionless polar Fourier kernels: definitions, derivatives and angular reduction

The phase `exp(i z cos θ)` and its natural-order cosine
full-angle kernels. This independent base layer provides elementary values at
the origin and continuity, without a Bessel-function representation, Fourier
momentum measure, or transport assumption.
-/

namespace PolarRadialKernels

open AngularHarmonics

noncomputable section

open MeasureTheory
open scoped Interval ComplexConjugate

/-- Two-dimensional polar point `(ρ cos φ, ρ sin φ)`. -/
def polarPoint2D (radius angle : ℝ) : Fin 2 → ℝ :=
  ![radius * Real.cos angle, radius * Real.sin angle]

@[fun_prop]
theorem continuous_polarPoint2D {X : Type*} [TopologicalSpace X] {r θ : X → ℝ}
    (hr : Continuous r) (hθ : Continuous θ) :
    Continuous (fun x => polarPoint2D (r x) (θ x)) := by
  apply continuous_pi
  intro i
  fin_cases i <;> simp only [polarPoint2D] <;> fun_prop

/-- Negating the radius negates a two-dimensional polar point at fixed angle. -/
theorem neg_polarPoint2D (radius angle : ℝ) :
    -(polarPoint2D radius angle) = polarPoint2D (-radius) angle := by
  funext i
  fin_cases i <;> simp [polarPoint2D]

/-- The Cartesian dot product of polar points depends on the difference of their angles. -/
theorem dotProduct_polarPoint2D (r θ s φ : ℝ) :
    dotProduct (polarPoint2D r θ) (polarPoint2D s φ) =
      r * s * Real.cos (θ - φ) := by
  simp only [polarPoint2D, dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero,
    Matrix.cons_val_one, Real.cos_sub]
  ring

/-- Dimensionless radial phase `exp(i z cos θ)` that appears after aligning the real-space point with
the polar axis. -/
def polarFourierRadialPhase (z θ : ℝ) : ℂ :=
  Complex.exp (Complex.I * (((z * Real.cos θ : ℝ) : ℂ)))

@[fun_prop]
theorem continuous_polarFourierRadialPhase {X : Type*} [TopologicalSpace X] {z θ : X → ℝ}
    (hz : Continuous z) (hθ : Continuous θ) :
    Continuous (fun x => polarFourierRadialPhase (z x) (θ x)) := by
  unfold polarFourierRadialPhase
  fun_prop

/-- Each full-period cosine coefficient integrates a continuous angular function. -/
theorem intervalIntegrable_polarFourierRadialPhase_mul_cos (n : ℕ) (z : ℝ) :
    IntervalIntegrable (fun θ => polarFourierRadialPhase z θ * (Real.cos (n * θ) : ℂ))
      volume 0 (2 * Real.pi) := by
  apply Continuous.intervalIntegrable
  unfold polarFourierRadialPhase
  fun_prop

private theorem intervalIntegrable_firstCosine (z : ℝ) :
    IntervalIntegrable (fun θ => polarFourierRadialPhase z θ * (Real.cos θ : ℂ))
      volume 0 (2 * Real.pi) := by
  simpa using intervalIntegrable_polarFourierRadialPhase_mul_cos 1 z

private theorem intervalIntegrable_secondCosine (z : ℝ) :
    IntervalIntegrable (fun θ => polarFourierRadialPhase z θ *
      ((Real.cos θ : ℂ) ^ 2 - (Real.sin θ : ℂ) ^ 2)) volume 0 (2 * Real.pi) := by
  apply Continuous.intervalIntegrable
  unfold polarFourierRadialPhase
  fun_prop

/-- Full-period cosine coefficient of the plane wave, without angular normalization. -/
noncomputable def polarFourierAngularKernel (n : ℕ) (z : ℝ) : ℂ :=
  have _hi := intervalIntegrable_polarFourierRadialPhase_mul_cos n z
  ∫ θ : ℝ in (0 : ℝ)..(2 * Real.pi),
    polarFourierRadialPhase z θ * (Real.cos (n * θ) : ℂ)

theorem angularKernel_mode_zero :
    polarFourierAngularKernel 0 = fun z =>
      ∫ θ in (0 : ℝ)..(2 * Real.pi), polarFourierRadialPhase z θ := by
  funext z
  simp [polarFourierAngularKernel]

theorem angularKernel_mode_one :
    polarFourierAngularKernel 1 = fun z =>
      ∫ θ in (0 : ℝ)..(2 * Real.pi), polarFourierRadialPhase z θ * (Real.cos θ : ℂ) := by
  funext z
  have _hi := intervalIntegrable_firstCosine z
  simp [polarFourierAngularKernel]

theorem angularKernel_mode_two :
    polarFourierAngularKernel 2 = fun z =>
      ∫ θ in (0 : ℝ)..(2 * Real.pi),
        polarFourierRadialPhase z θ * ((Real.cos θ : ℂ) ^ 2 - (Real.sin θ : ℂ) ^ 2) := by
  funext z
  have _hi := intervalIntegrable_secondCosine z
  simp only [polarFourierAngularKernel, Nat.cast_ofNat, two_mul, Real.cos_add,
    Complex.ofReal_sub, Complex.ofReal_mul, pow_two]

/-- The Fourier phase has unit norm for every real argument. -/
theorem norm_polarFourierRadialPhase (z θ : ℝ) :
    ‖polarFourierRadialPhase z θ‖ = 1 := by
  simp [polarFourierRadialPhase, Complex.norm_exp, Complex.mul_re]

/-- Derivative of the dimensionless radial Fourier phase with respect to the polar angle. -/
theorem polarFourierRadialPhase_hasDerivAt (z θ : ℝ) :
    HasDerivAt (polarFourierRadialPhase z)
      ((-Complex.I * (z : ℂ) * ((Real.sin θ : ℝ) : ℂ)) *
        polarFourierRadialPhase z θ) θ := by
  have harg := ((Real.hasDerivAt_cos θ).const_mul z).ofReal_comp.const_mul Complex.I
  convert (Complex.hasDerivAt_exp _).comp θ harg using 1
  · rfl
  · simp [polarFourierRadialPhase]
    ring

/-- Derivative of the dimensionless Fourier phase with respect to its radial argument. -/
theorem polarFourierRadialPhase_hasDerivAt_radius (z θ : ℝ) :
    HasDerivAt (fun t : ℝ => polarFourierRadialPhase t θ)
      (Complex.I * ((Real.cos θ : ℝ) : ℂ) *
        polarFourierRadialPhase z θ) z := by
  have harg := ((hasDerivAt_id z).mul_const (Real.cos θ)).ofReal_comp.const_mul Complex.I
  convert (Complex.hasDerivAt_exp _).comp z harg using 1
  · rfl
  · simp [polarFourierRadialPhase, mul_comm]

/-- Complex conjugation of the angular Fourier phase reverses its radial argument. -/
theorem polarFourierRadialPhase_conj (z θ : ℝ) :
    conj (polarFourierRadialPhase z θ) =
      polarFourierRadialPhase (-z) θ := by
  unfold polarFourierRadialPhase
  rw [← Complex.exp_conj]
  congr 1
  simp only [map_mul, Complex.conj_I, Complex.conj_ofReal]
  push_cast
  ring

/-- The zeroth radial Fourier kernel is normalized by the full polar angle at the origin. -/
@[simp] theorem polarFourierZerothAngularKernel_zero :
    polarFourierAngularKernel 0 0 = ((2 * Real.pi : ℝ) : ℂ) := by
  simp [angularKernel_mode_zero, polarFourierRadialPhase]

/-- The zeroth full-angle Fourier phase has vanishing first cosine harmonic. -/
@[simp] theorem polarFourierFirstCosineAngularKernel_zero :
    polarFourierAngularKernel 1 0 = 0 := by
  have _hi := intervalIntegrable_firstCosine 0
  simpa [angularKernel_mode_one, polarFourierRadialPhase] using
    (integral_cos_mul_complex (z := (1 : ℂ)) one_ne_zero (0 : ℝ) (2 * Real.pi))

/-- The second-cosine angular Fourier kernel vanishes at zero radial argument. -/
@[simp] theorem polarFourierSecondCosineAngularKernel_zero :
    polarFourierAngularKernel 2 0 = 0 := by
  have _hi := intervalIntegrable_secondCosine 0
  let coefficients : (ℤ →₀ ℂ) :=
    Finsupp.ofQuadratic (0)
      ![0, 1]
      ![0, 0]
  simpa [coefficients, Finsupp.fourierSum_quadratic,
    angularKernel_mode_two, polarFourierRadialPhase,
    smul_eq_mul] using coefficients.integral_fourierSum AngularHarmonics.zero_mem_quadraticModes

@[fun_prop]
theorem continuous_polarFourierAngularKernel (n : ℕ) :
    Continuous (polarFourierAngularKernel n) := by
  unfold polarFourierAngularKernel
  apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
  unfold Function.uncurry polarFourierRadialPhase
  fun_prop

end
end PolarRadialKernels

/-!
## Differentiation of dimensionless polar Fourier kernels

Differentiate the zeroth and first-cosine full-angle kernels by a single
dominated-differentiation lemma for bounded continuous angular weights.
The resulting product rule gives the harmonic-energy derivative. Neither
the special-function representation nor physical momentum normalization
is needed.
-/

namespace PolarRadialKernels

noncomputable section

open MeasureTheory
open scoped Interval

/-- Differentiate a polar Fourier angular integral with any continuous weight bounded by one.
The common domination estimate also covers higher bounded angular harmonics. -/
private theorem polarFourierWeightedAngularKernel_hasDerivAt
    (weight : ℝ → ℂ) (hweight : Continuous weight)
    (hbound : ∀ θ : ℝ, ‖weight θ‖ ≤ 1) (z : ℝ) :
    HasDerivAt
      (fun x : ℝ => ∫ θ in (0 : ℝ)..(2 * Real.pi),
        polarFourierRadialPhase x θ * weight θ)
      (∫ θ in (0 : ℝ)..(2 * Real.pi),
        (Complex.I * ((Real.cos θ : ℝ) : ℂ) *
          polarFourierRadialPhase z θ) * weight θ) z := by
  let derivative : ℝ → ℝ → ℂ := fun x θ =>
    (Complex.I * ((Real.cos θ : ℝ) : ℂ) *
      polarFourierRadialPhase x θ) * weight θ
  have hdiff (x θ : ℝ) :
      HasDerivAt (fun t : ℝ => polarFourierRadialPhase t θ * weight θ)
        (derivative x θ) x :=
    (polarFourierRadialPhase_hasDerivAt_radius x θ).mul_const (weight θ)
  have hcos : Continuous (fun θ : ℝ => ((Real.cos θ : ℝ) : ℂ)) := by
    fun_prop
  have hphase (x : ℝ) : Continuous (polarFourierRadialPhase x) := by
    unfold polarFourierRadialPhase
    fun_prop
  have hcont (x : ℝ) : Continuous (fun θ : ℝ =>
      polarFourierRadialPhase x θ * weight θ) :=
    (hphase x).mul hweight
  have hcont' (x : ℝ) : Continuous (derivative x) :=
    (((continuous_const.mul hcos).mul (hphase x)).mul hweight)
  have hderivBound (x θ : ℝ) : ‖derivative x θ‖ ≤ (1 : ℝ) := by
    have hnorm : ‖derivative x θ‖ = |Real.cos θ| * ‖weight θ‖ := by
      simp only [derivative, norm_mul, Complex.norm_I, Complex.norm_real,
        Real.norm_eq_abs, norm_polarFourierRadialPhase, one_mul, mul_one]
    rw [hnorm]
    calc
      |Real.cos θ| * ‖weight θ‖ ≤ 1 * ‖weight θ‖ :=
        mul_le_mul_of_nonneg_right (Real.abs_cos_le_one θ) (norm_nonneg _)
      _ = ‖weight θ‖ := one_mul _
      _ ≤ 1 := hbound θ
  exact (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun x θ => polarFourierRadialPhase x θ * weight θ)
    (F' := derivative)
    (bound := fun _θ : ℝ => (1 : ℝ))
    (s := Set.univ) (x₀ := z) (a := (0 : ℝ)) (b := 2 * Real.pi)
    Filter.univ_mem
    (Filter.Eventually.of_forall fun x => (hcont x).aestronglyMeasurable)
    ((hcont z).intervalIntegrable _ _)
    ((hcont' z).aestronglyMeasurable)
    (Filter.Eventually.of_forall fun θ _ x _ => hderivBound x θ)
    (intervalIntegrable_const)
    (Filter.Eventually.of_forall fun θ _ x _ => hdiff x θ)).2

/-- The first nonzero-argument differential relation of the radial Fourier
harmonics: the derivative of the zeroth angular kernel is `i` times the
first-cosine kernel.

Unlike an origin-only normalization, this holds for every real Fourier
argument. Together with the J₀ Bessel bridge and the hypergeometric-series
derivative, it yields the first-harmonic Bessel identity. -/
theorem polarFourierZerothAngularKernel_hasDerivAt (z : ℝ) :
    HasDerivAt (polarFourierAngularKernel 0)
      (Complex.I * polarFourierAngularKernel 1 z) z := by
  have _hi (x : ℝ) : IntervalIntegrable (fun θ => polarFourierRadialPhase x θ * (1 : ℂ))
      volume 0 (2 * Real.pi) := by
    simpa using intervalIntegrable_polarFourierRadialPhase_mul_cos 0 x
  have _hd : IntervalIntegrable (fun θ => Complex.I * (Real.cos θ : ℂ) *
      polarFourierRadialPhase z θ * 1) volume 0 (2 * Real.pi) := by
    apply Continuous.intervalIntegrable
    fun_prop
  have h := polarFourierWeightedAngularKernel_hasDerivAt
    (fun _ : ℝ => (1 : ℂ)) continuous_const (by intro θ; simp) z
  have hrew :
      (∫ θ in (0 : ℝ)..(2 * Real.pi),
        (Complex.I * ((Real.cos θ : ℝ) : ℂ) *
          polarFourierRadialPhase z θ) * (1 : ℂ)) =
        Complex.I * polarFourierAngularKernel 1 z := by
    rw [angularKernel_mode_one]
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro θ _
    ring
  rw [hrew] at h
  rw [angularKernel_mode_zero]
  simpa only [mul_one] using h

/-- Differentiating the first polar Fourier harmonic produces precisely the
isotropic plus second-harmonic channels. This is an all-real-argument
differential identity, not an origin-only or asymptotic statement. -/
theorem polarFourierFirstCosineAngularKernel_hasDerivAt (z : ℝ) :
    HasDerivAt (polarFourierAngularKernel 1)
      ((Complex.I / 2) *
        (polarFourierAngularKernel 0 z +
          polarFourierAngularKernel 2 z)) z := by
  have _hi := intervalIntegrable_firstCosine
  have _hi₂ := intervalIntegrable_secondCosine z
  have h := polarFourierWeightedAngularKernel_hasDerivAt
    (fun θ : ℝ => ((Real.cos θ : ℝ) : ℂ))
    (by fun_prop)
    (by
      intro θ
      simpa only [Complex.norm_real, Real.norm_eq_abs] using Real.abs_cos_le_one θ)
    z
  have hrew :
      (∫ θ in (0 : ℝ)..(2 * Real.pi),
        (Complex.I * ((Real.cos θ : ℝ) : ℂ) *
          polarFourierRadialPhase z θ) * ((Real.cos θ : ℝ) : ℂ)) =
        (Complex.I / 2) *
          (polarFourierAngularKernel 0 z +
            polarFourierAngularKernel 2 z) := by
    calc
      _ = (Complex.I / 2) * (∫ θ in (0 : ℝ)..(2 * Real.pi),
          polarFourierRadialPhase z θ +
            polarFourierRadialPhase z θ *
              (((Real.cos θ : ℝ) : ℂ) ^ 2 -
                ((Real.sin θ : ℝ) : ℂ) ^ 2)) := by
        rw [← intervalIntegral.integral_const_mul]
        apply intervalIntegral.integral_congr
        intro θ _
        have hs : (((Real.sin θ : ℝ) : ℂ) ^ 2) +
            (((Real.cos θ : ℝ) : ℂ) ^ 2) = 1 := by
          exact_mod_cast Real.sin_sq_add_cos_sq θ
        linear_combination (Complex.I / 2 * polarFourierRadialPhase z θ) * hs
      _ = _ := by
        rw [intervalIntegral.integral_add]
        · rw [angularKernel_mode_zero, angularKernel_mode_two]
        · apply Continuous.intervalIntegrable
          unfold polarFourierRadialPhase
          fun_prop
        · apply Continuous.intervalIntegrable
          unfold polarFourierRadialPhase
          fun_prop
  rw [hrew] at h
  rw [angularKernel_mode_one]
  exact h

/-- A finite-radius conservation-law primitive for the first two radial Fourier
harmonics. Its derivative involves the same K0-minus-K2 channel that occurs in
the Gaussian-crossed current moments; the identity is valid including z = 0. -/
theorem polarFourierHarmonicEnergy_hasDerivAt (z : ℝ) :
    HasDerivAt
      (fun t : ℝ =>
        polarFourierAngularKernel 0 t ^ 2 -
          polarFourierAngularKernel 1 t ^ 2)
      (Complex.I * polarFourierAngularKernel 1 z *
        (polarFourierAngularKernel 0 z -
          polarFourierAngularKernel 2 z)) z := by
  have h0 := (polarFourierZerothAngularKernel_hasDerivAt z).pow 2
  have h1 := (polarFourierFirstCosineAngularKernel_hasDerivAt z).pow 2
  convert h0.sub h1 using 1
  ring

end
end PolarRadialKernels

/-!
## Polar Fourier angular harmonic reductions

Reduction of arbitrary finite sums of signed angular harmonics against the
radial Fourier phase, together with reflection cancellations and arbitrary
polar-angle shifts. This layer depends only on the core kernels and
model-independent harmonic coefficients.
-/

namespace PolarRadialKernels
open AngularHarmonics

noncomputable section

open MeasureTheory
open scoped Interval ComplexConjugate

private theorem intervalIntegrable_phase_mul_fourier (k : ℤ) (z : ℝ) :
    IntervalIntegrable (fun θ => polarFourierRadialPhase z θ *
      fourier k (θ : AddCircle (2 * Real.pi))) volume 0 (2 * Real.pi) := by
  apply Continuous.intervalIntegrable
  simp only [polarFourierRadialPhase, fourier_two_pi_apply]
  fun_prop

/-- Reflection cancels the sine part of a signed Fourier character. -/
theorem integral_polarFourierRadialPhase_fourier (k : ℤ) (z : ℝ) :
    (∫ θ in (0 : ℝ)..(2 * Real.pi),
      polarFourierRadialPhase z θ * fourier k (θ : AddCircle (2 * Real.pi))) =
      polarFourierAngularKernel k.natAbs z := by
  have _hi := intervalIntegrable_phase_mul_fourier k z
  have hsin : IntervalIntegrable (fun θ => polarFourierRadialPhase z θ *
      ((Real.sin (k * θ) : ℂ) * Complex.I)) volume 0 (2 * Real.pi) := by
    apply Continuous.intervalIntegrable
    fun_prop
  have hs : (∫ θ in (0 : ℝ)..(2 * Real.pi),
      polarFourierRadialPhase z θ * ((Real.sin (k * θ) : ℂ) * Complex.I)) = 0 := by
    apply integral_fullPeriod_eq_zero_of_reflection_neg _ hsin
    intro θ
    rw [show (k : ℝ) * (2 * Real.pi - θ) = -(k * θ) + k * (2 * Real.pi) by ring,
      Real.sin_add_int_mul_two_pi, Real.sin_neg]
    simp [polarFourierRadialPhase, Real.cos_two_pi_sub]
  have hc (θ : ℝ) : Real.cos (k * θ) = Real.cos (k.natAbs * θ) := by
    rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs]
    rcases le_total (0 : ℝ) k with h | h
    · rw [abs_of_nonneg h]
    · rw [abs_of_nonpos h, neg_mul, Real.cos_neg]
  have hcos := intervalIntegrable_polarFourierRadialPhase_mul_cos k.natAbs z
  have _hsum := hcos.add hsin
  unfold polarFourierAngularKernel
  conv_rhs => rw [← add_zero (∫ θ in (0 : ℝ)..(2 * Real.pi), _), ← hs,
    ← intervalIntegral.integral_add hcos hsin]
  apply intervalIntegral.integral_congr
  intro θ _
  simp only [fourier_two_pi_apply, Complex.exp_ofReal_mul_I, mul_add, hc]

/-- The radial Fourier multiplier on an arbitrary finite frequency set. -/
noncomputable def polarFourierSum (s : Finset ℤ) (c : ℤ →₀ ℂ) (z angle : ℝ) : ℂ :=
  ∑ k ∈ s, polarFourierAngularKernel k.natAbs z *
    (fourier k (angle : AddCircle (2 * Real.pi)) * c k)

/-- Translation by the observation angle multiplies each character by its phase. -/
theorem integral_polarFourierRadialPhase_fourierSum
    (s : Finset ℤ) (c : ℤ →₀ ℂ) (z angle : ℝ) :
    (∫ θ in (0 : ℝ)..(2 * Real.pi),
      polarFourierRadialPhase z (θ - angle) * c.fourierSum s θ) =
      polarFourierSum s c z angle := by
  have _hi : IntervalIntegrable (fun θ => polarFourierRadialPhase z (θ - angle) *
      c.fourierSum s θ) volume 0 (2 * Real.pi) := by
    apply Continuous.intervalIntegrable
    simp only [polarFourierRadialPhase, Finsupp.fourierSum, fourier_two_pi_apply]
    fun_prop
  let f (θ : ℝ) := polarFourierRadialPhase z θ * c.fourierSum s (θ + angle)
  have hf : Function.Periodic f (2 * Real.pi) := by
    intro θ
    simp only [f, polarFourierRadialPhase, Real.cos_add_two_pi]
    simp [Finsupp.fourierSum]
  calc
    _ = ∫ θ in (0 : ℝ)..(2 * Real.pi), f (θ - angle) := by simp [f]
    _ = ∫ θ in (0 : ℝ)..(2 * Real.pi), f θ := by
      rw [intervalIntegral.integral_comp_sub_right]
      simpa [sub_eq_add_neg, add_comm, add_left_comm, add_assoc] using
        hf.intervalIntegral_add_eq (-angle) 0
    _ = _ := by
      have hi (k : ℤ) (_ : k ∈ s) : IntervalIntegrable (fun θ =>
          polarFourierRadialPhase z θ * (fourier k ((θ + angle : ℝ) : AddCircle (2 * Real.pi)) * c k))
          volume 0 (2 * Real.pi) := by
        apply Continuous.intervalIntegrable
        simp only [polarFourierRadialPhase, fourier_two_pi_apply]
        fun_prop
      have _hsum : IntervalIntegrable (fun θ => ∑ k ∈ s, polarFourierRadialPhase z θ *
          (fourier k ((θ + angle : ℝ) : AddCircle (2 * Real.pi)) * c k)) volume 0 (2 * Real.pi) := by
        convert IntervalIntegrable.sum s hi using 1
        funext θ
        rw [Finset.sum_apply]
      simp only [f, Finsupp.fourierSum, smul_eq_mul, Finset.mul_sum, polarFourierSum]
      rw [intervalIntegral.integral_finsetSum hi]
      apply Finset.sum_congr rfl
      intro k _
      have _hshift := (intervalIntegrable_phase_mul_fourier k z).mul_const
        (fourier k (angle : AddCircle (2 * Real.pi)) * c k)
      rw [← integral_polarFourierRadialPhase_fourier, ← intervalIntegral.integral_mul_const]
      apply intervalIntegral.integral_congr
      intro θ _
      simp only [AddCircle.coe_add, fourier_apply, smul_add, AddCircle.toCircle_add,
        Circle.coe_mul, mul_assoc]

/-- Cartesian form of the multiplier for quadratic data. -/
theorem polarFourierSum_quadratic (coefficients : ℤ →₀ ℂ) (z angle : ℝ) :
    polarFourierSum quadraticModes coefficients z angle =
      polarFourierAngularKernel 0 z * coefficients 0 +
        polarFourierAngularKernel 1 z * ((Real.cos angle : ℂ) * coefficients.cosMode 1 +
          (Real.sin angle : ℂ) * coefficients.sinMode 1) +
        polarFourierAngularKernel 2 z *
          (((Real.cos angle : ℂ) ^ 2 - (Real.sin angle : ℂ) ^ 2) * coefficients.cosMode 2 +
            ((Real.cos angle : ℂ) * (Real.sin angle : ℂ)) * (2 * coefficients.sinMode 2)) := by
  simp only [polarFourierSum, quadraticModes, Finsupp.cosMode, Finsupp.sinMode,
    fourier_two_pi_apply, Complex.exp_ofReal_mul_I]
  norm_num [Finset.sum_insert, Complex.cos_two_mul', Complex.sin_two_mul]
  ring

/-- Integrating the derivative of sin((n+1)θ) times the phase gives the
three-term recurrence without dividing by the radial argument. -/
theorem polarFourierAngularKernel_recurrence (n : ℕ) (z : ℝ) :
    2 * ((n + 1 : ℕ) : ℂ) * polarFourierAngularKernel (n + 1) z =
      Complex.I * (z : ℂ) * (polarFourierAngularKernel n z -
        polarFourierAngularKernel (n + 2) z) := by
  let m : ℝ := ↑(n + 1 : ℕ)
  let f (θ : ℝ) : ℂ := Real.sin (m * θ)
  let g (θ : ℝ) : ℂ := (Real.cos (m * θ) : ℂ) * (m : ℂ)
  let P := polarFourierRadialPhase z
  let Q (θ : ℝ) := (-Complex.I * (z : ℂ) * (Real.sin θ : ℂ)) * P θ
  have hf (θ : ℝ) : HasDerivAt f (g θ) θ := by
    simpa [f, g] using (((hasDerivAt_id' θ).const_mul m).sin).ofReal_comp
  have hderiv : IntervalIntegrable (fun θ => g θ * P θ + f θ * Q θ)
      volume 0 (2 * Real.pi) := by
    apply Continuous.intervalIntegrable
    unfold g f Q P polarFourierRadialPhase
    fun_prop
  have _hscaled := hderiv.const_mul (2 : ℂ)
  have h := intervalIntegral.integral_deriv_mul_eq_sub
    (a := (0 : ℝ)) (b := 2 * Real.pi) (u := f) (v := P) (u' := g) (v' := Q)
    (fun θ _ => hf θ) (fun θ _ => polarFourierRadialPhase_hasDerivAt z θ)
    (by apply Continuous.intervalIntegrable; unfold g; fun_prop)
    (by apply Continuous.intervalIntegrable; unfold Q P polarFourierRadialPhase; fun_prop)
  have he : f (2 * Real.pi) = 0 := by
    have heq : m * (2 * Real.pi) = ((2 * (n + 1) : ℕ) : ℝ) * Real.pi := by
      unfold m
      push_cast
      ring
    simp only [f, heq, Real.sin_nat_mul_pi, Complex.ofReal_zero]
  rw [he, show f 0 = 0 by simp [f], zero_mul, zero_mul, sub_zero] at h
  have hi (k : ℕ) : IntervalIntegrable
      (fun θ : ℝ => P θ * (Real.cos (k * θ) : ℂ)) volume 0 (2 * Real.pi) := by
    apply Continuous.intervalIntegrable
    unfold P polarFourierRadialPhase
    fun_prop
  apply sub_eq_zero.mp
  conv_rhs => rw [← mul_zero (2 : ℂ), ← h]
  unfold polarFourierAngularKernel
  rw [← intervalIntegral.integral_sub (hi n) (hi (n + 2)),
    ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_sub ((hi (n + 1)).const_mul _)
      (((hi n).sub (hi (n + 2))).const_mul _), ← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro θ _
  have h₀ : (n : ℝ) * θ = m * θ - θ := by unfold m; push_cast; ring
  have h₂ : ((n + 2 : ℕ) : ℝ) * θ = m * θ + θ := by unfold m; push_cast; ring
  dsimp only [g, f, Q, P]
  rw [h₀, h₂, Real.cos_sub, Real.cos_add]
  unfold m
  push_cast
  ring

/-- The first harmonic recurrence in the normalization used by radial integration. -/
theorem polarFourierFirstCosineAngularKernel_two_mul_eq_zeroth_sub_second (z : ℝ) :
    2 * polarFourierAngularKernel 1 z =
      Complex.I * (z : ℂ) * (polarFourierAngularKernel 0 z - polarFourierAngularKernel 2 z) := by
  simpa using polarFourierAngularKernel_recurrence 0 z

end
end PolarRadialKernels
