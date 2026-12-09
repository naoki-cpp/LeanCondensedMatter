import LeanCondensedMatter.Math.Analysis.Fourier.AngularHarmonics
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.LinearAlgebra.Matrix.DotProduct
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

set_option linter.style.header false

/-!
# Dimensionless polar Fourier kernels: definitions, derivatives and angular reduction

The phase `exp(i z cos θ)` and the zeroth, first-cosine, and second-cosine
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

/-- Zeroth full-angle radial Fourier kernel, identified with `2π J₀(z)` by
`polarFourierZerothAngularKernel_eq_besselJ`. -/
noncomputable def polarFourierZerothAngularKernel (z : ℝ) : ℂ :=
  ∫ θ : ℝ in (0 : ℝ)..(2 * Real.pi), polarFourierRadialPhase z θ

/-- First cosine full-angle radial Fourier kernel, identified with `2π i J₁(z)`
by `polarFourierFirstCosineAngularKernel_eq_besselJ`. -/
noncomputable def polarFourierFirstCosineAngularKernel (z : ℝ) : ℂ :=
  ∫ θ : ℝ in (0 : ℝ)..(2 * Real.pi),
    polarFourierRadialPhase z θ * ((Real.cos θ : ℝ) : ℂ)

/-- Second cosine full-angle radial Fourier kernel, written as the `cos(2θ)`
polynomial for quadratic angular products and identified with `-2π J₂(z)`
by `polarFourierSecondCosineAngularKernel_eq_besselJ`. -/
noncomputable def polarFourierSecondCosineAngularKernel (z : ℝ) : ℂ :=
  ∫ θ : ℝ in (0 : ℝ)..(2 * Real.pi),
    polarFourierRadialPhase z θ *
      ((((Real.cos θ : ℝ) : ℂ) ^ 2) - (((Real.sin θ : ℝ) : ℂ) ^ 2))

/-- The Fourier phase has unit norm for every real argument. -/
theorem norm_polarFourierRadialPhase (z θ : ℝ) :
    ‖polarFourierRadialPhase z θ‖ = 1 := by
  simp [polarFourierRadialPhase, Complex.norm_exp, Complex.mul_re]

/-- Derivative of the dimensionless radial Fourier phase with respect to the polar angle. -/
theorem polarFourierRadialPhase_hasDerivAt (z θ : ℝ) :
    HasDerivAt (polarFourierRadialPhase z)
      ((-Complex.I * (z : ℂ) * ((Real.sin θ : ℝ) : ℂ)) *
        polarFourierRadialPhase z θ) θ := by
  have hcos : HasDerivAt (fun t : ℝ => ((z * Real.cos t : ℝ) : ℂ))
      ((-z * Real.sin θ : ℝ) : ℂ) θ := by
    simpa using ((Real.hasDerivAt_cos θ).const_mul z).ofReal_comp
  have harg : HasDerivAt
      (fun t : ℝ => Complex.I * ((z * Real.cos t : ℝ) : ℂ))
      (Complex.I * ((-z * Real.sin θ : ℝ) : ℂ)) θ :=
    hcos.const_mul Complex.I
  have hphase := (Complex.hasDerivAt_exp _).comp θ harg
  convert hphase using 1
  · rfl
  · simp [polarFourierRadialPhase]
    ring

/-- Derivative of the dimensionless Fourier phase with respect to its radial argument. -/
theorem polarFourierRadialPhase_hasDerivAt_radius (z θ : ℝ) :
    HasDerivAt (fun t : ℝ => polarFourierRadialPhase t θ)
      (Complex.I * ((Real.cos θ : ℝ) : ℂ) *
        polarFourierRadialPhase z θ) z := by
  have hmul : HasDerivAt (fun t : ℝ => t * Real.cos θ)
      (Real.cos θ) z := by
    simpa using (hasDerivAt_id z).mul_const (Real.cos θ)
  have harg : HasDerivAt
      (fun t : ℝ => Complex.I * ((t * Real.cos θ : ℝ) : ℂ))
      (Complex.I * ((Real.cos θ : ℝ) : ℂ)) z :=
    hmul.ofReal_comp |>.const_mul Complex.I
  have hphase := (Complex.hasDerivAt_exp _).comp z harg
  convert hphase using 1
  · rfl
  · dsimp [polarFourierRadialPhase]
    ring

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
    polarFourierZerothAngularKernel 0 = ((2 * Real.pi : ℝ) : ℂ) := by
  simp [polarFourierZerothAngularKernel, polarFourierRadialPhase]

/-- The zeroth full-angle Fourier phase has vanishing first cosine harmonic. -/
@[simp] theorem polarFourierFirstCosineAngularKernel_zero :
    polarFourierFirstCosineAngularKernel 0 = 0 := by
  simpa [polarFourierFirstCosineAngularKernel, polarFourierRadialPhase] using
    (integral_cos_mul_complex (z := (1 : ℂ)) one_ne_zero (0 : ℝ) (2 * Real.pi))

/-- The second-cosine angular Fourier kernel vanishes at zero radial argument. -/
@[simp] theorem polarFourierSecondCosineAngularKernel_zero :
    polarFourierSecondCosineAngularKernel 0 = 0 := by
  let coefficients : AngularHarmonicCoefficients ℂ :=
    { constant := 0
      firstCosine := 0
      firstSine := 0
      secondCosine := 1
      secondMixed := 0 }
  simpa [coefficients, AngularHarmonicCoefficients.eval,
    polarFourierSecondCosineAngularKernel, polarFourierRadialPhase,
    smul_eq_mul] using coefficients.integral_eval

@[fun_prop]
theorem continuous_polarFourierZerothAngularKernel :
    Continuous polarFourierZerothAngularKernel := by
  unfold polarFourierZerothAngularKernel
  apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
  unfold Function.uncurry polarFourierRadialPhase
  fun_prop

@[fun_prop]
theorem continuous_polarFourierFirstCosineAngularKernel :
    Continuous polarFourierFirstCosineAngularKernel := by
  unfold polarFourierFirstCosineAngularKernel
  apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
  unfold Function.uncurry polarFourierRadialPhase
  fun_prop

@[fun_prop]
theorem continuous_polarFourierSecondCosineAngularKernel :
    Continuous polarFourierSecondCosineAngularKernel := by
  unfold polarFourierSecondCosineAngularKernel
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
    HasDerivAt polarFourierZerothAngularKernel
      (Complex.I * polarFourierFirstCosineAngularKernel z) z := by
  have h := polarFourierWeightedAngularKernel_hasDerivAt
    (fun _ : ℝ => (1 : ℂ)) continuous_const (by intro θ; simp) z
  have hrew :
      (∫ θ in (0 : ℝ)..(2 * Real.pi),
        (Complex.I * ((Real.cos θ : ℝ) : ℂ) *
          polarFourierRadialPhase z θ) * (1 : ℂ)) =
        Complex.I * polarFourierFirstCosineAngularKernel z := by
    unfold polarFourierFirstCosineAngularKernel
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro θ _
    ring
  rw [hrew] at h
  change HasDerivAt
    (fun x : ℝ => ∫ θ in (0 : ℝ)..(2 * Real.pi),
      polarFourierRadialPhase x θ)
    (Complex.I * polarFourierFirstCosineAngularKernel z) z
  simpa only [mul_one] using h

/-- Differentiating the first polar Fourier harmonic produces precisely the
isotropic plus second-harmonic channels. This is an all-real-argument
differential identity, not an origin-only or asymptotic statement. -/
theorem polarFourierFirstCosineAngularKernel_hasDerivAt (z : ℝ) :
    HasDerivAt polarFourierFirstCosineAngularKernel
      ((Complex.I / 2) *
        (polarFourierZerothAngularKernel z +
          polarFourierSecondCosineAngularKernel z)) z := by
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
          (polarFourierZerothAngularKernel z +
            polarFourierSecondCosineAngularKernel z) := by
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
        · rfl
        · apply Continuous.intervalIntegrable
          unfold polarFourierRadialPhase
          fun_prop
        · apply Continuous.intervalIntegrable
          unfold polarFourierRadialPhase
          fun_prop
  rw [hrew] at h
  change HasDerivAt polarFourierFirstCosineAngularKernel
    ((Complex.I / 2) *
      (polarFourierZerothAngularKernel z +
        polarFourierSecondCosineAngularKernel z)) z at h
  exact h

/-- A finite-radius conservation-law primitive for the first two radial Fourier
harmonics. Its derivative involves the same K0-minus-K2 channel that occurs in
the Gaussian-crossed current moments; the identity is valid including z = 0. -/
theorem polarFourierHarmonicEnergy_hasDerivAt (z : ℝ) :
    HasDerivAt
      (fun t : ℝ =>
        polarFourierZerothAngularKernel t ^ 2 -
          polarFourierFirstCosineAngularKernel t ^ 2)
      (Complex.I * polarFourierFirstCosineAngularKernel z *
        (polarFourierZerothAngularKernel z -
          polarFourierSecondCosineAngularKernel z)) z := by
  have h0 := (polarFourierZerothAngularKernel_hasDerivAt z).pow 2
  have h1 := (polarFourierFirstCosineAngularKernel_hasDerivAt z).pow 2
  convert h0.sub h1 using 1
  ring

end
end PolarRadialKernels

/-!
## Polar Fourier angular harmonic reductions

Reduction of constant, first and second angular harmonics against the
radial Fourier phase, together with reflection cancellations and arbitrary
polar-angle shifts. This layer depends only on the core kernels and
model-independent harmonic coefficients.
-/

namespace PolarRadialKernels
open AngularHarmonics

noncomputable section

open MeasureTheory
open scoped Interval ComplexConjugate

/-- Reflection across π makes the full-period integral of an antisymmetric
complex-valued integrand vanish. -/
private theorem integral_fullPeriod_eq_zero_of_reflection_neg
    (f : ℝ → ℂ) (hneg : ∀ θ, f (2 * Real.pi - θ) = -f θ) :
    (∫ θ : ℝ in (0 : ℝ)..(2 * Real.pi), f θ) = 0 := by
  have hsub :
      (∫ θ : ℝ in (0 : ℝ)..(2 * Real.pi), f (2 * Real.pi - θ)) =
        ∫ θ : ℝ in (0 : ℝ)..(2 * Real.pi), f θ := by
    simpa using
      (intervalIntegral.integral_comp_sub_left
        (f := f) (a := (0 : ℝ)) (b := 2 * Real.pi) (2 * Real.pi))
  have hflip :
      (∫ θ : ℝ in (0 : ℝ)..(2 * Real.pi), f (2 * Real.pi - θ)) =
        -(∫ θ : ℝ in (0 : ℝ)..(2 * Real.pi), f θ) := by
    simp_rw [hneg, intervalIntegral.integral_neg]
  exact CharZero.neg_eq_self_iff.mp (hflip.symm.trans hsub)

/-- The sine first harmonic vanishes against the radial Fourier phase over one full angle. -/
theorem integral_polarFourierRadialPhase_mul_sin_zero (z : ℝ) :
    (∫ θ : ℝ in (0 : ℝ)..(2 * Real.pi),
      polarFourierRadialPhase z θ * ((Real.sin θ : ℝ) : ℂ)) = 0 := by
  apply integral_fullPeriod_eq_zero_of_reflection_neg
  intro θ
  unfold polarFourierRadialPhase
  rw [Real.cos_two_pi_sub, Real.sin_two_pi_sub]
  push_cast
  ring

/-- The mixed quadratic harmonic `cos θ sin θ` vanishes against the radial Fourier phase over one
full angle. -/
theorem integral_polarFourierRadialPhase_mul_cos_mul_sin_zero (z : ℝ) :
    (∫ θ : ℝ in (0 : ℝ)..(2 * Real.pi),
      polarFourierRadialPhase z θ *
        (((Real.cos θ : ℝ) : ℂ) * ((Real.sin θ : ℝ) : ℂ))) = 0 := by
  apply integral_fullPeriod_eq_zero_of_reflection_neg
  intro θ
  unfold polarFourierRadialPhase
  rw [Real.cos_two_pi_sub, Real.sin_two_pi_sub]
  push_cast
  ring

/-- Phase-weighted full-angle integration of the canonical constant/first/second harmonic
decomposition. The first-sine and mixed-second channels vanish on the radial axis. -/
theorem integral_polarFourierRadialPhase_harmonicCoefficients
    (coefficients : AngularHarmonicCoefficients ℂ) (z p : ℝ) :
    (∫ θ : ℝ in (0 : ℝ)..(2 * Real.pi),
      ((p : ℂ) * polarFourierRadialPhase z θ) * coefficients.eval θ) =
      (p : ℂ) *
        (polarFourierZerothAngularKernel z * coefficients.constant +
          polarFourierFirstCosineAngularKernel z * coefficients.firstCosine +
          polarFourierSecondCosineAngularKernel z * coefficients.secondCosine) := by
  calc
    (∫ θ : ℝ in (0 : ℝ)..(2 * Real.pi),
        ((p : ℂ) * polarFourierRadialPhase z θ) * coefficients.eval θ) =
        (p : ℂ) * ∫ θ : ℝ in (0 : ℝ)..(2 * Real.pi),
          polarFourierRadialPhase z θ * coefficients.eval θ := by
      rw [← intervalIntegral.integral_const_mul]
      apply intervalIntegral.integral_congr
      intro θ _
      ring
    _ = _ := by
      congr 1
      simp only [AngularHarmonicCoefficients.eval, smul_eq_mul]
      simp_rw [mul_add, ← mul_assoc]
      have hphase : Continuous (polarFourierRadialPhase z) := by
        unfold polarFourierRadialPhase
        fun_prop
      have hc : Continuous (fun θ : ℝ => (Real.cos θ : ℂ)) :=
        Complex.continuous_ofReal.comp Real.continuous_cos
      have hs : Continuous (fun θ : ℝ => (Real.sin θ : ℂ)) :=
        Complex.continuous_ofReal.comp Real.continuous_sin
      have h0 := hphase.mul continuous_const (g := fun _ => coefficients.constant)
      have h1 := (hphase.mul hc).mul continuous_const
        (g := fun _ => coefficients.firstCosine)
      have h2 := (hphase.mul hs).mul continuous_const
        (g := fun _ => coefficients.firstSine)
      have h3 := (hphase.mul ((hc.pow 2).sub (hs.pow 2))).mul continuous_const
        (g := fun _ => coefficients.secondCosine)
      have h4 := ((hphase.mul hc).mul hs).mul continuous_const
        (g := fun _ => coefficients.secondMixed)
      have hint (f : ℝ → ℂ) (hf : Continuous f) :
          IntervalIntegrable f volume 0 (2 * Real.pi) :=
        hf.intervalIntegrable _ _
      have i0 := hint (fun θ => polarFourierRadialPhase z θ * coefficients.constant) h0
      have i1 := hint (fun θ => polarFourierRadialPhase z θ *
        (Real.cos θ : ℂ) * coefficients.firstCosine) h1
      have i2 := hint (fun θ => polarFourierRadialPhase z θ *
        (Real.sin θ : ℂ) * coefficients.firstSine) h2
      have i3 := hint (fun θ => polarFourierRadialPhase z θ *
        ((Real.cos θ : ℂ) ^ 2 - (Real.sin θ : ℂ) ^ 2) * coefficients.secondCosine) h3
      have i4 := hint (fun θ => polarFourierRadialPhase z θ *
        (Real.cos θ : ℂ) * (Real.sin θ : ℂ) * coefficients.secondMixed) h4
      rw [intervalIntegral.integral_add (((i0.add i1).add i2).add i3) i4,
        intervalIntegral.integral_add ((i0.add i1).add i2) i3,
        intervalIntegral.integral_add (i0.add i1) i2,
        intervalIntegral.integral_add i0 i1]
      simp only [intervalIntegral.integral_mul_const]
      simp_rw [mul_assoc]
      simp only [integral_polarFourierRadialPhase_mul_sin_zero,
        integral_polarFourierRadialPhase_mul_cos_mul_sin_zero]
      simp [polarFourierZerothAngularKernel, polarFourierFirstCosineAngularKernel,
        polarFourierSecondCosineAngularKernel]

/-- Phase-weighted full-angle reduction of canonical harmonic coefficients at an arbitrary
real-space polar angle. -/
theorem integral_polarFourierRadialPhase_harmonicCoefficients_shifted
    (coefficients : AngularHarmonicCoefficients ℂ) (z p angle : ℝ) :
    (∫ θ : ℝ in (0 : ℝ)..(2 * Real.pi),
      ((p : ℂ) * polarFourierRadialPhase z (θ - angle)) * coefficients.eval θ) =
      (p : ℂ) *
        (polarFourierZerothAngularKernel z * coefficients.constant +
          polarFourierFirstCosineAngularKernel z *
            (((Real.cos angle : ℝ) : ℂ) * coefficients.firstCosine +
              ((Real.sin angle : ℝ) : ℂ) * coefficients.firstSine) +
          polarFourierSecondCosineAngularKernel z *
            (((((Real.cos angle : ℝ) : ℂ) ^ 2) -
                (((Real.sin angle : ℝ) : ℂ) ^ 2)) * coefficients.secondCosine +
              (((Real.cos angle : ℝ) : ℂ) * ((Real.sin angle : ℝ) : ℂ)) *
                coefficients.secondMixed)) := by
  let f : ℝ → ℂ := fun α =>
    ((p : ℂ) * polarFourierRadialPhase z α) * coefficients.eval (α + angle)
  have hf : Function.Periodic f (2 * Real.pi) := by
    intro α
    simp only [f, polarFourierRadialPhase, AngularHarmonicCoefficients.eval]
    rw [Real.cos_add_two_pi]
    have hangle : α + 2 * Real.pi + angle = (α + angle) + 2 * Real.pi := by
      ring
    rw [hangle, Real.cos_add_two_pi, Real.sin_add_two_pi]
  let shifted : AngularHarmonicCoefficients ℂ :=
    { constant := coefficients.constant
      firstCosine :=
        ((Real.cos angle : ℝ) : ℂ) * coefficients.firstCosine +
          ((Real.sin angle : ℝ) : ℂ) * coefficients.firstSine
      firstSine :=
        -((Real.sin angle : ℝ) : ℂ) * coefficients.firstCosine +
          ((Real.cos angle : ℝ) : ℂ) * coefficients.firstSine
      secondCosine :=
        (((Real.cos angle : ℝ) : ℂ) ^ 2 - ((Real.sin angle : ℝ) : ℂ) ^ 2) *
          coefficients.secondCosine +
          ((Real.cos angle : ℝ) : ℂ) * ((Real.sin angle : ℝ) : ℂ) * coefficients.secondMixed
      secondMixed :=
        -4 * (((Real.cos angle : ℝ) : ℂ) * ((Real.sin angle : ℝ) : ℂ)) *
          coefficients.secondCosine +
          (((Real.cos angle : ℝ) : ℂ) ^ 2 - ((Real.sin angle : ℝ) : ℂ) ^ 2) *
            coefficients.secondMixed }
  calc
    _ = ∫ θ : ℝ in (0 : ℝ)..(2 * Real.pi), f (θ - angle) := by
      apply intervalIntegral.integral_congr
      intro θ _
      simp [f]
    _ = ∫ θ : ℝ in (0 : ℝ)..(2 * Real.pi), f θ := by
      rw [intervalIntegral.integral_comp_sub_right]
      simpa [sub_eq_add_neg, add_comm, add_left_comm, add_assoc] using
        hf.intervalIntegral_add_eq (-angle) 0
    _ = ∫ θ : ℝ in (0 : ℝ)..(2 * Real.pi),
          ((p : ℂ) * polarFourierRadialPhase z θ) * shifted.eval θ := by
      apply intervalIntegral.integral_congr
      intro θ _
      simp only [f, shifted, AngularHarmonicCoefficients.eval, smul_eq_mul]
      rw [Real.cos_add, Real.sin_add]
      push_cast
      ring
    _ = _ := by
      simpa only [shifted] using
        integral_polarFourierRadialPhase_harmonicCoefficients shifted z p

/-- Angular integration by parts: the first Fourier harmonic is constrained by the
zeroth and second harmonics without assuming nonzero radial argument.

With the unnormalized kernels used by the physical Fourier measure, this is
`2 K1(z) = i z (K0(z) - K2(z))`. In Bessel notation this is the
`J0 + J2 = 2 J1/z` recurrence, stated without division by `z`. -/
theorem polarFourierFirstCosineAngularKernel_two_mul_eq_zeroth_sub_second (z : ℝ) :
    2 * polarFourierFirstCosineAngularKernel z =
      Complex.I * (z : ℂ) *
        (polarFourierZerothAngularKernel z - polarFourierSecondCosineAngularKernel z) := by
  let phase : ℝ → ℂ := polarFourierRadialPhase z
  let sine : ℝ → ℂ := fun θ => ((Real.sin θ : ℝ) : ℂ)
  let cosine : ℝ → ℂ := fun θ => ((Real.cos θ : ℝ) : ℂ)
  have hcphase : Continuous phase := by
    change Continuous (fun θ : ℝ =>
      Complex.exp (Complex.I * (((z * Real.cos θ : ℝ) : ℂ))))
    fun_prop
  have hcsin : Continuous sine := by
    dsimp [sine]
    fun_prop
  have hccos : Continuous cosine := by
    dsimp [cosine]
    fun_prop
  have hzero :
      (∫ θ in (0 : ℝ)..(2 * Real.pi),
        cosine θ * phase θ +
          sine θ * ((-Complex.I * (z : ℂ) * sine θ) * phase θ)) = 0 := by
    have h := intervalIntegral.integral_deriv_mul_eq_sub
      (a := (0 : ℝ)) (b := 2 * Real.pi)
      (u := sine) (v := phase) (u' := cosine)
      (v' := fun θ => (-Complex.I * (z : ℂ) * sine θ) * phase θ)
      (fun θ _ => by
        simpa [sine, cosine] using (Real.hasDerivAt_sin θ).ofReal_comp)
      (fun θ _ => polarFourierRadialPhase_hasDerivAt z θ)
      (hccos.intervalIntegrable _ _)
      (((continuous_const.mul hcsin).mul hcphase).intervalIntegrable _ _)
    simpa [sine, cosine] using h
  have hcosInt : IntervalIntegrable (fun θ : ℝ => cosine θ * phase θ)
      volume 0 (2 * Real.pi) :=
    (hccos.mul hcphase).intervalIntegrable _ _
  have hsinSqInt : IntervalIntegrable
      (fun θ : ℝ => phase θ * sine θ ^ 2) volume 0 (2 * Real.pi) :=
    (hcphase.mul (hcsin.pow 2)).intervalIntegrable _ _
  have hfirst :
      (∫ θ in (0 : ℝ)..(2 * Real.pi), cosine θ * phase θ) =
        (Complex.I * (z : ℂ)) *
          (∫ θ in (0 : ℝ)..(2 * Real.pi), phase θ * sine θ ^ 2) := by
    have h' : (∫ θ in (0 : ℝ)..(2 * Real.pi),
        cosine θ * phase θ -
          (Complex.I * (z : ℂ)) * (phase θ * sine θ ^ 2)) = 0 := by
      convert hzero using 1
      apply intervalIntegral.integral_congr
      intro θ _
      ring
    rw [intervalIntegral.integral_sub hcosInt (hsinSqInt.const_mul _),
      intervalIntegral.integral_const_mul, sub_eq_zero] at h'
    exact h'
  have htrig (θ : ℝ) :
      2 * (phase θ * sine θ ^ 2) =
        phase θ -
          phase θ * (cosine θ ^ 2 - sine θ ^ 2) := by
    have h : sine θ ^ 2 + cosine θ ^ 2 = 1 := by
      change (((Real.sin θ : ℝ) : ℂ) ^ 2) + (((Real.cos θ : ℝ) : ℂ) ^ 2) = 1
      exact_mod_cast Real.sin_sq_add_cos_sq θ
    linear_combination (phase θ) * h
  have hsecond :
      2 * (∫ θ in (0 : ℝ)..(2 * Real.pi), phase θ * sine θ ^ 2) =
        polarFourierZerothAngularKernel z -
          polarFourierSecondCosineAngularKernel z := by
    change 2 * (∫ θ in (0 : ℝ)..(2 * Real.pi), phase θ * sine θ ^ 2) =
      (∫ θ in (0 : ℝ)..(2 * Real.pi), phase θ) -
        (∫ θ in (0 : ℝ)..(2 * Real.pi),
          phase θ * (cosine θ ^ 2 - sine θ ^ 2))
    rw [← intervalIntegral.integral_const_mul]
    calc
      _ = ∫ θ in (0 : ℝ)..(2 * Real.pi),
          phase θ - phase θ * (cosine θ ^ 2 - sine θ ^ 2) :=
        intervalIntegral.integral_congr (fun θ _ => htrig θ)
      _ = _ :=
        intervalIntegral.integral_sub
          (hcphase.intervalIntegrable _ _)
          ((hcphase.mul ((hccos.pow 2).sub (hcsin.pow 2))).intervalIntegrable _ _)
  have hfirstKernel :
      polarFourierFirstCosineAngularKernel z =
        (Complex.I * (z : ℂ)) *
          (∫ θ in (0 : ℝ)..(2 * Real.pi), phase θ * sine θ ^ 2) := by
    simpa [polarFourierFirstCosineAngularKernel, cosine, phase, mul_comm] using hfirst
  calc
    2 * polarFourierFirstCosineAngularKernel z =
        (Complex.I * (z : ℂ)) *
          (2 * (∫ θ in (0 : ℝ)..(2 * Real.pi), phase θ * sine θ ^ 2)) := by
      rw [hfirstKernel]
      ring
    _ = _ := by rw [hsecond]

end
end PolarRadialKernels
