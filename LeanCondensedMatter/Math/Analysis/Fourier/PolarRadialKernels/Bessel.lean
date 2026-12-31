import LeanCondensedMatter.Math.Analysis.Fourier.PolarRadialKernels.Core
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import LeanCondensedMatter.Math.Analysis.SpecialFunctions.Bessel.Series
import Mathlib.Analysis.SpecialFunctions.Bessel
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Topology.Algebra.InfiniteSum.ContinuousEval
import Mathlib.Tactic

set_option linter.style.header false

/-!
# Polar Fourier–Bessel kernels and harmonic identities

The dimensionless full-angle kernel is expanded into exponential and cosine-moment
series, whose even coefficients identify the kernel with `2π J₀`.
The reusable full-period cosine moments and their parity, factorial and norm identities are
provided below in the independent `AngularHarmonics` namespace.
This layer is independent of physical Fourier normalization, momentum measures,
and transport models, and depends on `PolarRadialKernels.Core`.
-/

/-!
# Full-angle cosine moments

The full-period real cosine moments and their reduction, parity, factorial, and norm
identities are purely analytic. They do not depend on physical momentum,
transport normalization, or the Fourier--Bessel kernel representation.
-/

namespace AngularHarmonics

noncomputable section

open MeasureTheory
open scoped Interval

/-- The real cosine moment over a full polar revolution. Its explicit even moments
are the coefficients in the Fourier--Bessel expansion of the zeroth kernel. -/
noncomputable def fullAngleCosineMoment (n : ℕ) : ℝ :=
  ∫ θ in (0 : ℝ)..(2 * Real.pi), Real.cos θ ^ n

@[simp] theorem fullAngleCosineMoment_zero :
    fullAngleCosineMoment 0 = 2 * Real.pi := by
  simp [fullAngleCosineMoment]

@[simp] theorem fullAngleCosineMoment_one :
    fullAngleCosineMoment 1 = 0 := by
  simp [fullAngleCosineMoment]

/-- The full-period cosine moments satisfy the standard reduction formula. -/
theorem fullAngleCosineMoment_add_two (n : ℕ) :
    fullAngleCosineMoment (n + 2) =
      ((n : ℝ) + 1) / ((n : ℝ) + 2) * fullAngleCosineMoment n := by
  simpa [fullAngleCosineMoment] using
    (integral_cos_pow (a := (0 : ℝ)) (b := 2 * Real.pi) n)

/-- Closed finite-product formula for every even full-angle cosine moment. -/
theorem fullAngleCosineMoment_even (n : ℕ) :
    fullAngleCosineMoment (2 * n) =
      (2 * Real.pi) *
        ∏ k ∈ Finset.range n, ((2 * (k : ℝ) + 1) / (2 * (k : ℝ) + 2)) := by
  induction n with
  | zero => simp
  | succ n ih =>
      have hindex : 2 * (n + 1) = 2 * n + 2 := by omega
      rw [hindex, fullAngleCosineMoment_add_two, ih, Finset.prod_range_succ]
      push_cast
      ac_rfl

/-- The even full-angle cosine moment in factorial form, ready for the
coefficient comparison with Mathlib's regularized hypergeometric Bessel series. -/
theorem fullAngleCosineMoment_even_factorial (n : ℕ) :
    fullAngleCosineMoment (2 * n) =
      (2 * Real.pi) * (Nat.factorial (2 * n) : ℝ) / ((4 : ℝ) ^ n * (Nat.factorial n : ℝ) ^ 2) := by
  induction n with
  | zero => simp
  | succ n ih =>
      have hfac2 :
          (Nat.factorial (2 * (n + 1)) : ℝ) =
            (2 * (n : ℝ) + 2) * (2 * (n : ℝ) + 1) * (Nat.factorial (2 * n) : ℝ) := by
        have hindex : 2 * (n + 1) = (2 * n + 1) + 1 := by omega
        rw [hindex, Nat.factorial_succ, Nat.factorial_succ]
        push_cast
        ring
      conv_lhs =>
        rw [show 2 * (n + 1) = 2 * n + 2 by omega,
          fullAngleCosineMoment_add_two, ih]
      rw [hfac2, Nat.factorial_succ, pow_succ]
      push_cast
      have hfact : (Nat.factorial n : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero n
      have hpow : (4 : ℝ) ^ n ≠ 0 := pow_ne_zero _ (by norm_num)
      have hden : 2 * (n : ℝ) + 2 ≠ 0 := by positivity
      have hsucc : (n : ℝ) + 1 ≠ 0 := by positivity
      field_simp [hfact, hpow, hden, hsucc]
      ring

/-- Every odd full-angle cosine moment vanishes. -/
@[simp] theorem fullAngleCosineMoment_odd (n : ℕ) :
    fullAngleCosineMoment (2 * n + 1) = 0 := by
  induction n with
  | zero => simpa using fullAngleCosineMoment_one
  | succ n ih =>
      have hindex : 2 * (n + 1) + 1 = (2 * n + 1) + 2 := by omega
      rw [hindex, fullAngleCosineMoment_add_two, ih, mul_zero]

/-- A full-period cosine moment is bounded by the length of its integration interval. -/
theorem fullAngleCosineMoment_norm_le (n : ℕ) :
    ‖fullAngleCosineMoment n‖ ≤ 2 * Real.pi := by
  have h := intervalIntegral.norm_integral_le_of_norm_le_const
    (a := (0 : ℝ)) (b := 2 * Real.pi) (C := (1 : ℝ))
    (f := fun θ : ℝ => Real.cos θ ^ n) (by
      intro θ _
      simp only [Real.norm_eq_abs, abs_pow]
      exact pow_le_one₀ (abs_nonneg _) (Real.abs_cos_le_one θ))
  simpa only [fullAngleCosineMoment, one_mul, sub_zero,
    abs_of_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) Real.pi_pos.le)]
    using h

end
end AngularHarmonics

namespace PolarRadialKernels

open AngularHarmonics

open BesselHypergeometric

noncomputable section

open MeasureTheory
open scoped Interval

private theorem intervalIntegrable_polarFourierRadialPhase (z : ℝ) :
    IntervalIntegrable (polarFourierRadialPhase z) volume 0 (2 * Real.pi) := by
  apply Continuous.intervalIntegrable
  unfold polarFourierRadialPhase
  fun_prop

/-- The termwise integrals of the uniformly dominated exponential series
converge to the zeroth Fourier kernel. -/
private theorem polarFourierZerothAngularKernel_hasSum_exp_integrals (z : ℝ) :
    HasSum (fun n : ℕ => ∫ θ in (0 : ℝ)..(2 * Real.pi),
        (Complex.I * (((z * Real.cos θ : ℝ) : ℂ))) ^ n /
          (Nat.factorial n : ℂ)) (polarFourierAngularKernel 0 z) := by
  have _hi := intervalIntegrable_polarFourierRadialPhase z
  let term : ℕ → ℝ → ℂ := fun n θ =>
    (Complex.I * (((z * Real.cos θ : ℝ) : ℂ))) ^ n /
      (Nat.factorial n : ℂ)
  have hbound (n : ℕ) (θ : ℝ) :
      ‖term n θ‖ ≤ |z| ^ n / (Nat.factorial n : ℝ) := by
    have hnorm :
        ‖Complex.I * (((z * Real.cos θ : ℝ) : ℂ))‖ ≤ |z| := by
      calc
        ‖Complex.I * (((z * Real.cos θ : ℝ) : ℂ))‖ =
            |z| * |Real.cos θ| := by
          simp only [norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
            Real.norm_eq_abs]
        _ ≤ |z| * 1 :=
          mul_le_mul_of_nonneg_left (Real.abs_cos_le_one θ) (abs_nonneg z)
        _ = |z| := by ring
    calc
      ‖term n θ‖ =
          ‖Complex.I * (((z * Real.cos θ : ℝ) : ℂ))‖ ^ n /
            (Nat.factorial n : ℝ) := by simp [term]
      _ ≤ |z| ^ n / (Nat.factorial n : ℝ) := by gcongr
  have hseries :
      HasSum
        (fun n : ℕ => ∫ θ in (0 : ℝ)..(2 * Real.pi), term n θ)
        (∫ θ in (0 : ℝ)..(2 * Real.pi), polarFourierRadialPhase z θ) := by
    apply intervalIntegral.hasSum_integral_of_dominated_convergence
      (F := term) (f := polarFourierRadialPhase z)
      (bound := fun n (_ : ℝ) => |z| ^ n / (Nat.factorial n : ℝ))
    · intro n
      have hc : Continuous (term n) := by
        dsimp [term]
        fun_prop
      exact hc.aestronglyMeasurable
    · intro n
      filter_upwards [] with θ hθ
      exact hbound n θ
    · filter_upwards [] with θ hθ
      exact Real.summable_pow_div_factorial |z|
    · exact intervalIntegrable_const
    · filter_upwards [] with θ hθ
      change HasSum
        (fun n : ℕ =>
          (Complex.I * (((z * Real.cos θ : ℝ) : ℂ))) ^ n /
            (Nat.factorial n : ℂ))
        (Complex.exp (Complex.I * (((z * Real.cos θ : ℝ) : ℂ))))
      rw [Complex.exp_eq_exp_ℂ]
      exact NormedSpace.expSeries_div_hasSum_exp _
  simpa only [angularKernel_mode_zero, term] using hseries

/-- Expand the radial Fourier phase and integrate its series over a full turn. -/
theorem polarFourierZerothAngularKernel_eq_tsum_exp_integrals (z : ℝ) :
    polarFourierAngularKernel 0 z =
      ∑' n : ℕ, ∫ θ in (0 : ℝ)..(2 * Real.pi),
        (Complex.I * (((z * Real.cos θ : ℝ) : ℂ))) ^ n /
          (Nat.factorial n : ℂ) :=
  (polarFourierZerothAngularKernel_hasSum_exp_integrals z).tsum_eq.symm

/-- Integral exponential coefficients are the corresponding real cosine moments,
multiplied by the scalar Fourier coefficient. -/
theorem polarFourierZerothAngularKernel_eq_tsum_moments (z : ℝ) :
    polarFourierAngularKernel 0 z =
      ∑' n : ℕ, (Complex.I * (z : ℂ)) ^ n / (Nat.factorial n : ℂ) *
        (fullAngleCosineMoment n : ℂ) := by
  have _hs := (polarFourierZerothAngularKernel_hasSum_exp_integrals z).summable
  rw [polarFourierZerothAngularKernel_eq_tsum_exp_integrals]
  apply tsum_congr
  intro n
  unfold fullAngleCosineMoment
  rw [← intervalIntegral.integral_ofReal, ← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro θ _
  dsimp only
  rw [Complex.ofReal_mul, Complex.ofReal_pow, ← mul_assoc, mul_pow]
  ring

/-- The moment expansion of the full-angle Fourier kernel is absolutely summable. -/
theorem polarFourierZerothMoments_summable (z : ℝ) :
    Summable (fun n : ℕ =>
      (Complex.I * (z : ℂ)) ^ n / (Nat.factorial n : ℂ) *
        (fullAngleCosineMoment n : ℂ)) := by
  have hs := (Real.summable_pow_div_factorial |z|).mul_left (2 * Real.pi)
  apply Summable.of_norm_bounded hs
  intro n
  simp only [norm_mul, norm_div, norm_pow, Complex.norm_I, Complex.norm_real,
    Complex.norm_natCast, Real.norm_eq_abs, one_mul]
  rw [mul_comm (2 * Real.pi)]
  exact mul_le_mul_of_nonneg_left (fullAngleCosineMoment_norm_le n) (by positivity)

/-- The coefficient of each even Fourier moment agrees with the corresponding
coefficient in the zeroth Bessel series. -/
private theorem polarFourierZerothMoment_even_eq_bessel (z : ℝ) (n : ℕ) :
    (Complex.I * (z : ℂ)) ^ (2 * n) / (Nat.factorial (2 * n) : ℂ) *
      (fullAngleCosineMoment (2 * n) : ℂ) =
      ((2 * Real.pi : ℝ) : ℂ) *
        (Complex.regularizedHGFunCoeff 0 {(1 : ℂ)} n *
          (-((z : ℂ) / 2) ^ 2) ^ n) := by
  have hcoeff := regularizedHGFunCoeff_zero_singleton_nat_add_one 0 n
  norm_num only [Nat.add_zero] at hcoeff
  rw [fullAngleCosineMoment_even_factorial, hcoeff, ← pow_two]
  push_cast
  have hI : (Complex.I * (z : ℂ)) ^ (2 * n) = (-(z : ℂ) ^ 2) ^ n := by
    rw [pow_mul, mul_pow, Complex.I_sq]
    ring
  have hdiv : (-((z : ℂ) / 2) ^ 2) ^ n =
      (-(z : ℂ) ^ 2) ^ n / (4 : ℂ) ^ n := by
    rw [← div_pow]
    congr 1
    ring
  rw [hI, hdiv]
  have hfac : (Nat.factorial (2 * n) : ℂ) ≠ 0 := by
    exact_mod_cast Nat.factorial_ne_zero (2 * n)
  have hfacn : (Nat.factorial n : ℂ) ≠ 0 := by
    exact_mod_cast Nat.factorial_ne_zero n
  have hfour : (4 : ℂ) ^ n ≠ 0 := pow_ne_zero _ (by norm_num)
  field_simp

/-- The full-angle zeroth Fourier kernel is exactly \(2π J₀\), with Mathlib's Bessel
function and no restriction on the real radial argument. -/
private theorem polarFourierZerothAngularKernel_eq_besselJ (z : ℝ) :
    polarFourierAngularKernel 0 z =
      ((2 * Real.pi : ℝ) : ℂ) * Complex.besselJ 0 (z : ℂ) := by
  let f : ℕ → ℂ := fun n =>
    (Complex.I * (z : ℂ)) ^ n / (Nat.factorial n : ℂ) *
      (fullAngleCosineMoment n : ℂ)
  have hf : Summable f := polarFourierZerothMoments_summable z
  have hs := summable_regularizedHGFun_zero {(1 : ℂ)} (-((z : ℂ) / 2) ^ 2)
  have _hscaled := hs.mul_left ((2 * Real.pi : ℝ) : ℂ)
  have he : Summable (fun n : ℕ => f (2 * n)) :=
    hf.comp_injective (by intro a b hab; omega)
  have ho : Summable (fun n : ℕ => f (2 * n + 1)) :=
    hf.comp_injective (by
      intro a b hab
      change 2 * a + 1 = 2 * b + 1 at hab
      omega)
  calc
    polarFourierAngularKernel 0 z = ∑' n : ℕ, f n := by
      exact polarFourierZerothAngularKernel_eq_tsum_moments z
    _ = (∑' n : ℕ, f (2 * n)) + ∑' n : ℕ, f (2 * n + 1) :=
      (tsum_even_add_odd he ho).symm
    _ = ∑' n : ℕ, f (2 * n) := by
      simp [f]
    _ = ∑' n : ℕ, ((2 * Real.pi : ℝ) : ℂ) *
        (Complex.regularizedHGFunCoeff 0 {(1 : ℂ)} n *
          (-((z : ℂ) / 2) ^ 2) ^ n) := by
      apply tsum_congr
      intro n
      exact polarFourierZerothMoment_even_eq_bessel z n
    _ = ((2 * Real.pi : ℝ) : ℂ) *
        (∑' n : ℕ, Complex.regularizedHGFunCoeff 0 {(1 : ℂ)} n *
          (-((z : ℂ) / 2) ^ 2) ^ n) := by
      rw [tsum_mul_left]
    _ = ((2 * Real.pi : ℝ) : ℂ) * Complex.besselJ 0 (z : ℂ) := by
      congr 1
      symm
      simpa only [Nat.cast_zero, Nat.zero_add, Nat.cast_one, pow_zero, one_mul] using
        besselJ_nat_eq_tsum 0 (z : ℂ)

end
end PolarRadialKernels

/-!
## Higher polar Fourier harmonics and symmetry

First- and second-order Fourier–Bessel identities, the integration-by-parts
recurrence, weighted radial moments, and parity/conjugation laws. This
pure analysis layer has no physical-momentum normalization.
-/

namespace PolarRadialKernels
open BesselHypergeometric

noncomputable section

open MeasureTheory
open scoped Interval ComplexConjugate

/-- The first angular Fourier harmonic is the correctly normalized Bessel function
`J₁`, for every real radial Fourier argument. -/
private theorem polarFourierFirstCosineAngularKernel_eq_besselJ (z : ℝ) :
    polarFourierAngularKernel 1 z =
      ((2 * Real.pi : ℝ) : ℂ) * Complex.I * Complex.besselJ 1 (z : ℂ) := by
  have hfun :
      (fun t : ℝ => ((2 * Real.pi : ℝ) : ℂ) *
        Complex.besselJ 0 (t : ℂ)) = (polarFourierAngularKernel 0) := by
    funext t
    exact (polarFourierZerothAngularKernel_eq_besselJ t).symm
  have hJ := (besselJ_zero_hasDerivAt (z : ℂ)).comp_ofReal.const_mul
    ((2 * Real.pi : ℝ) : ℂ)
  change HasDerivAt
    (fun t : ℝ => ((2 * Real.pi : ℝ) : ℂ) * Complex.besselJ 0 (t : ℂ))
    (((2 * Real.pi : ℝ) : ℂ) * -Complex.besselJ 1 (z : ℂ)) z at hJ
  rw [hfun] at hJ
  have hderiv := (polarFourierZerothAngularKernel_hasDerivAt z).unique hJ
  have hI : (-Complex.I) * Complex.I = (1 : ℂ) := by
    calc
      _ = -(Complex.I ^ 2) := by ring
      _ = 1 := by rw [Complex.I_sq]; ring
  calc
    polarFourierAngularKernel 1 z =
        (-Complex.I) * (Complex.I * polarFourierAngularKernel 1 z) := by
      rw [← mul_assoc, hI, one_mul]
    _ = ((2 * Real.pi : ℝ) : ℂ) * Complex.I * Complex.besselJ 1 (z : ℂ) := by
      rw [hderiv]
      ring

/-- Fourier–Bessel identity for every natural cosine mode, including the origin. -/
theorem polarFourierAngularKernel_eq_besselJ (n : ℕ) (z : ℝ) :
    polarFourierAngularKernel n z =
      ((2 * Real.pi : ℝ) : ℂ) * Complex.I ^ n * Complex.besselJ (n : ℂ) (z : ℂ) := by
  induction n using Nat.twoStepInduction with
  | zero => simpa using polarFourierZerothAngularKernel_eq_besselJ z
  | one => simpa using polarFourierFirstCosineAngularKernel_eq_besselJ z
  | more n hn hn₁ =>
    by_cases hz : z = 0
    · subst z
      have hk := polarFourierAngularKernel_recurrence (n + 1) 0
      have hj := besselJ_nat_recurrence (n + 1) 0
      have hne : 2 * ((n + 1 + 1 : ℕ) : ℂ) ≠ 0 :=
        mul_ne_zero (by norm_num) (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _))
      rw [Complex.ofReal_zero, mul_zero, zero_mul] at hk
      rw [zero_mul] at hj
      have hk' : polarFourierAngularKernel (n + 2) 0 = 0 := (mul_eq_zero.mp hk).resolve_left hne
      have hj' : Complex.besselJ ((n + 2 : ℕ) : ℂ) 0 = 0 := (mul_eq_zero.mp hj).resolve_left hne
      rw [Complex.ofReal_zero, hk', hj', mul_zero]
    have hk := polarFourierAngularKernel_recurrence n z
    rw [hn, hn₁, pow_succ] at hk
    have hj := besselJ_nat_recurrence n (z : ℂ)
    apply mul_left_cancel₀ (mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr hz))
    rw [pow_add, Complex.I_sq]
    linear_combination hk - (((2 * Real.pi : ℝ) : ℂ) * Complex.I ^ n * Complex.I) * hj

/-- Fourier–Bessel formula for a trigonometric polynomial with signed frequencies.
Taking s = c.support includes every nonzero coefficient. -/
theorem integral_fourierSum_eq_sum_besselJ (s : Finset ℤ) (c : ℤ →₀ ℂ) (z angle : ℝ) :
    (∫ θ in (0 : ℝ)..(2 * Real.pi),
      polarFourierRadialPhase z (θ - angle) * c.fourierSum s θ) =
      ∑ k ∈ s, ((2 * Real.pi : ℝ) : ℂ) * Complex.I ^ k.natAbs *
        Complex.besselJ (k.natAbs : ℂ) (z : ℂ) *
        (fourier k (angle : AddCircle (2 * Real.pi)) * c k) := by
  have _hi : IntervalIntegrable (fun θ => polarFourierRadialPhase z (θ - angle) *
      c.fourierSum s θ) volume 0 (2 * Real.pi) := by
    apply Continuous.intervalIntegrable
    simp only [polarFourierRadialPhase, Finsupp.fourierSum, AngularHarmonics.fourier_two_pi_apply]
    fun_prop
  rw [integral_polarFourierRadialPhase_fourierSum]
  simp only [polarFourierSum, polarFourierAngularKernel_eq_besselJ]

/-- An integrable radial weight remains integrable after multiplication by
the first-harmonic kernel and the radial Jacobian. -/
theorem intervalIntegrable_firstHarmonic (hbar pMax radius : ℝ) [NeZero hbar]
    {f : ℝ → ℂ} (hf : IntervalIntegrable f volume 0 pMax) :
    IntervalIntegrable (fun p : ℝ => (p : ℂ) *
      (polarFourierAngularKernel 1 (p * radius / hbar) * f p)) volume 0 pMax := by
  have hk : Continuous (fun p : ℝ => polarFourierAngularKernel 1 (p * radius / hbar)) :=
    (continuous_polarFourierAngularKernel 1).comp
      ((continuous_id.mul continuous_const).div continuous_const fun _ => NeZero.ne hbar)
  exact (hf.continuousOn_mul hk.continuousOn).continuousOn_mul Complex.continuous_ofReal.continuousOn

/-- The second radial moment of the difference of the zeroth and second
harmonics exists for each integrable radial weight on the finite interval. -/
theorem intervalIntegrable_zerothSubSecondHarmonic (hbar pMax radius : ℝ) [NeZero hbar]
    {f : ℝ → ℂ} (hf : IntervalIntegrable f volume 0 pMax) :
    IntervalIntegrable (fun p : ℝ => (p : ℂ) ^ 2 *
      ((polarFourierAngularKernel 0 (p * radius / hbar) -
        polarFourierAngularKernel 2 (p * radius / hbar)) * f p)) volume 0 pMax := by
  have hk (n : ℕ) : Continuous (fun p : ℝ => polarFourierAngularKernel n (p * radius / hbar)) :=
    (continuous_polarFourierAngularKernel n).comp
      ((continuous_id.mul continuous_const).div continuous_const fun _ => NeZero.ne hbar)
  exact (hf.continuousOn_mul ((hk 0).fun_sub (hk 2)).continuousOn).continuousOn_mul
    (Complex.continuous_ofReal.pow 2).continuousOn

/-- The unnormalized first-harmonic recurrence also holds after finite radial
momentum integration. For an integrable weight this reduces a K1 moment to a
K0/K2 difference with one additional radial power, without dividing by the radius. -/
theorem integral_polarFourierFirstCosineAngularKernel_two_mul_eq_zeroth_sub_second
    (hbar pMax radius : ℝ) [_hbar_ne : NeZero hbar] (f : ℝ → ℂ)
    (hf : IntervalIntegrable f volume 0 pMax) :
    2 * (∫ p in (0 : ℝ)..pMax,
      (p : ℂ) *
        (polarFourierAngularKernel 1 (p * radius / hbar) * f p)) =
      Complex.I * (((radius / hbar : ℝ) : ℂ)) *
        ∫ p in (0 : ℝ)..pMax,
          (p : ℂ) ^ 2 *
            ((polarFourierAngularKernel 0 (p * radius / hbar) -
                polarFourierAngularKernel 2 (p * radius / hbar)) * f p) := by
  have hfirst := intervalIntegrable_firstHarmonic hbar pMax radius hf
  have hdiff := intervalIntegrable_zerothSubSecondHarmonic hbar pMax radius hf
  have _hleft := hfirst.const_mul (2 : ℂ)
  have _hright := hdiff.const_mul (Complex.I * (((radius / hbar : ℝ) : ℂ)))
  rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro p _
  have hrec := polarFourierFirstCosineAngularKernel_two_mul_eq_zeroth_sub_second
    (p * radius / hbar)
  rw [show ((p * radius / hbar : ℝ) : ℂ) = (p : ℂ) * ((radius / hbar : ℝ) : ℂ) by
    rw [mul_div_assoc, Complex.ofReal_mul] ] at hrec
  linear_combination (p : ℂ) * f p * hrec

/-- Reversing the radial argument acts by the parity of the cosine mode. -/
@[simp] theorem polarFourierAngularKernel_neg (n : ℕ) (z : ℝ) :
    polarFourierAngularKernel n (-z) = (-1 : ℂ) ^ n * polarFourierAngularKernel n z := by
  rw [polarFourierAngularKernel_eq_besselJ, polarFourierAngularKernel_eq_besselJ,
    Complex.ofReal_neg]
  have hJ : Complex.besselJ (n : ℂ) (-(z : ℂ)) =
      (-1 : ℂ) ^ n * Complex.besselJ (n : ℂ) (z : ℂ) := by
    rcases Nat.even_or_odd n with h | h
    · rw [h.neg_one_pow, one_mul]
      obtain ⟨k, hk⟩ := h
      have he : Even (n : ℤ) := ⟨k, by exact_mod_cast hk⟩
      simpa using Complex.even_besselJ he (z : ℂ)
    · rw [h.neg_one_pow, neg_one_mul]
      obtain ⟨k, hk⟩ := h
      have ho : Odd (n : ℤ) := ⟨k, by exact_mod_cast hk⟩
      simpa using Complex.odd_besselJ ho (z : ℂ)
  rw [hJ, mul_left_comm]

/-- Even modes are real and odd modes are purely imaginary. -/
@[simp] theorem polarFourierAngularKernel_conj (n : ℕ) (z : ℝ) :
    conj (polarFourierAngularKernel n z) = (-1 : ℂ) ^ n * polarFourierAngularKernel n z := by
  have hc (t : ℝ) : Continuous (fun θ : ℝ =>
      polarFourierRadialPhase t θ * (Real.cos (n * θ) : ℂ)) := by
    unfold polarFourierRadialPhase
    fun_prop
  have _hi := (hc z).intervalIntegrable (μ := volume) 0 (2 * Real.pi)
  have _hneg := (hc (-z)).intervalIntegrable (μ := volume) 0 (2 * Real.pi)
  have _hconj : IntervalIntegrable (fun θ : ℝ =>
      conj (polarFourierRadialPhase z θ * (Real.cos (n * θ) : ℂ))) volume 0 (2 * Real.pi) :=
    (hc z).star.intervalIntegrable 0 (2 * Real.pi)
  refine Eq.trans ?_ (polarFourierAngularKernel_neg n z)
  unfold polarFourierAngularKernel
  rw [← intervalIntegral.intervalIntegral_conj]
  apply intervalIntegral.integral_congr
  intro θ _
  simp only [map_mul, Complex.conj_ofReal, polarFourierRadialPhase_conj]

end
end PolarRadialKernels
