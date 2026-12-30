import LeanCondensedMatter.Models.MassiveDirac.Disorder.Propagator.BornDyson.RealSpace.SpectralBoundary
import LeanCondensedMatter.Math.Analysis.SpecialFunctions.Bessel.PrincipalValue

set_option linter.style.header false

/-!
# The principal-value and shell parts of the retarded Green function

Scaling momentum by the positive shell radius converts the original subtracted
resolvent to the unit-frequency principal value. Both the real logarithm and the
imaginary jump are fixed by the same finite-cutoff boundary.
-/

namespace QuantumTheory.Models.MassiveDirac
noncomputable section
open MeasureTheory QuantumTheory.Transport BesselRadialMoments PolarRadialKernels
open scoped ComplexConjugate

local notation "J₀" => (fun x : ℝ => Complex.besselJ 0 x)
local notation "J₁" => (fun x : ℝ => Complex.besselJ 1 x)

private theorem scale_difference (v p x a y z d : ℂ) (hv : v ≠ 0) (hp : p ≠ 0)
    (hn : 1 - (x / p) ^ 2 ≠ 0) (he : (v ^ 2 * x ^ 2 - v ^ 2 * p ^ 2) * d = a * y - a * z) :
    x * d = -a / (v ^ 2 * p) * (x / p * (y - z) / (1 - (x / p) ^ 2)) := by
  have hx : x ^ 2 ≠ p ^ 2 := by
    rw [div_pow, ne_eq, sub_eq_zero, eq_div_iff (pow_ne_zero 2 hp), one_mul] at hn
    exact Ne.symm hn
  have h : v ^ 2 * x ^ 2 - v ^ 2 * p ^ 2 ≠ 0 := by
    rw [← mul_sub]
    exact mul_ne_zero (pow_ne_zero 2 hv) (sub_ne_zero.mpr hx)
  rw [mul_comm (_ - _), ← eq_div_iff h] at he
  rw [he]
  field_simp
  ring

private theorem scale_moment (v ℏ P p : ℝ) [NeZero ℏ] (hv : v ≠ 0) (hp : 0 < p) (hP : p < P)
    (F f : ℝ → ℂ) (c : ℂ) (hreg : Continuous F ∧ DifferentiableAt ℝ F (v ^ 2 * p ^ 2))
    (hi : IntervalIntegrable (shellRemainder f) volume 0 (P / p))
    (hf : ∀ x : ℝ, 0 ≤ x → F (v ^ 2 * x ^ 2) = c * f (x / p)) :
    finiteCutoffRetardedRadialShellMoment v ℏ P (v ^ 2 * p ^ 2) hv (radialShell_interior hv hp hP) F hreg =
      momentumMeasurePrefactor ℏ * c / (v : ℂ) ^ 2 *
        (radialPV (P / p) f ((one_lt_div hp).mpr hP) hi - Complex.I * Real.pi / 2 * f 1) := by
  have _hi := intervalIntegrable_radialShellDifference v (v ^ 2 * p ^ 2) P F hreg.1 hreg.2
  have _hdiv : IntervalIntegrable (shellRemainder f) volume (0 / p) (P / p) := by
    rwa [zero_div]
  have _hscaled : IntervalIntegrable (fun x => shellRemainder f (x / p)) volume 0 P := by
    simpa only [div_inv_eq_mul, zero_mul, div_mul_cancel₀ _ hp.ne', ← div_eq_mul_inv] using
      hi.comp_mul_right (c := p⁻¹)
  have h₀ := hf p hp.le
  rw [div_self hp.ne'] at h₀
  have hp' := Complex.ofReal_ne_zero.mpr hp.ne'
  have hv' := Complex.ofReal_ne_zero.mpr hv
  have he : (∫ x in (0 : ℝ)..P, (x : ℂ) * dslope F (v ^ 2 * p ^ 2) (v ^ 2 * x ^ 2)) =
      -c / ((v : ℂ) ^ 2 * p) * ((p : ℂ) * ∫ x in (0 : ℝ)..P/p, shellRemainder f x) := by
    have h := intervalIntegral.integral_comp_div (a := 0) (b := P) (shellRemainder f) hp.ne'
    rw [zero_div, Complex.real_smul] at h
    rw [← h, ← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr_ae
    filter_upwards [(volume : Measure ℝ).ae_ne p] with x hx
    rw [Set.uIoc_of_le (hp.trans hP).le]
    intro hmem
    have hn : (x : ℂ) ^ 2 ≠ (p : ℂ) ^ 2 := by
      exact_mod_cast (show x ^ 2 ≠ p ^ 2 by intro h'; apply hx; nlinarith [hmem.1])
    have hd := sub_smul_dslope F (v ^ 2 * p ^ 2) (v ^ 2 * x ^ 2)
    rw [Complex.real_smul, h₀, hf x hmem.1.le, Complex.ofReal_sub, Complex.ofReal_mul,
      Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_pow, Complex.ofReal_pow] at hd
    have hgap : 1 - ((x : ℂ) / (p : ℂ)) ^ 2 ≠ 0 := by
      rw [div_pow, ne_eq, sub_eq_zero, eq_div_iff (pow_ne_zero 2 hp'), one_mul]
      exact Ne.symm hn
    have _hcast : 1 - ((x / p : ℝ) : ℂ) ^ 2 ≠ 0 := by
      rwa [Complex.ofReal_div]
    rw [shellRemainder_eq _ (div_nonneg hmem.1.le hp.le)
      (by rwa [ne_eq, div_eq_one_iff_eq hp.ne']), Complex.ofReal_div]
    exact scale_difference _ _ _ _ _ _ _ hv' hp' hgap hd
  have ha : 0 < v ^ 2 * p ^ 2 := mul_pos (sq_pos_of_ne_zero hv) (by positivity)
  have hb : 0 < v ^ 2 * P ^ 2 - v ^ 2 * p ^ 2 := by
    rw [← mul_sub]
    exact mul_pos (sq_pos_of_ne_zero hv) (by nlinarith)
  have _hlog : 0 < (P / p) ^ 2 - 1 := by nlinarith [(one_lt_div hp).mpr hP]
  have _hratio : 0 < (P ^ 2 - p ^ 2) / p ^ 2 :=
    div_pos (sub_pos.mpr (by nlinarith)) (sq_pos_of_pos hp)
  have hlog : Real.log (v ^ 2 * P ^ 2 - v ^ 2 * p ^ 2) - Real.log (v ^ 2 * p ^ 2) =
      Real.log ((P / p) ^ 2 - 1) := by
    rw [← Real.log_div hb.ne' ha.ne']
    congr 1
    field_simp
  rw [finiteCutoffRetardedRadialShellMoment, he, h₀, hlog,
    ← Complex.re_add_im (Complex.mk _ _), radialPV]
  dsimp only
  field_simp
  ring

/-- Both radial moments of the physical retarded propagator with their
Fourier measure and momentum derivative, before the UV limit. -/
theorem finiteCutoffRetardedRadialShellMoment_pv (v ℏ : ℝ) [_hbar_ne : NeZero ℏ] (P p r : ℝ)
    (hv : v ≠ 0) (hp : 0 < p) (hP : p < P) (a' : ℝ) (hsp : v ^ 2 * p ^ 2 = a') :
    let hshell : a' ∈ Set.Ioo (0 : ℝ) (v ^ 2 * P ^ 2) :=
      by rw [← hsp]; exact radialShell_interior hv hp hP
    let moment := finiteCutoffRetardedRadialShellMoment v ℏ P a' hv hshell
    let s := p * r / ℏ
    let c := ((2 * Real.pi : ℝ) : ℂ) * momentumMeasurePrefactor ℏ / (v : ℂ) ^ 2
    moment _ (radialShellZeroth_regular v ℏ r hv hshell.1) =
      c * (radialPV (P/p) (fun x => J₀ (x*s)) ((one_lt_div hp).mpr hP)
        (intervalIntegrable_shellJ₀ s ((one_lt_div hp).mpr hP)) - Complex.I * Real.pi / 2 * J₀ s) ∧
    moment _ (radialShellFirst_regular v ℏ r hv hshell.1) =
      -((p / ℏ : ℝ) : ℂ) * c *
        (radialPV (P/p) (fun x => (x : ℂ) * J₁ (x*s)) ((one_lt_div hp).mpr hP)
          (intervalIntegrable_shellJ₁ s ((one_lt_div hp).mpr hP)) - Complex.I * Real.pi / 2 * J₁ s) := by
  subst a'
  intro _ moment s c
  let τ := ((2 * Real.pi : ℝ) : ℂ)
  have hroot (x : ℝ) (hx : 0 ≤ x) := radialShellRoot_sq v x hv hx
  have he (x : ℝ) : x / p * s = x * r / ℏ := by
    unfold s
    rw [← mul_div_assoc, ← mul_assoc, div_mul_cancel₀ _ hp.ne']
  constructor
  · unfold moment
    rw [scale_moment v ℏ P p hv hp hP _ (fun x => J₀ (x*s)) τ
      (radialShellZeroth_regular v ℏ r hv (radialShell_interior hv hp hP).1)
      (intervalIntegrable_shellJ₀ s ((one_lt_div hp).mpr hP))]
    · simp only [one_mul, c, τ]
      ring
    · intro x hx
      rw [hroot x hx, he, polarFourierAngularKernel_eq_besselJ, pow_zero, mul_one, Nat.cast_zero]
  · unfold moment
    rw [scale_moment v ℏ P p hv hp hP _ (fun x => (x : ℂ) * J₁ (x*s)) (-((p / ℏ : ℝ) : ℂ) * τ)
      (radialShellFirst_regular v ℏ r hv (radialShell_interior hv hp hP).1)
      (intervalIntegrable_shellJ₁ s ((one_lt_div hp).mpr hP))]
    · simp only [one_mul, Complex.ofReal_one, c, τ]
      ring
    · intro x hx
      rw [hroot x hx, he, polarFourierAngularKernel_eq_besselJ, pow_one, Nat.cast_one]
      unfold τ
      rw [Complex.ofReal_div, Complex.ofReal_div, Complex.ofReal_div]
      have hp' := Complex.ofReal_ne_zero.mpr hp.ne'
      rw [div_eq_mul_inv (x : ℂ) (ℏ : ℂ), div_eq_mul_inv (p : ℂ) (ℏ : ℂ)]
      field_simp
      ring_nf
      simp only [Complex.I_sq, neg_mul, one_mul, Complex.ofReal_mul, Complex.ofReal_inv, neg_inj,
        mul_eq_mul_right_iff]
      left
      field_simp
end
end QuantumTheory.Models.MassiveDirac
