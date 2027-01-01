import LeanCondensedMatter.Models.MassiveDirac.Disorder.Propagator.BornDyson.RealSpace.SpectralBoundary
import LeanCondensedMatter.Math.Analysis.SpecialFunctions.Bessel.FiniteHankel
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

set_option linter.style.header false

/-!
# Spectral jump and radial Green minor

The real subtraction of the retarded pole drops out of the antisymmetric
retarded/advanced product. The remaining finite-cutoff projection is obtained
from the same subtracted Fourier moments as the clean Green matrix.
-/

namespace QuantumTheory.Models.MassiveDirac
noncomputable section
open MeasureTheory QuantumTheory.Transport BesselRadialMoments PolarRadialKernels
open BesselHypergeometric
open scoped ComplexConjugate

local notation "J₀" => (fun x : ℝ => Complex.besselJ 0 x)
local notation "J₁" => (fun x : ℝ => Complex.besselJ 1 x)

private theorem shell_moment_jump (v ℏ P p : ℝ) [NeZero ℏ] (hP : 0 ≤ P)
    (hshell : v ^ 2 * p ^ 2 ∈ Set.Ioo (0 : ℝ) (v ^ 2 * P ^ 2))
    (F : ℝ → ℂ) (hreg : Continuous F ∧ DifferentiableAt ℝ F (v ^ 2 * p ^ 2))
    (hF : ∀ x, conj (F x) = F x) :
    have hv : v ≠ 0 := (ne_zero_of_pos_lt_sq_mul_sq hshell.1 hshell.2).1
    let a := v ^ 2 * p ^ 2
    let z := finiteCutoffRetardedRadialShellMoment v ℏ P a hshell F hreg
    conj z - z = Complex.I * Real.pi * momentumMeasurePrefactor ℏ / (v : ℂ) ^ 2 * F a := by
  intro hv
  intro a z
  have _ha := hshell.1
  have _hb := sub_pos.mpr hshell.2
  have _hint := intervalIntegrable_radialShellDifference v a P F hreg.1 hreg.2
  let g (x : ℝ) := (x : ℂ) * dslope F a (v ^ 2 * x ^ 2)
  have _hg : Integrable g (volume.restrict (Set.Ioc 0 P)) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hP).mp _hint
  have _hconj : Integrable (fun x => conj (g x)) (volume.restrict (Set.Ioc 0 P)) :=
    (@RCLike.conjLIE ℂ _).integrable_comp_iff.mpr _hg
  have hi : conj (∫ x in (0 : ℝ)..P, g x) = ∫ x in (0 : ℝ)..P, g x := by
    rw [intervalIntegral.integral_of_le hP, ← integral_conj]
    apply integral_congr_ae
    filter_upwards [ae_restrict_of_ae ((volume : Measure ℝ).ae_ne p),
      ae_restrict_of_ae ((volume : Measure ℝ).ae_ne (-p))] with x hx hx'
    have hn : v ^ 2 * x ^ 2 ≠ a := fun h => (sq_eq_sq_iff_eq_or_eq_neg.mp
      (mul_left_cancel₀ (pow_ne_zero 2 hv) h)).elim hx hx'
    simp only [g, map_mul, Complex.conj_ofReal]
    rw [dslope_of_ne F hn, slope_def_module, Complex.real_smul, map_mul, map_sub,
      hF, hF, Complex.conj_ofReal]
  let d := Real.log (v ^ 2 * P ^ 2 - a) - Real.log a
  have hz : z = (momentumMeasurePrefactor ℏ : ℂ) *
      (F a * (-(2 * (v : ℂ) ^ 2)⁻¹ * ((d : ℂ) + Real.pi * Complex.I)) -
        ∫ x in (0 : ℝ)..P, g x) := by
    rw [Complex.re_add_im (Complex.mk d Real.pi)]
    rfl
  rw [hz, map_mul, map_sub, hi, map_mul, hF]
  simp only [map_mul, map_neg, map_inv₀, map_pow, map_ofNat, map_add, Complex.conj_ofReal,
    Complex.conj_I, mul_inv_rev]
  ring

private theorem shell_minor_algebra (v ℏ p x τ : ℂ) (hv : v ≠ 0) (hp : p ≠ 0)
    (hn : 1 - (x / p) ^ 2 ≠ 0) (A B U V d₀ d₁ : ℂ)
    (h₀ : (v ^ 2 * x ^ 2 - v ^ 2 * p ^ 2) * d₀ = τ * U - τ * A)
    (h₁ : (v ^ 2 * x ^ 2 - v ^ 2 * p ^ 2) * d₁ = -(x * ℏ) * τ * V - -(p * ℏ) * τ * B) :
    -(p * ℏ * B * (x * d₀) + A * (x * d₁)) =
      τ * ℏ / v ^ 2 * (x / p * (B * U - x / p * A * V) / (1 - (x / p) ^ 2)) := by
  have hx : x ^ 2 ≠ p ^ 2 := by
    rw [div_pow, ne_eq, sub_eq_zero, eq_div_iff (pow_ne_zero 2 hp), one_mul] at hn
    exact Ne.symm hn
  have h : v ^ 2 * x ^ 2 - v ^ 2 * p ^ 2 ≠ 0 := by
    rw [← mul_sub]
    exact mul_ne_zero (pow_ne_zero 2 hv) (sub_ne_zero.mpr hx)
  rw [mul_comm (_ - _), ← eq_div_iff h] at h₀ h₁
  rw [h₀, h₁]
  field_simp
  ring

set_option maxHeartbeats 800000 in
-- Normalize the scaled divided differences and the two complex shell moments together.
/-- The radial retarded/advanced derivative minor at finite cutoff. The logarithmic
part cancels exactly. Its spectral jump fixes the sign and the two momentum measures
are retained. The shell momentum `p` is positive and satisfies `a = v²p²`. -/
theorem finiteCutoffRetardedRadialShellMoment_minor
    (v ℏ P p r : ℝ) [NeZero ℏ] (hv : v ≠ 0) (hP : p < P) (hp : 0 < p)
    (hr : 0 ≤ p * r / ℏ) (a' : ℝ) (hsp : v ^ 2 * p ^ 2 = a') :
    let hshell : a' ∈ Set.Ioo (0 : ℝ) (v ^ 2 * P ^ 2) :=
      by rw [← hsp]; exact radialShell_interior hv hp hP
    let moment := finiteCutoffRetardedRadialShellMoment v ℏ P a' hshell
    let M₀ := moment _ (radialShellZeroth_regular v ℏ r hv hshell.1)
    let M₁ := moment _ (radialShellFirst_regular v ℏ r hv hshell.1)
    (r : ℂ) * (M₁ * conj M₀ - M₀ * conj M₁) =
      Complex.I * Real.pi * (((2 * Real.pi : ℝ) : ℂ) * momentumMeasurePrefactor ℏ /
        (v : ℂ) ^ 2) ^ 2 * hankelShellProjection (P / p) (p * r / ℏ) := by
  subst a'
  intro _ moment M₀ M₁
  let a := v ^ 2 * p ^ 2
  have hP0 := (hp.trans hP).le
  have hshell := radialShell_interior hv hp hP
  have hreg₀ := radialShellZeroth_regular v ℏ r hv hshell.1
  have hreg₁ := radialShellFirst_regular v ℏ r hv hshell.1
  let s := p * r / ℏ
  let k : ℂ := (p : ℂ) * (ℏ : ℂ)⁻¹
  let τ : ℂ := ((2 * Real.pi : ℝ) : ℂ)
  let μ : ℂ := momentumMeasurePrefactor ℏ
  let F (x : ℝ) := polarFourierAngularKernel 0 (radialShellRoot x / |v| * r / ℏ)
  let D (x : ℝ) := Complex.I * ((radialShellRoot x / |v| / ℏ : ℝ) : ℂ) *
    polarFourierAngularKernel 1 (radialShellRoot x / |v| * r / ℏ)
  have hF (x : ℝ) : F x = τ * J₀ (radialShellRoot x / |v| * r / ℏ) :=
    by simpa only [pow_zero, mul_one, Nat.cast_zero] using
      polarFourierAngularKernel_eq_besselJ 0 (radialShellRoot x / |v| * r / ℏ)
  have hD (x : ℝ) : D x = -((radialShellRoot x / |v| / ℏ : ℝ) : ℂ) * τ * J₁ (radialShellRoot x / |v| * r / ℏ) := by
    unfold D
    rw [polarFourierAngularKernel_eq_besselJ, pow_one, Nat.cast_one]
    dsimp only [τ]
    linear_combination ((↑(radialShellRoot x / |v| / ℏ : ℝ) : ℂ) * ((2 * Real.pi : ℝ) : ℂ) *
      J₁ (radialShellRoot x / |v| * r / ℏ)) * Complex.I_sq
  have hroot (x : ℝ) (hx : 0 ≤ x) := radialShellRoot_sq v x hv hx
  have hFa : F a = τ * J₀ s := by rw [hF, hroot p hp.le]
  have hDa : D a = -k * τ * J₁ s := by
    rw [hD, hroot p hp.le, Complex.ofReal_div, div_eq_mul_inv (p : ℂ)]
  have j (n : ℕ) (t : ℝ) : conj (Complex.besselJ n t) = Complex.besselJ n t :=
    Complex.conj_eq_iff_re.mpr (besselJ_nat_ofReal_re n t)
  have h₀ : conj M₀ - M₀ = Complex.I * Real.pi * μ / (v : ℂ) ^ 2 * (τ * J₀ s) := by
    rw [← hFa]
    apply shell_moment_jump v ℏ P p hP0 hshell F hreg₀
    intro x
    rw [hF, map_mul, Complex.conj_ofReal]
    exact congrArg (τ * ·) (by simpa only [Nat.cast_zero] using j 0 (radialShellRoot x / |v| * r / ℏ))
  have h₁ : conj M₁ - M₁ = Complex.I * Real.pi * μ / (v : ℂ) ^ 2 * (-k * τ * J₁ s) := by
    rw [← hDa]
    apply shell_moment_jump v ℏ P p hP0 hshell D hreg₁
    intro x
    rw [hD, map_mul, map_mul, map_neg, Complex.conj_ofReal, Complex.conj_ofReal]
    exact congrArg ((-((radialShellRoot x / |v| / ℏ : ℝ) : ℂ) * τ) * ·) (by simpa only [Nat.cast_one] using j 1 (radialShellRoot x / |v| * r / ℏ))
  let g (f : ℝ → ℂ) (x : ℝ) := (x : ℂ) * dslope f a (v ^ 2 * x ^ 2)
  have hi₀ : IntervalIntegrable (g F) volume 0 P :=
    intervalIntegrable_radialShellDifference v a P F hreg₀.1 hreg₀.2
  have hi₁ : IntervalIntegrable (g D) volume 0 P :=
    intervalIntegrable_radialShellDifference v a P D hreg₁.1 hreg₁.2
  let f := besselMinor s
  obtain ⟨hminor, hprojection⟩ := integral_bessel_minor (P / p) s (div_nonneg hP0 hp.le) hr
  have _hdiv : IntervalIntegrable f volume (0 / p) (P / p) := by
    rwa [zero_div]
  have _hscaled : IntervalIntegrable (fun x => f (x / p)) volume 0 P := by
    simpa only [div_inv_eq_mul, zero_mul, div_mul_cancel₀ _ hp.ne', ← div_eq_mul_inv] using
      hminor.comp_mul_right (c := p⁻¹)
  have _hminor := ((hi₀.const_mul (k * J₁ s)).add (hi₁.const_mul (J₀ s))).neg
  have _ha : 0 < a := hshell.1
  have _hb : 0 < v ^ 2 * P ^ 2 - a := sub_pos.mpr hshell.2
  have he : -(k * J₁ s * (∫ x in (0 : ℝ)..P, g F x) + J₀ s * (∫ x in (0 : ℝ)..P, g D x)) =
      τ * (ℏ : ℂ)⁻¹ / (v : ℂ) ^ 2 * ((p : ℂ) * (∫ x in (0 : ℝ)..P/p, f x)) := by
    have hscale := intervalIntegral.integral_comp_div (a := 0) (b := P) f hp.ne'
    rw [zero_div, Complex.real_smul] at hscale
    rw [← hscale, ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_add (hi₀.const_mul _) (hi₁.const_mul _),
      ← intervalIntegral.integral_neg, ← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr_ae
    filter_upwards [(volume : Measure ℝ).ae_ne p] with x hx
    rw [Set.uIoc_of_le hP0]
    intro hx'
    have hn : (x : ℂ) ^ 2 ≠ (p : ℂ) ^ 2 := by
      exact_mod_cast (show x ^ 2 ≠ p ^ 2 by
        intro h
        apply hx
        nlinarith [hx'.1])
    have hs : x * r / ℏ = x / p * s := by unfold s; field_simp
    have hg (u : ℝ → ℂ) := sub_smul_dslope u a (v ^ 2 * x ^ 2)
    have hfx := hg F
    have hdx := hg D
    rw [Complex.real_smul, hFa, hF, hroot x hx'.1.le, hs] at hfx
    rw [Complex.real_smul, hDa, hD, hroot x hx'.1.le, hs, Complex.ofReal_div,
      div_eq_mul_inv (x : ℂ)] at hdx
    simp only [a, Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_div] at hfx hdx
    have hp' := Complex.ofReal_ne_zero.mpr hp.ne'
    have hgap : 1 - ((x : ℂ) / (p : ℂ)) ^ 2 ≠ 0 := by
      rw [div_pow, ne_eq, sub_eq_zero, eq_div_iff (pow_ne_zero 2 hp'), one_mul]
      exact Ne.symm hn
    dsimp only [g, f, k, besselMinor]
    simp only [Complex.ofReal_mul, Complex.ofReal_div, ite_eq_right hgap]
    exact shell_minor_algebra v (ℏ : ℂ)⁻¹ p x τ (Complex.ofReal_ne_zero.mpr hv)
      (Complex.ofReal_ne_zero.mpr hp.ne') hgap _ _ _ _ _ _ hfx hdx
  have hm : (r : ℂ) * (k * J₁ s * M₀ + J₀ s * M₁) =
      τ * μ / (v : ℂ) ^ 2 * hankelShellProjection (P / p) s := by
    let z := -(2 * (v : ℂ) ^ 2)⁻¹ * Complex.mk (Real.log (v ^ 2 * P ^ 2 - a) - Real.log a) Real.pi
    have hM₀ : M₀ = μ * (τ * J₀ s * z - ∫ x in (0 : ℝ)..P, g F x) := by rw [← hFa]; rfl
    have hM₁ : M₁ = μ * (-k * τ * J₁ s * z - ∫ x in (0 : ℝ)..P, g D x) := by rw [← hDa]; rfl
    rw [hM₀, hM₁, ← hprojection]
    change _ = τ * μ / (v : ℂ) ^ 2 * ((s : ℂ) * (∫ x in (0 : ℝ)..P/p, f x))
    have hs : (s : ℂ) = (p : ℂ) * r * (ℏ : ℂ)⁻¹ := by unfold s; rw [Complex.ofReal_div,
      Complex.ofReal_mul, div_eq_mul_inv]
    linear_combination (r : ℂ) * μ * he - (τ * μ / (v : ℂ) ^ 2 * (∫ x in (0 : ℝ)..P/p, f x)) * hs
  rw [show conj M₀ = _ from sub_eq_iff_eq_add.mp h₀,
    show conj M₁ = _ from sub_eq_iff_eq_add.mp h₁]
  change _ = Complex.I * Real.pi * (τ * μ / (v : ℂ) ^ 2) ^ 2 * hankelShellProjection (P / p) s
  linear_combination Complex.I * Real.pi * τ * μ / (v : ℂ) ^ 2 * hm

end
end QuantumTheory.Models.MassiveDirac
