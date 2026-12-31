import LeanCondensedMatter.Math.Analysis.Fourier.PolarRadialKernels.Core
import LeanCondensedMatter.Transport.Analysis.ContinuumMeasure
import Mathlib.Analysis.Complex.Exponential
import Mathlib.LinearAlgebra.Matrix.DotProduct

set_option linter.style.header false

/-!
# Momentum-to-position inverse Fourier integral in polar coordinates

We use the convention `exp(+i p·r/ℏ)` for momentum-to-position reconstruction,
with `p` the momentum, not the wave vector `k = p/ℏ`. The two-dimensional
Fourier–Bessel kernels are provided by `Analysis.Fourier.PolarRadialKernels.Core`.
The inverse Fourier integral has the measure `d²p / (2πℏ)²` and a finite radial cutoff.
The physical interpretation takes `ℏ ≠ 0` and a nonnegative cutoff. At each stage the
integral is evaluated on integrable profiles and extended by zero otherwise.
-/

namespace QuantumTheory

open AngularHarmonics
namespace Transport

open PolarRadialKernels

noncomputable section

open MeasureTheory
open scoped Interval ComplexConjugate

/-- Multiplication by the radial Jacobian and the Fourier phase preserves continuity. -/
theorem continuous_polarFourierIntegrand (hbar : ℝ) [_hbar : NeZero hbar]
    (r : Fin 2 → ℝ) (f : ℝ → ℝ → ℂ) (hf : Continuous (Function.uncurry f)) :
    Continuous (Function.uncurry fun (p θ : ℝ) => (p : ℂ) * Complex.exp (Complex.I *
      ((dotProduct (polarPoint2D p θ) r / hbar : ℝ) : ℂ)) * f p θ) := by
  refine Continuous.mul ?_ hf
  simp only [dotProduct, Fin.sum_univ_two, polarPoint2D,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  fun_prop

/-- Integral of an angular slice or a radial profile over its finite window.
Extend the slice by zero when it is not integrable on this window. -/
def polarIntegral (b : ℝ) (f : ℝ → ℂ) : ℂ := by
  classical
  exact if IntervalIntegrable f volume 0 b then ∫ t in (0 : ℝ)..b, f t else 0

theorem polarIntegral_eq_integral {b : ℝ} {f : ℝ → ℂ} (h : IntervalIntegrable f volume 0 b) :
    polarIntegral b f = ∫ t in (0 : ℝ)..b, f t :=
  ite_eq_left h

theorem polarIntegral_eq_zero {b : ℝ} {f : ℝ → ℂ} (h : ¬ IntervalIntegrable f volume 0 b) :
    polarIntegral b f = 0 :=
  ite_eq_right h

/-- Scaling preserves the domain for a nonzero scalar. For zero the scaled slice is integrable. -/
theorem polarIntegral_const_mul (b : ℝ) (c : ℂ) (f : ℝ → ℂ) :
    polarIntegral b (fun x => c * f x) = c * polarIntegral b f := by
  by_cases hf : IntervalIntegrable f volume 0 b
  · rw [polarIntegral_eq_integral (hf.const_mul c), polarIntegral_eq_integral hf,
      intervalIntegral.integral_const_mul]
  rw [polarIntegral_eq_zero hf, mul_zero]
  by_cases hc : c = 0
  · subst c
    simp only [zero_mul]
    rw [polarIntegral_eq_integral intervalIntegrable_const]
    simp
  apply polarIntegral_eq_zero
  intro h
  apply hf
  simpa only [← mul_assoc, inv_mul_cancel₀ hc, one_mul] using h.const_mul c⁻¹

theorem polarIntegral_mul_const (b : ℝ) (f : ℝ → ℂ) (c : ℂ) :
    polarIntegral b (fun x => f x * c) = polarIntegral b f * c := by
  simp only [mul_comm _ c, polarIntegral_const_mul]

@[simp]
theorem polarIntegral_neg (b : ℝ) (f : ℝ → ℂ) :
    polarIntegral b (fun x => -f x) = -polarIntegral b f := by
  simpa using polarIntegral_const_mul b (-1) f

/-- Finite-cutoff inverse Fourier integral of a complex momentum field in polar coordinates,
including the momentum measure `d²p / (2πℏ)²` exactly once. A non-integrable angular
slice contributes zero. The same zero extension is used for a non-integrable radial profile. -/
noncomputable def finiteCutoffMomentumPolarInverseFourier
    (hbar pMax : ℝ) [NeZero hbar] (field : ℝ → ℝ → ℂ) (r : Fin 2 → ℝ) : ℂ :=
  (((momentumMeasurePrefactor hbar : ℝ) : ℂ)) *
    polarIntegral pMax fun p =>
      polarIntegral (2 * Real.pi) fun θ =>
        ((p : ℂ) * Complex.exp
          (Complex.I * (((dotProduct (polarPoint2D p θ) r / hbar : ℝ) : ℂ)))) * field p θ

/-- For continuous symbols, all slices and the resulting radial profile are integrable. -/
theorem finiteCutoffMomentumPolarInverseFourier_eq_integral
    (hbar pMax : ℝ) [NeZero hbar] (field : ℝ → ℝ → ℂ) (r : Fin 2 → ℝ)
    (hf : Continuous (Function.uncurry field)) :
    finiteCutoffMomentumPolarInverseFourier hbar pMax field r =
      (momentumMeasurePrefactor hbar : ℂ) *
        ∫ p in (0 : ℝ)..pMax, ∫ θ in (0 : ℝ)..(2 * Real.pi),
          (p : ℂ) * Complex.exp (Complex.I *
            ((dotProduct (polarPoint2D p θ) r / hbar : ℝ) : ℂ)) * field p θ := by
  let g (p θ : ℝ) := (p : ℂ) * Complex.exp (Complex.I *
    ((dotProduct (polarPoint2D p θ) r / hbar : ℝ) : ℂ)) * field p θ
  have hc : Continuous (Function.uncurry g) := continuous_polarFourierIntegrand hbar r field hf
  have ha (p : ℝ) : IntervalIntegrable (g p) volume 0 (2 * Real.pi) :=
    (hc.comp (continuous_const.prodMk continuous_id)).intervalIntegrable _ _
  have hr : IntervalIntegrable (fun p => ∫ θ in (0 : ℝ)..2 * Real.pi, g p θ) volume 0 pMax :=
    (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hc
      0 (2 * Real.pi)).intervalIntegrable _ _
  change _ * polarIntegral pMax (fun p => polarIntegral (2 * Real.pi) (g p)) = _
  have he (p : ℝ) : polarIntegral (2 * Real.pi) (g p) =
      ∫ θ in (0 : ℝ)..2 * Real.pi, g p θ := ite_eq_left (ha p)
  simp_rw [he]
  exact congrArg ((momentumMeasurePrefactor hbar : ℂ) * ·) (ite_eq_left hr)

/-- The angular integral of a finite Fourier sum exists at each radius. The radial
profile keeps the same extension, with no regularity assumption on the coefficients. -/
theorem finiteCutoffMomentumPolarInverseFourier_polarPoint2D_harmonics_extended
    (s : Finset ℤ)
    (hbar pMax radius angle : ℝ) [NeZero hbar] (coefficients : ℝ → (ℤ →₀ ℂ)) :
    finiteCutoffMomentumPolarInverseFourier hbar pMax
        (fun p θ => (coefficients p).fourierSum s θ) (polarPoint2D radius angle) =
      (((momentumMeasurePrefactor hbar : ℝ) : ℂ)) *
        polarIntegral pMax fun p =>
          (p : ℂ) * polarFourierSum s (coefficients p) (p * radius / hbar) angle := by
  unfold finiteCutoffMomentumPolarInverseFourier
  apply congrArg (fun f => (momentumMeasurePrefactor hbar : ℂ) * polarIntegral pMax f)
  funext p
  have hphase (θ : ℝ) :
      Complex.exp (Complex.I * (((dotProduct (polarPoint2D p θ)
        (polarPoint2D radius angle) / hbar : ℝ) : ℂ))) =
        polarFourierRadialPhase (p * radius / hbar) (θ - angle) := by
    unfold polarFourierRadialPhase
    rw [dotProduct_polarPoint2D]
    apply congrArg Complex.exp
    push_cast
    ring_nf
  simp_rw [hphase]
  have hi : IntervalIntegrable (fun θ => polarFourierRadialPhase (p * radius / hbar)
      (θ - angle) * (coefficients p).fourierSum s θ) volume 0 (2 * Real.pi) :=
    ((continuous_polarFourierRadialPhase continuous_const (continuous_id.sub continuous_const)).mul
      ((coefficients p).continuous_fourierSum s)).intervalIntegrable _ _
  simp only [mul_assoc, polarIntegral_const_mul, polarIntegral_eq_integral hi,
    integral_polarFourierRadialPhase_fourierSum]


/-- Subtraction commutes with the finite polar Fourier integral for continuous symbols.
Both the angular integrals and the integrated radial functions are integrable on the
finite intervals; no linearity of an undefined Bochner integral is used. -/
theorem finiteCutoffMomentumPolarInverseFourier_sub
    (hbar P : ℝ) [NeZero hbar] (r : Fin 2 → ℝ) (f g : ℝ → ℝ → ℂ)
    (hf : Continuous (Function.uncurry f)) (hg : Continuous (Function.uncurry g)) :
    finiteCutoffMomentumPolarInverseFourier hbar P (fun p θ => f p θ - g p θ) r =
      finiteCutoffMomentumPolarInverseFourier hbar P f r -
        finiteCutoffMomentumPolarInverseFourier hbar P g r := by
  let a (p θ : ℝ) := (p : ℂ) * Complex.exp (Complex.I *
    ((dotProduct (polarPoint2D p θ) r / hbar : ℝ) : ℂ))
  have hc (k : ℝ → ℝ → ℂ) (hk : Continuous (Function.uncurry k)) :
      Continuous (Function.uncurry fun p θ => a p θ * k p θ) :=
    continuous_polarFourierIntegrand hbar r k hk
  have houter (k : ℝ → ℝ → ℂ) (hk : Continuous (Function.uncurry k)) :
      IntervalIntegrable (fun p => ∫ θ in (0 : ℝ)..2 * Real.pi, a p θ * k p θ)
        volume 0 P :=
    (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (hc k hk)
      0 (2 * Real.pi)).intervalIntegrable _ _
  have hfg : Continuous (Function.uncurry fun p θ => f p θ - g p θ) := hf.sub hg
  rw [finiteCutoffMomentumPolarInverseFourier_eq_integral _ _ _ _ hfg,
    finiteCutoffMomentumPolarInverseFourier_eq_integral _ _ _ _ hf,
    finiteCutoffMomentumPolarInverseFourier_eq_integral _ _ _ _ hg, ← mul_sub]
  congr 1
  rw [← intervalIntegral.integral_sub (houter f hf) (houter g hg)]
  apply intervalIntegral.integral_congr
  intro p _
  simp only [mul_sub]
  exact intervalIntegral.integral_sub (f := fun θ => a p θ * f p θ)
    (g := fun θ => a p θ * g p θ)
    (((hc f hf).comp (continuous_const.prodMk continuous_id)).intervalIntegrable _ _)
    (((hc g hg).comp (continuous_const.prodMk continuous_id)).intervalIntegrable _ _)

/-- The Fourier phase has modulus one, so the same integrable radial envelope controls
every displacement. The prefactor includes the full angular measure. -/
theorem norm_finiteCutoffMomentumPolarInverseFourier_le_radialIntegral
    (hbar P : ℝ) [NeZero hbar] (f : ℝ → ℝ → ℂ) (b : ℝ → ℝ) (r : Fin 2 → ℝ)
    (hP : 0 ≤ P) (hc : Continuous (Function.uncurry f))
    (hb : IntervalIntegrable (fun p => p * b p) volume 0 P)
    (hf : ∀ p ∈ Set.Icc 0 P, ∀ θ : ℝ, ‖f p θ‖ ≤ b p) :
    ‖finiteCutoffMomentumPolarInverseFourier hbar P f r‖ ≤
      fullAngleMomentumMeasurePrefactor hbar * ∫ p in (0 : ℝ)..P, p * b p := by
  let g (p θ : ℝ) := ((p : ℂ) * Complex.exp
    (Complex.I * ((dotProduct (polarPoint2D p θ) r / hbar : ℝ) : ℂ))) * f p θ
  have hg : Continuous (Function.uncurry g) := continuous_polarFourierIntegrand hbar r f hc
  have _hθ (p : ℝ) : IntervalIntegrable (g p) volume 0 (2 * Real.pi) :=
    (hg.comp (continuous_const.prodMk continuous_id)).intervalIntegrable _ _
  have _hr := (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (μ := volume) hg 0 (2 * Real.pi)).intervalIntegrable (μ := volume) 0 P
  have hμ : 0 ≤ momentumMeasurePrefactor hbar := by unfold momentumMeasurePrefactor; positivity
  have ha (p : ℝ) (hp : p ∈ Set.Ioc 0 P) :
      ‖∫ θ in (0 : ℝ)..2 * Real.pi, g p θ‖ ≤ (2 * Real.pi) * (p * b p) := by
    have h := intervalIntegral.norm_integral_le_of_norm_le_const (f := g p)
      (a := (0 : ℝ)) (b := 2 * Real.pi) (C := p * b p) (by
        intro θ _
        simp only [g, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hp.1.le,
          Complex.norm_exp_I_mul_ofReal, mul_one]
        exact mul_le_mul_of_nonneg_left (hf p ⟨hp.1.le, hp.2⟩ θ) hp.1.le)
    simpa only [sub_zero, abs_of_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) Real.pi_pos.le),
      mul_comm (p * b p)] using h
  have hr : ‖∫ p in (0 : ℝ)..P, ∫ θ in (0 : ℝ)..2 * Real.pi, g p θ‖ ≤
      (2 * Real.pi) * ∫ p in (0 : ℝ)..P, p * b p := by
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.norm_integral_le_of_norm_le hP (.of_forall ha) (hb.const_mul _)
  rw [finiteCutoffMomentumPolarInverseFourier_eq_integral _ _ _ _ hc]
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hμ]
  apply (mul_le_mul_of_nonneg_left hr hμ).trans_eq
  unfold fullAngleMomentumMeasurePrefactor
  ring


end

end Transport
end QuantumTheory
