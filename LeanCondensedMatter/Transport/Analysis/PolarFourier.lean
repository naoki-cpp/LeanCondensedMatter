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
The physical interpretation takes `ℏ ≠ 0` and a nonnegative cutoff; the interval
integral is defined algebraically for all real parameters.
-/

namespace QuantumTheory

open AngularHarmonics
namespace Transport

open PolarRadialKernels

noncomputable section

open MeasureTheory
open scoped Interval ComplexConjugate

/-- Finite-cutoff inverse Fourier integral of a complex momentum field in polar coordinates,
including the momentum measure `d²p / (2πℏ)²` exactly once. -/
noncomputable def finiteCutoffMomentumPolarInverseFourier
    (hbar pMax : ℝ) (field : ℝ → ℝ → ℂ) (r : Fin 2 → ℝ) : ℂ :=
  (((momentumMeasurePrefactor hbar : ℝ) : ℂ)) *
    ∫ p in (0 : ℝ)..pMax,
      ∫ θ in (0 : ℝ)..(2 * Real.pi),
        ((p : ℂ) * Complex.exp
          (Complex.I * (((dotProduct (polarPoint2D p θ) r / hbar : ℝ) : ℂ)))) * field p θ

/-- Inverse Fourier integral of angular harmonic coefficients at an arbitrary polar
position, reduced to the zeroth, first and second angular kernels. -/
theorem finiteCutoffMomentumPolarInverseFourier_polarPoint2D_harmonics
    (hbar pMax radius angle : ℝ) (coefficients : ℝ → AngularHarmonicCoefficients ℂ) :
    finiteCutoffMomentumPolarInverseFourier hbar pMax
        (fun p θ => (coefficients p).eval θ) (polarPoint2D radius angle) =
      (((momentumMeasurePrefactor hbar : ℝ) : ℂ)) *
        ∫ p in (0 : ℝ)..pMax,
          (p : ℂ) * polarFourierHarmonicKernel (coefficients p) (p * radius / hbar) angle := by
  unfold finiteCutoffMomentumPolarInverseFourier
  apply congrArg (((momentumMeasurePrefactor hbar : ℝ) : ℂ) * ·)
  apply intervalIntegral.integral_congr
  intro p _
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
  exact integral_polarFourierRadialPhase_harmonicCoefficients_shifted (coefficients p)
    (p * radius / hbar) p angle


/-- Subtraction commutes with the finite polar Fourier integral for continuous symbols.
Both the angular integrals and the integrated radial functions are integrable on the
finite intervals; no linearity of an undefined Bochner integral is used. -/
theorem finiteCutoffMomentumPolarInverseFourier_sub
    (hbar P : ℝ) (r : Fin 2 → ℝ) (f g : ℝ → ℝ → ℂ)
    (hf : Continuous (Function.uncurry f)) (hg : Continuous (Function.uncurry g)) :
    finiteCutoffMomentumPolarInverseFourier hbar P (fun p θ => f p θ - g p θ) r =
      finiteCutoffMomentumPolarInverseFourier hbar P f r -
        finiteCutoffMomentumPolarInverseFourier hbar P g r := by
  let a (p θ : ℝ) := (p : ℂ) * Complex.exp (Complex.I *
    ((dotProduct (polarPoint2D p θ) r / hbar : ℝ) : ℂ))
  have ha : Continuous (Function.uncurry a) := by
    simp only [a, dotProduct, Fin.sum_univ_two, polarPoint2D,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    fun_prop
  let F p θ := a p θ * f p θ
  let G p θ := a p θ * g p θ
  have hcF : Continuous (Function.uncurry F) := ha.mul hf
  have hcG : Continuous (Function.uncurry G) := ha.mul hg
  have hinner (p : ℝ) :
      (∫ θ in (0 : ℝ)..2 * Real.pi, a p θ * (f p θ - g p θ)) =
        (∫ θ in (0 : ℝ)..2 * Real.pi, F p θ) - (∫ θ in (0 : ℝ)..2 * Real.pi, G p θ) := by
    simp only [mul_sub]
    exact intervalIntegral.integral_sub
      ((hcF.comp (continuous_const.prodMk continuous_id)).intervalIntegrable _ _)
      ((hcG.comp (continuous_const.prodMk continuous_id)).intervalIntegrable _ _)
  have hF : Continuous fun p => ∫ θ in (0 : ℝ)..2 * Real.pi, F p θ :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hcF _ _
  have hG : Continuous fun p => ∫ θ in (0 : ℝ)..2 * Real.pi, G p θ :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hcG _ _
  change (momentumMeasurePrefactor hbar : ℂ) *
      (∫ p in (0 : ℝ)..P, ∫ θ in (0 : ℝ)..2 * Real.pi, a p θ * (f p θ - g p θ)) =
    (momentumMeasurePrefactor hbar : ℂ) * (∫ p in (0 : ℝ)..P, ∫ θ in (0 : ℝ)..2 * Real.pi, F p θ) -
    (momentumMeasurePrefactor hbar : ℂ) * (∫ p in (0 : ℝ)..P, ∫ θ in (0 : ℝ)..2 * Real.pi, G p θ)
  simp_rw [hinner]
  rw [intervalIntegral.integral_sub (hF.intervalIntegrable _ _) (hG.intervalIntegrable _ _), mul_sub]

/-- The Fourier phase has modulus one, so the same integrable radial envelope controls
every displacement. The prefactor includes the full angular measure. -/
theorem norm_finiteCutoffMomentumPolarInverseFourier_le_radialIntegral
    (hbar P : ℝ) (f : ℝ → ℝ → ℂ) (b : ℝ → ℝ) (r : Fin 2 → ℝ)
    (hP : 0 ≤ P) (hb : IntervalIntegrable (fun p => p * b p) volume 0 P)
    (hf : ∀ p ∈ Set.Icc 0 P, ∀ θ : ℝ, ‖f p θ‖ ≤ b p) :
    ‖finiteCutoffMomentumPolarInverseFourier hbar P f r‖ ≤
      fullAngleMomentumMeasurePrefactor hbar * ∫ p in (0 : ℝ)..P, p * b p := by
  let g (p θ : ℝ) := ((p : ℂ) * Complex.exp
    (Complex.I * ((dotProduct (polarPoint2D p θ) r / hbar : ℝ) : ℂ))) * f p θ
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
  change ‖(momentumMeasurePrefactor hbar : ℂ) * _‖ ≤ _
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hμ]
  apply (mul_le_mul_of_nonneg_left hr hμ).trans_eq
  unfold fullAngleMomentumMeasurePrefactor
  ring


end

end Transport
end QuantumTheory
