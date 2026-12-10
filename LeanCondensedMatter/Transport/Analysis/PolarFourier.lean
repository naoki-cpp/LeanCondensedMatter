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
          (p : ℂ) *
            (polarFourierZerothAngularKernel (p * radius / hbar) * (coefficients p).constant +
              polarFourierFirstCosineAngularKernel (p * radius / hbar) *
                (((Real.cos angle : ℝ) : ℂ) * (coefficients p).firstCosine +
                  ((Real.sin angle : ℝ) : ℂ) * (coefficients p).firstSine) +
              polarFourierSecondCosineAngularKernel (p * radius / hbar) *
                (((((Real.cos angle : ℝ) : ℂ) ^ 2) -
                    (((Real.sin angle : ℝ) : ℂ) ^ 2)) * (coefficients p).secondCosine +
                  (((Real.cos angle : ℝ) : ℂ) * ((Real.sin angle : ℝ) : ℂ)) *
                    (coefficients p).secondMixed)) := by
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


end

end Transport
end QuantumTheory
