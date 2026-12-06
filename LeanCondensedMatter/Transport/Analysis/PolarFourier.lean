import LeanCondensedMatter.Math.Analysis.Fourier.PolarRadialKernels.Core
import LeanCondensedMatter.Transport.Analysis.ContinuumMeasure
import Mathlib.Analysis.Complex.Exponential
import Mathlib.LinearAlgebra.Matrix.DotProduct

set_option linter.style.header false

/-!
# Physical momentum Fourier phases and polar transform

The Cartesian phase is defined for arbitrary finite dimension. The two-dimensional
angular Fourier–Bessel kernel and its analytic identities are provided by
`Analysis.Fourier.PolarRadialKernels.Core`. This physical adapter relates polar
momenta to Cartesian Fourier phases and defines the finite-cutoff transform
with the continuum momentum measure `d²p / (2πℏ)²`.
-/

namespace QuantumTheory

open AngularHarmonics
namespace Transport

open PolarRadialKernels

noncomputable section

open MeasureTheory
open scoped Interval ComplexConjugate

/-- Physical finite-dimensional Fourier phase `exp(i p·r / ℏ)` in Cartesian coordinates. -/
def physicalMomentumFourierPhase {n : ℕ}
    (hbar : ℝ) (momentum position : Fin n → ℝ) : ℂ :=
  Complex.exp
    (Complex.I * ((((dotProduct momentum position) / hbar : ℝ) : ℂ)))

/-- The physical polar Fourier phase at a polar real-space point depends only on the angular
difference `θ - φ`. -/
theorem physicalMomentumFourierPhase_polarPoint2D
    (hbar p θ radius angle : ℝ) :
    physicalMomentumFourierPhase hbar (polarPoint2D p θ) (polarPoint2D radius angle) =
      polarFourierRadialPhase (p * radius / hbar) (θ - angle) := by
  unfold physicalMomentumFourierPhase polarFourierRadialPhase
  rw [dotProduct_polarPoint2D]
  apply congrArg Complex.exp
  push_cast
  ring_nf

/-- Finite-cutoff polar Fourier transform of a complex scalar momentum field with the physical
momentum measure `d²p / (2πℏ)²` included exactly once. -/
noncomputable def finiteCutoffPhysicalMomentumPolarFourier
    (hbar pMax : ℝ) (field : ℝ → ℝ → ℂ) (r : Fin 2 → ℝ) : ℂ :=
  (((momentumMeasurePrefactor hbar : ℝ) : ℂ)) *
    ∫ p in (0 : ℝ)..pMax,
      ∫ θ in (0 : ℝ)..(2 * Real.pi),
        ((p : ℂ) * physicalMomentumFourierPhase hbar (polarPoint2D p θ) r) * field p θ

/-- Finite-cutoff polar Fourier reduction of canonical harmonic coefficients at an arbitrary polar
real-space point. -/
theorem finiteCutoffPhysicalMomentumPolarFourier_polarPoint2D_harmonics
    (hbar pMax radius angle : ℝ) (coefficients : ℝ → AngularHarmonicCoefficients ℂ) :
    finiteCutoffPhysicalMomentumPolarFourier hbar pMax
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
  unfold finiteCutoffPhysicalMomentumPolarFourier
  apply congrArg (((momentumMeasurePrefactor hbar : ℝ) : ℂ) * ·)
  apply intervalIntegral.integral_congr
  intro p _
  simp_rw [physicalMomentumFourierPhase_polarPoint2D]
  exact integral_polarFourierRadialPhase_harmonicCoefficients_shifted (coefficients p)
    (p * radius / hbar) p angle


end

end Transport
end QuantumTheory
