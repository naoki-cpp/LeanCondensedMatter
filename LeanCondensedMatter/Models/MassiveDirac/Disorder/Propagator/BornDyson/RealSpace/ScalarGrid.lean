import LeanCondensedMatter.Models.MassiveDirac.Disorder.Propagator.BornDyson.RealSpace.ScalarGreenFunction
import LeanCondensedMatter.Math.Analysis.Calculus.MidpointRule

set_option linter.style.header false

/-!
# Finite radial grid for the Born–Dyson scalar Green function

For a fixed momentum cutoff `pMax`, the midpoint rule below replaces only the
radial integral by a finite sum. Its denominator is the **existing** finite-cutoff
Born-Dyson denominator, evaluated with self-energy cutoff `pMax`; thus neither
the propagator nor its causal broadening and disorder parameters are replaced.

The Fourier kernel retains `p * radius / hbar`, the radial Jacobian `p`,
and exactly one physical measure factor `momentumMeasurePrefactor hbar`.
The separate executable Python reference grid can approximate both the Born
self-energy integral and this Fourier sum numerically. These finite-grid
definitions do not assert convergence or identify a continuum Hall limit.
-/

namespace QuantumTheory.Models.MassiveDirac

noncomputable section

open QuantumTheory.Transport
open PolarRadialKernels

/-- The *same* physical scalar Green integrand used in the interval integral:
the complex Born-Dyson denominator uses its own fixed `pMax` cutoff. -/
def finiteCutoffBornDysonRadialScalarGridKernel
    (side : SpectralSide)
    (v m probeEnergy broadening disorderStrength hbar pMax radius p : ℝ) [_hbar_ne : NeZero hbar]
    (_hD : finiteCutoffContinuumBornDysonDenominator
      side v m p 0 probeEnergy broadening disorderStrength hbar pMax ≠ 0) : ℂ :=
  (p : ℂ) *
    (finiteCutoffContinuumBornDysonDenominator
      side v m p 0 probeEnergy broadening disorderStrength hbar pMax)⁻¹ *
    polarFourierAngularKernel 0 (p * radius / hbar)

/-- A finite `count`-point quadrature for the actual cutoff-regulated radial
scalar Green function, including the physical `d²p/(2πℏ)²` normalization.
The Born cutoff and radial upper bound are both `pMax`. Nonvanishing is required
only at sampled momenta. A zero cutoff bypasses sampling entirely. -/
def finiteCutoffBornDysonRadialScalarMidpointGrid
    (side : SpectralSide)
    (v m probeEnergy broadening disorderStrength hbar pMax radius : ℝ) [NeZero hbar]
    (count : ℕ)
    (hD : ∀ i : Fin count, pMax ≠ 0 → finiteCutoffContinuumBornDysonDenominator
      side v m (MidpointRule.node 0 pMax i) 0 probeEnergy broadening disorderStrength hbar pMax ≠ 0) :
    ℂ :=
  if count = 0 then 0 else if hp : pMax = 0 then 0 else
    ((momentumMeasurePrefactor hbar : ℝ) : ℂ) *
    ((pMax / (count : ℝ) : ℝ) : ℂ) *
      ∑ index : Fin count,
        finiteCutoffBornDysonRadialScalarGridKernel
          side v m probeEnergy broadening disorderStrength hbar pMax radius
          (MidpointRule.node 0 pMax index) (hD index hp)

/-- No sample points means that the numerical finite-grid value is zero. -/
@[simp] theorem finiteCutoffBornDysonRadialScalarMidpointGrid_zero_count
    (side : SpectralSide)
    (v m probeEnergy broadening disorderStrength hbar pMax radius : ℝ) [NeZero hbar] :
    finiteCutoffBornDysonRadialScalarMidpointGrid
      side v m probeEnergy broadening disorderStrength hbar pMax radius 0 (fun i => Fin.elim0 i) = 0 := by
  rfl

/-- The zero-width cutoff is zero at any grid resolution, regardless of
the value of the complex spectral denominator at the endpoint. -/
@[simp] theorem finiteCutoffBornDysonRadialScalarMidpointGrid_zero_cutoff
    (side : SpectralSide)
    (v m probeEnergy broadening disorderStrength hbar radius : ℝ) [NeZero hbar]
    (count : ℕ) :
    finiteCutoffBornDysonRadialScalarMidpointGrid
      side v m probeEnergy broadening disorderStrength hbar 0 radius count
        (fun _ h => (h rfl).elim) = 0 := by
  simp [finiteCutoffBornDysonRadialScalarMidpointGrid]

end

end QuantumTheory.Models.MassiveDirac
