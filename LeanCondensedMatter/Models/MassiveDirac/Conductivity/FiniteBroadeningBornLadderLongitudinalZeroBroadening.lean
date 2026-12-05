import LeanCondensedMatter.Models.MassiveDirac.Conductivity.FiniteBroadeningBornLadder
import LeanCondensedMatter.Models.MassiveDirac.Streda.BornLadder.LongitudinalZeroBroadeningIntegral
import LeanCondensedMatter.Models.MassiveDirac.TransportDomain

set_option linter.style.header false

/-!
# Zero-broadening longitudinal Born-Dyson Středa conductivity

This module attaches the physical Bastin/Středa conductivity prefactor and continuum momentum
normalization to the fixed-cutoff ordered `xx` Středa momentum-integral zero-broadening boundary.
The response analysis and radial integration remain owned upstream by `MassiveDirac.Streda`.

The disorder strength and cutoff remain fixed. No weak-disorder, ultraviolet, thermodynamic, or
simultaneous limit is taken here.
-/

namespace QuantumTheory.Models.MassiveDirac

noncomputable section

open QuantumTheory.Transport

open Filter QuantumTheory.Transport

/-- Physically normalized fixed-cutoff zero-broadening boundary of the longitudinal ordered `xx`
Born-Dyson Středa surface conductivity. -/
def finiteCutoffContinuumBornDysonLongitudinalRetardedAdvancedDressedSurfaceConductivityZeroBroadeningBoundary
    (e v m probeEnergy disorderStrength hbar pMax : ℝ) : ℂ :=
  ((bastinStredaConductivityNormalization hbar (momentumMeasurePrefactor hbar) : ℝ) : ℂ) *
    finiteCutoffContinuumBornDysonLongitudinalRetardedAdvancedDressedSurfaceMomentumIntegralZeroBroadeningBoundary
      e v m probeEnergy disorderStrength hbar pMax

/-- At fixed positive disorder and finite cutoff, the physically normalized longitudinal ordered
`xx` component of the Born-Dyson Středa conductivity tensor converges to its zero-broadening
boundary. -/
theorem tendsto_finiteCutoffContinuumBornDysonLongitudinalRetardedAdvancedDressedSurfaceConductivity_broadening_zero
    (e : ℝ) (regime : FixedCutoffMetallicBornRegime)
    (hrenorm : finiteCutoffContinuumBornBoundaryRealRenormalization
      regime.v regime.m regime.probeEnergy regime.disorderStrength regime.hbar regime.pMax < 1)
    (hdet : finiteCutoffContinuumBornDysonLadderDeterminantZeroBroadeningBoundary
      regime.v regime.m regime.probeEnergy regime.disorderStrength regime.hbar regime.pMax ≠ 0) :
    Tendsto
      (fun broadening : ℝ =>
        (finiteCutoffContinuumBornDysonRetardedAdvancedDressedSurfaceConductivityTensor
          e regime.v regime.m regime.probeEnergy broadening regime.disorderStrength regime.hbar
            regime.pMax).component 0 0)
      (nhdsWithin 0 (Set.Ioi 0))
      (nhds
        (finiteCutoffContinuumBornDysonLongitudinalRetardedAdvancedDressedSurfaceConductivityZeroBroadeningBoundary
          e regime.v regime.m regime.probeEnergy regime.disorderStrength regime.hbar regime.pMax)) := by
  have h :=
    tendsto_finiteCutoffContinuumBornDysonLongitudinalRetardedAdvancedDressedSurfaceMomentumIntegral_broadening_zero
      e regime
      hrenorm hdet
  simpa [
    finiteCutoffContinuumBornDysonRetardedAdvancedDressedSurfaceConductivityTensor,
    finiteCutoffContinuumBornDysonLongitudinalRetardedAdvancedDressedSurfaceConductivityZeroBroadeningBoundary] using
    h.const_mul (((bastinStredaConductivityNormalization regime.hbar (momentumMeasurePrefactor regime.hbar) : ℝ) : ℂ))

end

end QuantumTheory.Models.MassiveDirac
