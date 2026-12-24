import LeanCondensedMatter.Models.MassiveDirac.Conductivity.FiniteBroadeningBornLadder
import LeanCondensedMatter.Models.MassiveDirac.Streda.BornLadder.LongitudinalZeroBroadeningIntegral
import LeanCondensedMatter.Models.MassiveDirac.Streda.BornLadder.HallZeroBroadeningIntegral
import LeanCondensedMatter.Models.MassiveDirac.Streda.BornLadder.Radial
import LeanCondensedMatter.Models.MassiveDirac.TransportDomain

set_option linter.style.header false

/-!
# Fixed-cutoff Born–Dyson surface conductivity at zero broadening

The longitudinal and ordered xy momentum integrals share a physical normalization.
Planar isotropy supplies the other entries before the Hall projection. The limit
holds at fixed positive disorder under the stated renormalization and ladder bounds.
-/

namespace QuantumTheory.Models.MassiveDirac.FiniteCutoffBornDyson

noncomputable section

open Filter QuantumTheory.Transport

/-- The finite-broadening dressed Středa conductivity tensor has the planar-isotropic
component structure proved by the angular and radial response identities. -/
theorem surfaceTensor_isPlanarIsotropic
    (e v m probeEnergy broadening disorderStrength hbar pMax : ℝ) :
    (surfaceTensor e v m probeEnergy broadening disorderStrength hbar pMax).IsPlanarIsotropic := by
  constructor
  · simp [surfaceTensor,
      finiteCutoffContinuumBornDysonRetardedAdvancedDressedSurfaceMomentumIntegral_yy_eq_xx]
  · simp [surfaceTensor,
      finiteCutoffContinuumBornDysonRetardedAdvancedDressedSurfaceMomentumIntegral_yx_eq_neg_xy]

/-- Zero-width RA surface tensor. Both independent entries include the momentum measure. -/
def surfaceBoundary (e v m probeEnergy disorderStrength hbar pMax : ℝ) : ConductivityTensor (Fin 2) where
  component :=
    let c : ℂ := (bastinStredaConductivityNormalization hbar (momentumMeasurePrefactor hbar) : ℝ)
    let xx := c *
      finiteCutoffContinuumBornDysonLongitudinalRetardedAdvancedDressedSurfaceMomentumIntegralZeroBroadeningBoundary
        e v m probeEnergy disorderStrength hbar pMax
    let xy := c *
      finiteCutoffContinuumBornDysonOrderedXYRetardedAdvancedDressedSurfaceMomentumIntegralZeroBroadeningBoundary
        e v m probeEnergy disorderStrength hbar pMax
    !![xx, xy; -xy, xx]

/-- All four components converge as η → 0⁺ at fixed disorder and cutoff. -/
theorem tendsto_surfaceTensor_component (i j : Fin 2) (e : ℝ) (r : FixedCutoffMetallicBornRegime)
    (hrenorm : finiteCutoffContinuumBornBoundaryRealRenormalization
      r.v r.m r.probeEnergy r.disorderStrength r.hbar r.pMax < 1)
    (hdet : finiteCutoffContinuumBornDysonLadderDeterminantZeroBroadeningBoundary
      r.v r.m r.probeEnergy r.disorderStrength r.hbar r.pMax ≠ 0) :
    Tendsto (fun η =>
      (surfaceTensor e r.v r.m r.probeEnergy η r.disorderStrength r.hbar r.pMax).component i j)
      (nhdsWithin 0 (Set.Ioi 0))
      (nhds ((surfaceBoundary e r.v r.m r.probeEnergy r.disorderStrength r.hbar r.pMax).component
        i j)) := by
  let c : ℂ := (bastinStredaConductivityNormalization r.hbar (momentumMeasurePrefactor r.hbar) : ℝ)
  have hxx :=
    (tendsto_finiteCutoffContinuumBornDysonLongitudinalRetardedAdvancedDressedSurfaceMomentumIntegral_broadening_zero
      e r hrenorm hdet).const_mul c
  have hxy :=
    (tendsto_finiteCutoffContinuumBornDysonOrderedXYRetardedAdvancedDressedSurfaceMomentumIntegral_broadening_zero
      e r hrenorm hdet).const_mul c
  have iso (η : ℝ) := surfaceTensor_isPlanarIsotropic
    e r.v r.m r.probeEnergy η r.disorderStrength r.hbar r.pMax
  fin_cases i <;> fin_cases j
  · exact hxx
  · exact hxy
  · exact hxy.neg.congr' (.of_forall fun η => (iso η).2.symm)
  · exact hxx.congr' (.of_forall fun η => (iso η).1.symm)

end

end QuantumTheory.Models.MassiveDirac.FiniteCutoffBornDyson
