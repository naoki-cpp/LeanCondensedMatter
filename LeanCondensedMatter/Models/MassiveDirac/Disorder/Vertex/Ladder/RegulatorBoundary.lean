import LeanCondensedMatter.Math.OperatorTheory.MatrixInverse
import LeanCondensedMatter.Models.MassiveDirac.Disorder.Vertex.BornDyson.RegulatorBoundaryIntegral
import LeanCondensedMatter.Transport.Disorder.InPlaneLadder
import LeanCondensedMatter.Math.LinearAlgebra.Matrix.FinTwoCharpoly

set_option linter.style.header false

/-!
# External-regulator boundary of the Born-Dyson ladder

At fixed positive disorder and finite cutoff, the integrated current-rung boundary determines the
zero-broadening boundary of the canonical in-plane ladder. The only additional analytic condition is
nonvanishing of the boundary determinant of `I - L`; no disorder-strength or ultraviolet limit is
taken here.

The repository orientation remains `[[X,-Y],[Y,X]]`, corresponding to `Gᴿ Γ Gᴬ`.
-/

namespace QuantumTheory.Models.MassiveDirac

noncomputable section

open QuantumTheory.Transport

open Filter

/-- Zero-broadening boundary of the determinant of the normalized in-plane Born-Dyson ladder. -/
noncomputable def finiteCutoffContinuumBornDysonLadderDeterminantZeroBroadeningBoundary
    (v m probeEnergy disorderStrength hbar pMax : ℝ) : ℂ :=
  (1 - Matrix.planarRotationBlock (finiteCutoffContinuumBornDysonCurrentRungVectorZeroBroadeningBoundary
      v m probeEnergy disorderStrength hbar pMax)).det

/-- Canonical zero-broadening boundary of the solved in-plane ladder for a bare `σₓ` source. -/
noncomputable def finiteCutoffContinuumBornDysonLadderSolvedVectorZeroBroadeningBoundary
    (v m probeEnergy disorderStrength hbar pMax : ℝ) : Fin 2 → ℂ :=
  inPlaneLadderSolvedVector
    (finiteCutoffContinuumBornDysonCurrentRungVectorZeroBroadeningBoundary
      v m probeEnergy disorderStrength hbar pMax)

/-- The finite-`η` ladder determinant converges to its fixed-disorder zero-broadening boundary. -/
theorem tendsto_finiteCutoffContinuumBornDysonLadderDeterminant_broadening_zero_of_boundary_realRenormalization_lt_one
    (regime : FixedCutoffMetallicBornRegime)
    (hrenorm :
      finiteCutoffContinuumBornBoundaryRealRenormalization
        regime.v regime.m regime.probeEnergy regime.disorderStrength regime.hbar regime.pMax < 1) :
    Tendsto
      (fun broadening : ℝ =>
        (1 - Matrix.planarRotationBlock (finiteCutoffContinuumBornDysonCurrentRungVector
            regime.v regime.m regime.probeEnergy broadening regime.disorderStrength regime.hbar regime.pMax)).det)
      (nhdsWithin 0 (Set.Ioi 0))
      (nhds
        (finiteCutoffContinuumBornDysonLadderDeterminantZeroBroadeningBoundary
          regime.v regime.m regime.probeEnergy regime.disorderStrength regime.hbar regime.pMax)) := by
  have hrung :=
    tendsto_finiteCutoffContinuumBornDysonCurrentRungVector_broadening_zero_of_boundary_realRenormalization_lt_one
      regime hrenorm
  simpa [finiteCutoffContinuumBornDysonLadderDeterminantZeroBroadeningBoundary] using
    Matrix.tendsto_det_one_sub_planarRotationBlock hrung

/-- A nonzero boundary determinant implies invertibility of the shifted finite-`η` ladder operator for all sufficiently small
positive broadenings. -/
theorem eventually_isUnit_finiteCutoffContinuumBornDysonLadderShift_broadening_zero_of_boundary_realRenormalization_lt_one
    (regime : FixedCutoffMetallicBornRegime)
    (hrenorm :
      finiteCutoffContinuumBornBoundaryRealRenormalization
        regime.v regime.m regime.probeEnergy regime.disorderStrength regime.hbar regime.pMax < 1)
    (hdet :
      finiteCutoffContinuumBornDysonLadderDeterminantZeroBroadeningBoundary
        regime.v regime.m regime.probeEnergy regime.disorderStrength regime.hbar regime.pMax ≠ 0) :
    ∀ᶠ broadening : ℝ in nhdsWithin 0 (Set.Ioi 0),
      IsUnit (1 - Matrix.toCLMAlgEquiv (Fin 2) ℂ (Matrix.planarRotationBlock
        (finiteCutoffContinuumBornDysonCurrentRungVector
          regime.v regime.m regime.probeEnergy broadening regime.disorderStrength
          regime.hbar regime.pMax))) := by
  have hdetLimit :=
    tendsto_finiteCutoffContinuumBornDysonLadderDeterminant_broadening_zero_of_boundary_realRenormalization_lt_one
      regime hrenorm
  filter_upwards [hdetLimit.eventually_ne hdet] with broadening hbroadening
  rw [← map_one (Matrix.toCLMAlgEquiv (Fin 2) ℂ), ← map_sub, isUnit_map_iff,
    Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
  exact hbroadening

/-- The solved in-plane ladder vector converges at fixed disorder whenever the boundary determinant
is nonzero. -/
theorem tendsto_finiteCutoffContinuumBornDysonLadderSolvedVector_broadening_zero_of_boundary_realRenormalization_lt_one
    (regime : FixedCutoffMetallicBornRegime)
    (hrenorm :
      finiteCutoffContinuumBornBoundaryRealRenormalization
        regime.v regime.m regime.probeEnergy regime.disorderStrength regime.hbar regime.pMax < 1)
    (hdet :
      finiteCutoffContinuumBornDysonLadderDeterminantZeroBroadeningBoundary
        regime.v regime.m regime.probeEnergy regime.disorderStrength regime.hbar regime.pMax ≠ 0) :
    Tendsto
      (fun broadening : ℝ =>
        finiteCutoffContinuumBornDysonLadderSolvedVector
          regime.v regime.m regime.probeEnergy broadening regime.disorderStrength regime.hbar regime.pMax)
      (nhdsWithin 0 (Set.Ioi 0))
      (nhds
        (finiteCutoffContinuumBornDysonLadderSolvedVectorZeroBroadeningBoundary
          regime.v regime.m regime.probeEnergy regime.disorderStrength regime.hbar regime.pMax)) := by
  have hrung :=
    tendsto_finiteCutoffContinuumBornDysonCurrentRungVector_broadening_zero_of_boundary_realRenormalization_lt_one
      regime hrenorm
  have hdet' :
      (1 - Matrix.planarRotationBlock (finiteCutoffContinuumBornDysonCurrentRungVectorZeroBroadeningBoundary
          regime.v regime.m regime.probeEnergy regime.disorderStrength regime.hbar regime.pMax)).det ≠ 0 := by
    simpa [finiteCutoffContinuumBornDysonLadderDeterminantZeroBroadeningBoundary] using hdet
  simp only [finiteCutoffContinuumBornDysonLadderSolvedVector,
    finiteCutoffContinuumBornDysonLadderSolvedVectorZeroBroadeningBoundary,
    inPlaneLadderSolvedVector]
  refine Matrix.tendsto_inv_mulVec (tendsto_const_nhds.sub ?_) tendsto_const_nhds hdet'
  exact Matrix.continuous_planarRotationBlock.continuousAt.tendsto.comp hrung

end

end QuantumTheory.Models.MassiveDirac
