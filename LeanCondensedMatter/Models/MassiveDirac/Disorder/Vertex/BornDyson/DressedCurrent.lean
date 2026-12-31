import LeanCondensedMatter.Math.OperatorTheory.MatrixInverse
import Mathlib.Algebra.GroupWithZero.Units.Basic
import LeanCondensedMatter.Math.LinearAlgebra.Matrix.FinTwoCharpoly
import LeanCondensedMatter.Models.MassiveDirac.Disorder.Vertex.Ladder.RegulatorBoundary
import LeanCondensedMatter.Transport.Disorder.InPlaneLadder
import LeanCondensedMatter.Models.MassiveDirac.Model.Operator

set_option linter.style.header false

/-!
# Born-Dyson dressed current insertion

This module is the response seam for the finite-cutoff finite-broadening Born-Dyson current
vertex. The current-rung implementation owns angular reduction, radial normalization, and the
algebraic ladder solution; this module exposes the source-indexed dressed in-plane coefficient and
its current-operator realization to response consumers.

The coefficient and operator values are total algebraic constructions. Invertibility of the shifted ladder
operator is required for their interpretation as the unique fixed-point vertex. The longitudinal factor is exposed separately for reduced crossed responses; it is not the
full two-component dressed vertex.

The fixed-disorder zero-broadening boundary of the same insertion is owned here as well. No Streda
trace, Gaussian-crossed Fourier kernel, same-side remainder, or conductivity normalization is owned
here.
-/

namespace QuantumTheory.Models.MassiveDirac

noncomputable section

open QuantumTheory.Transport Filter

/-! ## Source-indexed response insertion -/

/-- Source-indexed finite-cutoff finite-`η` Born-Dyson dressed in-plane coefficient vector. -/
noncomputable def finiteCutoffContinuumBornDysonRetardedAdvancedDressedSourceCurrentCoefficientVector
    (source : Fin 2)
    (v m probeEnergy broadening disorderStrength hbar pMax : ℝ) [NeZero hbar] : Fin 2 → ℂ :=
  Matrix.transpose (Matrix.planarRotationBlock
    (finiteCutoffContinuumBornDysonLadderSolvedVector
      v m probeEnergy broadening disorderStrength hbar pMax)) source

/-- Source-indexed finite-cutoff finite-`η` Born-Dyson dressed current insertion. -/
noncomputable def finiteCutoffContinuumBornDysonRetardedAdvancedDressedSourceCurrentOperator
    (source : Fin 2)
    (e v m probeEnergy broadening disorderStrength hbar pMax : ℝ) [NeZero hbar] :
    DiracHilbert →L[ℂ] DiracHilbert :=
  inPlaneCurrentOperator e v
    (finiteCutoffContinuumBornDysonRetardedAdvancedDressedSourceCurrentCoefficientVector
      source v m probeEnergy broadening disorderStrength hbar pMax)

/-! ## Algebraic and physical-fixed-point bridge -/

/-- Both source directions use the rotated inverse action on the first source.
The shifted ladder must be invertible. -/
theorem finiteCutoffContinuumBornDysonRetardedAdvancedDressedSourceCurrentOperator_eq_rotatedResummed
    (source : Fin 2)
    (e v m probeEnergy broadening disorderStrength hbar pMax : ℝ) [NeZero hbar]
    (hd : (1 - Matrix.planarRotationBlock (finiteCutoffContinuumBornDysonCurrentRungVector
      v m probeEnergy broadening disorderStrength hbar pMax)).det ≠ 0) :
    finiteCutoffContinuumBornDysonRetardedAdvancedDressedSourceCurrentOperator
        source e v m probeEnergy broadening disorderStrength hbar pMax =
      inPlaneCurrentOperator e v
        (Matrix.transpose (Matrix.planarRotationBlock
          (Ring.inverse (1 - Matrix.toCLMAlgEquiv (Fin 2) ℂ (Matrix.planarRotationBlock
              (finiteCutoffContinuumBornDysonCurrentRungVector
                v m probeEnergy broadening disorderStrength hbar pMax)))
            (![1, 0] : Fin 2 → ℂ))) source) := by
  rw [finiteCutoffContinuumBornDysonRetardedAdvancedDressedSourceCurrentOperator,
    finiteCutoffContinuumBornDysonRetardedAdvancedDressedSourceCurrentCoefficientVector,
    finiteCutoffContinuumBornDysonLadderSolvedVector,
    inPlaneLadderSolvedVector, ite_eq_left hd, Matrix.inv_mulVec_eq_ringInverse_apply _ _ hd, map_sub, map_one]

@[simp]
theorem finiteCutoffContinuumBornDysonRetardedAdvancedDressedSourceCurrentOperator_zero_disorder
    (source : Fin 2) (e v m probeEnergy broadening hbar pMax : ℝ) [NeZero hbar] :
    finiteCutoffContinuumBornDysonRetardedAdvancedDressedSourceCurrentOperator
      source e v m probeEnergy broadening 0 hbar pMax = currentOperator source e v := by
  fin_cases source <;>
    simp [finiteCutoffContinuumBornDysonRetardedAdvancedDressedSourceCurrentOperator,
      finiteCutoffContinuumBornDysonRetardedAdvancedDressedSourceCurrentCoefficientVector,
      inPlaneCurrentOperator, Matrix.transpose, Matrix.planarRotationBlock,
      Matrix.cons_val_zero, Matrix.cons_val_one]

/-! ## Fixed-disorder zero-broadening insertion -/

/-- Fixed-cutoff zero-broadening boundary of the source-indexed RA dressed current operator. -/
noncomputable def finiteCutoffContinuumBornDysonRetardedAdvancedDressedSourceCurrentOperatorZeroBroadeningBoundary
    (source : Fin 2)
    (e v m probeEnergy disorderStrength hbar pMax : ℝ) [NeZero hbar] :
    DiracHilbert →L[ℂ] DiracHilbert :=
  let solved := finiteCutoffContinuumBornDysonLadderSolvedVectorZeroBroadeningBoundary
    v m probeEnergy disorderStrength hbar pMax
  let dressed := Matrix.transpose (Matrix.planarRotationBlock solved) source
  inPlaneCurrentOperator e v dressed

/-- At fixed positive disorder, every source-indexed RA dressed current approaches the current built
from the solved zero-broadening ladder vector. -/
theorem tendsto_finiteCutoffContinuumBornDysonRetardedAdvancedDressedSourceCurrentOperator_broadening_zero_of_boundary_realRenormalization_lt_one
    (source : Fin 2)
    (e : ℝ) (regime : FixedCutoffMetallicBornRegime)
    (hrenorm :
      finiteCutoffContinuumBornBoundaryRealRenormalization
        regime.v regime.m regime.probeEnergy regime.disorderStrength regime.hbar regime.pMax < 1)
    (hdet :
      finiteCutoffContinuumBornDysonLadderDeterminantZeroBroadeningBoundary
        regime.v regime.m regime.probeEnergy regime.disorderStrength regime.hbar regime.pMax ≠ 0) :
    Tendsto
      (fun broadening : ℝ =>
        finiteCutoffContinuumBornDysonRetardedAdvancedDressedSourceCurrentOperator
          source e regime.v regime.m regime.probeEnergy broadening regime.disorderStrength regime.hbar regime.pMax)
      (nhdsWithin 0 (Set.Ioi 0))
      (nhds
        (finiteCutoffContinuumBornDysonRetardedAdvancedDressedSourceCurrentOperatorZeroBroadeningBoundary
          source e regime.v regime.m regime.probeEnergy regime.disorderStrength regime.hbar regime.pMax)) := by
  have hSolved :=
    tendsto_finiteCutoffContinuumBornDysonLadderSolvedVector_broadening_zero_of_boundary_realRenormalization_lt_one
      regime hrenorm hdet
  have hInsertion : Continuous fun coefficients : (Fin 2 → ℂ) =>
      inPlaneCurrentOperator e regime.v (Matrix.transpose (Matrix.planarRotationBlock coefficients) source) := by
    exact (continuous_inPlaneCurrentOperator e regime.v).comp
      ((continuous_apply source).comp Matrix.continuous_planarRotationBlock.matrix_transpose)
  unfold finiteCutoffContinuumBornDysonRetardedAdvancedDressedSourceCurrentOperator
    finiteCutoffContinuumBornDysonRetardedAdvancedDressedSourceCurrentCoefficientVector
    finiteCutoffContinuumBornDysonRetardedAdvancedDressedSourceCurrentOperatorZeroBroadeningBoundary
  exact (hInsertion.tendsto _).comp hSolved

/-! ## Reduced longitudinal insertion -/

/-- Longitudinal ladder sum for a scalar rung. The pole is excluded from the
resummation and assigned zero for use in limits along nonsingular rungs. -/
def longitudinalLadderFactor (x : ℂ) : ℂ :=
  if 1 - x ≠ 0 then (1 - x)⁻¹ else 0

/-- Convergence to a nonsingular rung ensures eventual invertibility. -/
theorem tendsto_longitudinalLadderFactor {ι : Type*} {l : Filter ι} {r : ι → ℂ} {κ : ℂ}
    (hr : Tendsto r l (nhds κ)) (hk : 1 - κ ≠ 0) :
    Tendsto (fun i => longitudinalLadderFactor (r i)) l (nhds ((1 - κ)⁻¹)) := by
  have hd : Tendsto (fun i => 1 - r i) l (nhds (1 - κ)) := tendsto_const_nhds.sub hr
  have hn := hd.eventually_ne hk
  apply (hd.inv₀ hk).congr'
  exact hn.mono fun _ hi => (ite_eq_left hi).symm

/-- Diagonal finite-`η` ladder factor used by reduced crossed current insertions.

This is `(1 - A)⁻¹` for the longitudinal source-`x` rung. It is intentionally separate from the
full two-component dressed current insertion above.
-/
noncomputable def finiteCutoffContinuumBornDysonRetardedAdvancedLongitudinalCurrentFactor
    (v m probeEnergy broadening disorderStrength hbar pMax : ℝ) [NeZero hbar] : ℂ :=
  longitudinalLadderFactor (finiteCutoffContinuumBornDysonCurrentRungVector
    v m probeEnergy broadening disorderStrength hbar pMax 0)

@[simp]
theorem finiteCutoffContinuumBornDysonRetardedAdvancedLongitudinalCurrentFactor_zero_disorder
    (v m probeEnergy broadening hbar pMax : ℝ) [NeZero hbar] :
    finiteCutoffContinuumBornDysonRetardedAdvancedLongitudinalCurrentFactor
      v m probeEnergy broadening 0 hbar pMax = 1 := by
  have hzero : finiteCutoffContinuumBornDysonCurrentRungVector
      v m probeEnergy broadening 0 hbar pMax 0 = 0 := by
    simp [finiteCutoffContinuumBornDysonCurrentRungVector]
  rw [finiteCutoffContinuumBornDysonRetardedAdvancedLongitudinalCurrentFactor, hzero]
  simp [longitudinalLadderFactor]

end

end QuantumTheory.Models.MassiveDirac
