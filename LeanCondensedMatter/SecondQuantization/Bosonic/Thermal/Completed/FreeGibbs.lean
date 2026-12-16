import LeanCondensedMatter.SecondQuantization.Bosonic.CompletedSpace.Basic
import LeanCondensedMatter.SecondQuantization.Bosonic.Thermal.BoltzmannSummability
import LeanCondensedMatter.SecondQuantization.Common.CompletedSpace.Heat
import LeanCondensedMatter.SecondQuantization.Common.Thermal.PartitionFunction
import LeanCondensedMatter.SecondQuantization.Common.Thermal.GrandCanonical
import LeanCondensedMatter.QuantumTheory.Gibbs.HeatOperator
import LeanCondensedMatter.SecondQuantization.Bosonic.Thermal.GrandCanonicalGibbs

set_option linter.style.header false

/-!
# Completed free-boson heat and Gibbs operators

At positive inverse temperature, nonnegative energies give a contraction of norm one.
Summable grand-canonical weights force positive shifted energies and identify the
algebraic partition sum with the completed heat trace of `H₀ − μN`. The normalized
density belongs to `Common.grandCanonicalGibbsDensityOperator`.
-/

namespace SecondQuantization
namespace Bosonic

open QuantumTheory
open ContinuousLinearMap

noncomputable section

variable {Mode : Type*}

/-- The bounded completed free-boson heat operator `exp (-β H₀)`. -/
noncomputable def completedFreeHeatOperator
    (ε : Mode → ℝ) (β : ℝ) (hβ : 0 < β) (hε : ∀ i, 0 ≤ ε i) :
    CompletedFockSpace Mode →L[ℂ] CompletedFockSpace Mode :=
  Common.completedDiagonalHeatOperator (freeEigenvalue ε) β 0 hβ
    (freeEigenvalue_nonneg ε hε)

@[simp]
theorem completedFreeHeatOperator_basisState
    (ε : Mode → ℝ) (β : ℝ) (hβ : 0 < β) (hε : ∀ i, 0 ≤ ε i)
    (n : Occupation Mode) :
    completedFreeHeatOperator ε β hβ hε (completedBasisState n) =
      (Real.exp (-β * freeEigenvalue ε n) : ℂ) • completedBasisState n := by
  simpa [completedFreeHeatOperator, completedBasisState] using
    (Common.completedDiagonalHeatOperator_basisState
      (freeEigenvalue ε) β 0 hβ (freeEigenvalue_nonneg ε hε) n)

/-- The vacuum saturates the heat-operator contraction bound, even for an empty mode type. -/
theorem norm_completedFreeHeatOperator
    (ε : Mode → ℝ) (β : ℝ) (hβ : 0 < β) (hε : ∀ i, 0 ≤ ε i) :
    ‖completedFreeHeatOperator ε β hβ hε‖ = 1 := by
  apply le_antisymm
  · simpa [completedFreeHeatOperator] using
      (Common.norm_completedDiagonalHeatOperator_le
        (freeEigenvalue ε) β 0 hβ (freeEigenvalue_nonneg ε hε))
  · have hv := completedOccupationHilbertBasis.orthonormal.1 (0 : Occupation Mode)
    rw [completedOccupationHilbertBasis_apply] at hv
    simpa [freeEigenvalue_eq_finsupp_sum, hv] using
      (completedFreeHeatOperator ε β hβ hε).le_opNorm (completedBasisState 0)

/-- Trace class is equivalent to occupation summability, not merely boundedness.
Combine with `eigenbasisGibbsSummable_freeEigenvalue_iff` for the one-particle
criterion in Dereziński, arXiv:math-ph/0511030, §11, (95)–(96) and §11.1. -/
theorem completedFreeHeatOperator_isTraceClass_iff
    (ε : Mode → ℝ) (β : ℝ) (hβ : 0 < β) (hε : ∀ i, 0 ≤ ε i) :
    IsTraceClass (completedFreeHeatOperator ε β hβ hε) ↔
      EigenbasisGibbsSummable (freeEigenvalue ε) β := by
  rw [isTraceClass_iff_summable_diagonal_weights
    completedOccupationHilbertBasis
    (fun n => (eigenbasisBoltzmannWeight (freeEigenvalue ε) β n : ℂ)) (by
      intro n
      rw [completedOccupationHilbertBasis_apply, completedFreeHeatOperator_basisState]
      rfl)]
  simp [EigenbasisGibbsSummable]

/-- For `β > 0`, grand-canonical summability suffices to identify the two traces.
The empty mode set still has a vacuum; no finite-mode assumption is needed. -/
theorem grandCanonicalAlgebraicPartition_eq_completedFreeHeatOperator_trace
    (ε : Mode → ℝ) (β μ : ℝ) (hβ : 0 < β)
    (hsum : EigenbasisGibbsSummable
      (Common.grandCanonicalEnergy (Config := Occupation Mode) ε μ) β) :
    let hs := (Common.grandCanonicalGibbsSummable_iff_shifted
      (Config := Occupation Mode) ε β μ).mp hsum
    let hg : ∀ i, 0 ≤ ε i - μ := fun i =>
      ((mul_pos_iff_of_pos_left hβ).mp
        (((eigenbasisGibbsSummable_grandCanonicalEnergy_iff ε β μ).mp hsum).1 i)).le
    grandCanonicalAlgebraicPartition ε β μ =
      ((completedFreeHeatOperator_isTraceClass_iff (fun i => ε i - μ) β hβ hg).2 hs).trace := by
  intro hs hg
  rw [grandCanonicalAlgebraicPartition_eq_coe_grandCanonicalPartitionFunction,
    Common.grandCanonicalPartitionFunction_eq_shifted]
  exact (heatTrace_eq_eigenbasisPartitionFunction_of_basis_action
    (completedFreeHeatOperator (fun i => ε i - μ) β hβ hg)
    ((completedFreeHeatOperator_isTraceClass_iff _ β hβ hg).2 hs)
    completedOccupationHilbertBasis (freeEigenvalue (fun i => ε i - μ)) β
    (fun n => by
      rw [completedOccupationHilbertBasis_apply, completedFreeHeatOperator_basisState]
      rfl)).symm

end
end Bosonic
end SecondQuantization
