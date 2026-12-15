import LeanCondensedMatter.SecondQuantization.Bosonic.CompletedSpace.Basic
import LeanCondensedMatter.SecondQuantization.Bosonic.Thermal.BoltzmannSummability
import LeanCondensedMatter.SecondQuantization.Common.CompletedSpace.Heat
import LeanCondensedMatter.SecondQuantization.Common.Thermal.GrandCanonical
import LeanCondensedMatter.QuantumTheory.Gibbs.HeatOperator
import LeanCondensedMatter.SecondQuantization.Bosonic.Thermal.GrandCanonicalGibbs

set_option linter.style.header false

/-!
# Completed free-boson heat and Gibbs operators

For arbitrary bosonic mode types, nonnegative one-particle energies define the bounded
physical heat operator exp(-βH). When its occupation weights are summable, its trace
and normalized operator coincide with the explicit-μ grand-canonical construction
in Common.Thermal at μ = 0. The grand-canonical density for arbitrary μ is owned
directly by Common.grandCanonicalGibbsDensityOperator: there is no silent μ = 0
bosonic density constructor or second normalization implementation here.
No bounded bosonic ladder operator is introduced.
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

/-- The trace of the physical free heat operator is the explicit grand-canonical
partition function specialized to zero chemical potential. -/
theorem completedFreeHeatOperator_trace_eq_grandCanonicalPartitionFunction_zero
    (ε : Mode → ℝ) (β : ℝ) (hβ : 0 < β) (hε : ∀ i, 0 ≤ ε i)
    (hsum : EigenbasisGibbsSummable (freeEigenvalue ε) β) :
    ((completedFreeHeatOperator_isTraceClass_iff ε β hβ hε).2 hsum).trace =
      (Common.grandCanonicalPartitionFunction (Config := Occupation Mode) ε β 0 : ℂ) := by
  rw [Common.grandCanonicalPartitionFunction,
    show Common.grandCanonicalEnergy (Config := Occupation Mode) ε 0 =
      freeEigenvalue ε from by
        funext n
        simp [Common.grandCanonicalEnergy, freeEigenvalue]]
  exact heatTrace_eq_eigenbasisPartitionFunction_of_basis_action
    (completedFreeHeatOperator ε β hβ hε)
    ((completedFreeHeatOperator_isTraceClass_iff ε β hβ hε).2 hsum)
    completedOccupationHilbertBasis (freeEigenvalue ε) β
    (fun n => by
      rw [completedOccupationHilbertBasis_apply, completedFreeHeatOperator_basisState]
      rfl)

/-- The grand-canonical algebraic trace equals the actual trace of the
completed free heat operator for the grand-canonical generator
`K = H - μ N̂`. This identifies the occupation-trace
and completed trace-class normalizations at arbitrary explicit μ. -/
theorem grandCanonicalAlgebraicPartition_eq_completedFreeHeatOperator_trace
    (ε : Mode → ℝ) (β μ : ℝ) (hβ : 0 < β)
    (hgap : ∀ i, 0 ≤ ε i - μ)
    (hsum : EigenbasisGibbsSummable
      (Common.grandCanonicalEnergy (Config := Occupation Mode) ε μ) β) :
    grandCanonicalAlgebraicPartition ε β μ =
      ((completedFreeHeatOperator_isTraceClass_iff (fun i => ε i - μ) β hβ hgap).2
        ((Common.grandCanonicalGibbsSummable_iff_shifted
          (Config := Occupation Mode) ε β μ).1 hsum)).trace := by
  rw [grandCanonicalAlgebraicPartition_eq_coe_grandCanonicalPartitionFunction]
  have hshift := completedFreeHeatOperator_trace_eq_grandCanonicalPartitionFunction_zero
    (fun i => ε i - μ) β hβ hgap
    ((Common.grandCanonicalGibbsSummable_iff_shifted
      (Config := Occupation Mode) ε β μ).1 hsum)
  rw [hshift]
  simp only [Common.grandCanonicalPartitionFunction_eq_shifted, sub_zero]

end
end Bosonic
end SecondQuantization
