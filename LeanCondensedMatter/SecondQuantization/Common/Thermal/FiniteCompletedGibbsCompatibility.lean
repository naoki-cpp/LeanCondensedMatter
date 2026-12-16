import LeanCondensedMatter.SecondQuantization.Common.CompletedSpace.FiniteCompatibility
import LeanCondensedMatter.QuantumTheory.Gibbs.Eigenbasis
import LeanCondensedMatter.SecondQuantization.Common.Thermal.FiniteGibbsExpectationBridge

set_option linter.style.header false

/-!
# Gibbs compatibility between finite and completed configuration Hilbert spaces

For a finite configuration type, the canonical isometry identifies the algebraic
finite Gibbs expectation with the summability-aware completed Gibbs functional.
The result is independent of particle statistics and the energy function.
-/

namespace SecondQuantization
namespace Common

open QuantumTheory

noncomputable section

variable {Config : Type*} [Fintype Config] [Nonempty Config]

/-- The finite Gibbs expectation of an algebraic observable equals its
completed Gibbs expectation whenever the completed observable extends the
algebraic one on the finite-support core. -/
theorem finiteGibbsExpectation_eq_completed_of_algebraicCore
    (energy : Config → ℝ) (β : ℝ)
    (A : AlgebraicFock Config →ₗ[ℂ] AlgebraicFock Config)
    (T : CompletedFock Config →L[ℂ] CompletedFock Config)
    (hcore : T.toLinearMap.comp algebraicToCompleted =
      algebraicToCompleted.comp A) :
    finiteGibbsExpectation energy β A =
      (eigenbasisGibbsDensityOperator completedHilbertBasis energy β
        (eigenbasisGibbsSummable_of_finite energy β)).expectation T := by
  rw [← completedOperator_eq_transport_of_algebraicCore A T hcore]
  refine eigenbasisGibbsDensityOperator_expectation_transport
    completedHilbertBasis finiteHilbertBasis energy β (eigenbasisGibbsSummable_of_finite energy β)
    completedFiniteHilbertEquiv ?_ (finiteHilbertOperatorAlgEquiv A)
  intro n
  rw [completedHilbertBasis_apply, finiteHilbertBasis_apply, completedFiniteHilbertEquiv_basisState]

end
end Common
end SecondQuantization
