import LeanCondensedMatter.QuantumTheory.Gibbs.Eigenbasis
import LeanCondensedMatter.SecondQuantization.Common.Algebra.FiniteHilbertOperator
import LeanCondensedMatter.SecondQuantization.Common.Thermal.FiniteGibbsExpectationBridge
import LeanCondensedMatter.SecondQuantization.Common.Thermal.PartitionFunction
import LeanCondensedMatter.SecondQuantization.Common.Thermal.Occupation
import LeanCondensedMatter.SecondQuantization.Fermionic.Algebra.AlgebraicFock.OccupationFieldEquivalence
import LeanCondensedMatter.SecondQuantization.Fermionic.Algebra.FiniteHilbertCreationAnnihilation
import LeanCondensedMatter.SecondQuantization.Fermionic.Algebra.Hamiltonian
import LeanCondensedMatter.SecondQuantization.Fermionic.Algebra.OneBodyDensity
import LeanCondensedMatter.SecondQuantization.Fermionic.Thermal.ThermalContraction

set_option linter.style.header false

/-!
# Finite grand-canonical expectation of one-body observables

The normalized full-Fock Gibbs state has Fermi–Dirac mode occupations,
not normalized one-particle probabilities (Schönhammer, arXiv:1707.05111,
Eqs. (5)–(8)). No self-adjointness of the observable or positivity of
`β` is required for this finite identity.
-/

namespace SecondQuantization.Fermionic

open AlgebraicFock (occupationDgamma)
open scoped BigOperators

noncomputable section

variable {Mode : Type*} [Fintype Mode]

/-- The finite grand-canonical state on all occupation sectors, with Gibbs
energy `E − μN` (Dereziński, arXiv:math-ph/0511030, Eq. (96)). -/
def finiteGrandCanonicalGibbsDensityOperator (ε : Mode → ℝ) (β μ : ℝ) :
    QuantumTheory.DensityOperator (Common.FiniteHilbertFock (Occupation Mode)) :=
  QuantumTheory.eigenbasisGibbsDensityOperator
    (EuclideanSpace.basisFun (Occupation Mode) ℂ).toHilbertBasis
    (Common.grandCanonicalEnergy (Config := Occupation Mode) ε μ) β
    (QuantumTheory.eigenbasisGibbsSummable_of_finite _ _)

variable [LinearOrder Mode]

/-- The free grand-canonical one-body density is diagonal in the energy basis,
with Fermi–Dirac occupations on the diagonal. -/
theorem oneBodyDensityMatrix_finiteGrandCanonicalGibbsDensityOperator
    (ε : Mode → ℝ) (β μ : ℝ) :
    oneBodyDensityMatrix (finiteGrandCanonicalGibbsDensityOperator ε β μ) =
      Matrix.diagonal (fun i => (Common.thermalOccupation .fermion (fun j => ε j - μ) β i : ℂ)) := by
  apply Matrix.ext
  intro i j
  rw [oneBodyDensityMatrix, Matrix.of_apply, finiteHilbertCreate, finiteHilbertAnnihilate, ← map_mul]
  change Common.finiteGibbsExpectation (Common.grandCanonicalEnergy (Config := Occupation Mode) ε μ) β
    (create j * annihilate i) = _
  refine (grandCanonicalFiniteGibbsExpectation_pair ε β μ (.creation j) (.annihilation i)).trans ?_
  by_cases hij : i = j
  · subst j
    simp [Common.freeThermalPairValue]
  · simp only [Common.freeThermalPairValue, Matrix.diagonal_apply,
      ite_eq_right hij, ite_eq_right (Ne.symm hij)]

/-- The bare two-point mean selects the diagonal of a one-body kernel. -/
theorem finiteGibbsExpectation_occupationDgamma
    (ε : Mode → ℝ) (β μ : ℝ) (kernel : Mode → Mode → ℂ) :
    Common.finiteGibbsExpectation (fermionEnergy (fun i => ε i - μ)) β
      (occupationDgamma kernel) =
      ∑ i, kernel i i * (Common.thermalOccupation .fermion (fun j => ε j - μ) β i : ℂ) := by
  rw [← show Common.grandCanonicalEnergy (Config := Occupation Mode) ε μ =
    fermionEnergy (fun i => ε i - μ) from funext (Common.grandCanonicalEnergy_eq_shifted ε μ)]
  change (finiteGrandCanonicalGibbsDensityOperator ε β μ).expectation
    (Common.finiteHilbertOperatorAlgEquiv (occupationDgamma kernel)) = _
  rw [expectation_occupationDgamma, oneBodyDensityMatrix_finiteGrandCanonicalGibbsDensityOperator]
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_diagonal, Matrix.of_apply]

end
end SecondQuantization.Fermionic
