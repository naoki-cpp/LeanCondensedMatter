import LeanCondensedMatter.QuantumTheory.Gibbs.Eigenbasis
import LeanCondensedMatter.SecondQuantization.Common.Algebra.FiniteHilbertOperator
import LeanCondensedMatter.SecondQuantization.Common.Thermal.FiniteGibbsExpectationBridge
import LeanCondensedMatter.SecondQuantization.Common.Thermal.PartitionFunction
import LeanCondensedMatter.SecondQuantization.Common.Thermal.Occupation
import LeanCondensedMatter.SecondQuantization.Fermionic.Algebra.AlgebraicFock.FiniteHilbertRealization
import LeanCondensedMatter.SecondQuantization.Fermionic.Algebra.AlgebraicFock.OccupationFieldEquivalence
import LeanCondensedMatter.SecondQuantization.Fermionic.Thermal.TimedFieldContraction

set_option linter.style.header false

/-!
# Finite grand-canonical expectation of one-body observables

The normalized full-Fock Gibbs state has Fermi–Dirac mode occupations,
not normalized one-particle probabilities (Schönhammer, arXiv:1707.05111,
Eqs. (5)–(8)). No self-adjointness of the observable or positivity of
`β` is required for this finite identity.
-/

namespace SecondQuantization.Fermionic

open scoped BigOperators
open AlgebraicFock (finiteSecondQuantization finiteSecondQuantization_ofAlgebraic)

noncomputable section

variable {Mode : Type*} [Fintype Mode]

/-- The finite grand-canonical state on all occupation sectors, with Gibbs
energy `E − μN` (Dereziński, arXiv:math-ph/0511030, Eq. (96)). -/
def finiteGrandCanonicalGibbsDensityOperator (ε : Mode → ℝ) (β μ : ℝ) :
    QuantumTheory.DensityOperator (Common.FiniteHilbertFock (Occupation Mode)) :=
  QuantumTheory.eigenbasisGibbsDensityOperator Common.finiteHilbertBasis
    (Common.grandCanonicalEnergy (Config := Occupation Mode) ε μ) β
    (QuantumTheory.eigenbasisGibbsSummable_of_finite _ _)

/-- The diagonal of the lifted observable's one-particle input is weighted by
the Fermi–Dirac occupations in the energy basis. -/
theorem finiteGrandCanonicalGibbsDensityOperator_expectation_finiteSecondQuantization
    [LinearOrder Mode] (ε : Mode → ℝ) (β μ : ℝ)
    (A : EuclideanSpace ℂ Mode →L[ℂ] EuclideanSpace ℂ Mode) :
    (finiteGrandCanonicalGibbsDensityOperator ε β μ).expectation (finiteSecondQuantization A) =
      ∑ i, inner ℂ (Common.finiteHilbertOrthonormalBasis i)
        (A (Common.finiteHilbertOrthonormalBasis i)) *
        (Common.thermalOccupation .fermion (fun k => ε k - μ) β i : ℂ) := by
  classical
  obtain ⟨B, rfl⟩ := Common.finiteHilbertOperatorAlgEquiv.surjective A
  rw [finiteSecondQuantization_ofAlgebraic]
  have coeff (i : Mode) : inner ℂ (Common.finiteHilbertOrthonormalBasis i)
      (Common.finiteHilbertOperatorAlgEquiv B (Common.finiteHilbertOrthonormalBasis i)) =
        B (Finsupp.single i 1) i := by
    simpa only [Common.matrixCoeff, Common.basisState, Common.finiteHilbertOrthonormalBasis_apply,
      Common.finiteHilbertBasisState, EuclideanSpace.basisFun_apply, EuclideanSpace.inner_single_left,
      map_one, one_mul] using Common.finiteHilbertOperator_basis_apply B i i
  simp only [coeff]
  change Common.finiteGibbsExpectation
    (Common.grandCanonicalEnergy (Config := Occupation Mode) ε μ) β
    (AlgebraicFock.occupationConjugate
      (Finsupp.basisSingleOne : Module.Basis Mode ℂ (Mode →₀ ℂ))
      (AlgebraicFock.dGamma (Mode →₀ ℂ) B)) = _
  rw [AlgebraicFock.occupationConjugate_dGamma_eq_sum]
  have h := grandCanonicalFiniteGibbsExpectation_create_comp_annihilate ε β μ
  unfold Common.finiteGibbsExpectation at h ⊢
  simp only [map_sum, map_smul, Module.End.mul_eq_comp, h, smul_eq_mul, mul_ite,
    mul_zero, Fintype.sum_ite_eq']
  rfl

end
end SecondQuantization.Fermionic
