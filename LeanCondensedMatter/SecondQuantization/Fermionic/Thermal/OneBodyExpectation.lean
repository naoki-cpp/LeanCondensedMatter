import LeanCondensedMatter.QuantumTheory.Gibbs.Eigenbasis
import LeanCondensedMatter.SecondQuantization.Common.Algebra.FiniteHilbertOperator
import LeanCondensedMatter.SecondQuantization.Common.Thermal.FiniteGibbsExpectationBridge
import LeanCondensedMatter.SecondQuantization.Common.Thermal.PartitionFunction
import LeanCondensedMatter.SecondQuantization.Common.Thermal.Occupation
import LeanCondensedMatter.SecondQuantization.Fermionic.Algebra.AlgebraicFock.FiniteHilbertRealization
import LeanCondensedMatter.SecondQuantization.Fermionic.Algebra.AlgebraicFock.OccupationFieldEquivalence
import LeanCondensedMatter.SecondQuantization.Fermionic.Algebra.Hamiltonian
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

open AlgebraicFock (occupationDgamma occupationDgamma_eq_sum finiteSecondQuantization
  finiteHilbertDgamma finiteHilbertDgamma_eq_occupationDgamma)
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

/-- The bare two-point mean selects the diagonal of a one-body kernel. -/
theorem finiteGibbsExpectation_occupationDgamma
    [LinearOrder Mode] (ε : Mode → ℝ) (β μ : ℝ) (kernel : Mode → Mode → ℂ) :
    Common.finiteGibbsExpectation (fermionEnergy (fun i => ε i - μ)) β
      (occupationDgamma kernel) =
      ∑ i, kernel i i * (Common.thermalOccupation .fermion (fun j => ε j - μ) β i : ℂ) := by
  have h (i j : Mode) :
      Common.finiteGibbsExpectation (Common.grandCanonicalEnergy (Config := Occupation Mode) ε μ) β
        (create i * annihilate j) =
      Common.freeThermalPairValue .fermion (fun k => ε k - μ) β (.creation i) (.annihilation j) :=
    grandCanonicalFiniteGibbsExpectation_pair ε β μ (.creation i) (.annihilation j)
  rw [occupationDgamma_eq_sum, ← show Common.grandCanonicalEnergy (Config := Occupation Mode) ε μ =
    fermionEnergy (fun i => ε i - μ) from funext (Common.grandCanonicalEnergy_eq_shifted ε μ)]
  simp only [map_sum, map_smul, smul_eq_mul, h, Common.freeThermalPairValue,
    mul_ite, mul_zero, Fintype.sum_ite_eq]

/-- The diagonal of the lifted observable's one-particle input is weighted by
the Fermi–Dirac occupations in the energy basis. -/
theorem finiteGrandCanonicalGibbsDensityOperator_expectation_finiteSecondQuantization
    [LinearOrder Mode] (ε : Mode → ℝ) (β μ : ℝ)
    (A : EuclideanSpace ℂ Mode →L[ℂ] EuclideanSpace ℂ Mode) :
    (finiteGrandCanonicalGibbsDensityOperator ε β μ).expectation (finiteSecondQuantization A) =
      ∑ i, inner ℂ (Common.finiteHilbertBasisState i)
        (A (Common.finiteHilbertBasisState i)) *
        (Common.thermalOccupation .fermion (fun k => ε k - μ) β i : ℂ) := by
  let b := EuclideanSpace.basisFun Mode ℂ
  change (finiteGrandCanonicalGibbsDensityOperator ε β μ).expectation
    (finiteHilbertDgamma b.toBasis A.toLinearMap) = _
  rw [finiteHilbertDgamma_eq_occupationDgamma]
  simp only [b.coe_toBasis_repr_apply, b.repr_apply_apply]
  change Common.finiteGibbsExpectation
    (Common.grandCanonicalEnergy (Config := Occupation Mode) ε μ) β _ = _
  rw [funext (Common.grandCanonicalEnergy_eq_shifted (Config := Occupation Mode) ε μ)]
  exact finiteGibbsExpectation_occupationDgamma ε β μ _

end
end SecondQuantization.Fermionic
