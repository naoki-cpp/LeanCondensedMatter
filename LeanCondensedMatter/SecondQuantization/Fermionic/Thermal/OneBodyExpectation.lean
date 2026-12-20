import LeanCondensedMatter.QuantumTheory.Gibbs.Eigenbasis
import LeanCondensedMatter.SecondQuantization.Common.Algebra.FiniteHilbertOperator
import LeanCondensedMatter.SecondQuantization.Common.Thermal.FiniteGibbsExpectationBridge
import LeanCondensedMatter.SecondQuantization.Common.Thermal.PartitionFunction
import LeanCondensedMatter.SecondQuantization.Common.Thermal.Occupation
import LeanCondensedMatter.SecondQuantization.Fermionic.Algebra.AlgebraicFock.FiniteHilbertRealization
import LeanCondensedMatter.SecondQuantization.Fermionic.Thermal.TimedFieldContraction
import LeanCondensedMatter.SecondQuantization.Fermionic.Algebra.AlgebraicFock.OccupationFieldEquivalence
import LeanCondensedMatter.SecondQuantization.Fermionic.ImaginaryTime.ExternalField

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

/-- Realizing additive second quantization in a finite Hilbert space commutes with
writing the one-particle operator in its occupation coordinates. -/
theorem finiteHilbertDgamma_eq_occupationDgamma
    [LinearOrder Mode] {H : Type*} [AddCommGroup H] [Module ℂ H]
    (b : Module.Basis Mode ℂ H) (A : H →ₗ[ℂ] H) :
    AlgebraicFock.finiteHilbertDgamma b A =
      Common.finiteHilbertOperatorAlgEquiv
        (occupationDgamma (fun i j => b.repr (A (b j)) i)) :=
  congrArg (fun T => Common.finiteHilbertOperatorAlgEquiv T)
    (AlgebraicFock.occupationConjugate_dGamma_eq_occupationDgamma b A)

/-- At zero imaginary time, a bilinear insertion has the ordinary
occupation-weighted one-body mean in its mode coordinates. -/
theorem finiteGibbsExpectation_occupationDgamma
    [LinearOrder Mode] (ε : Mode → ℝ) (β μ : ℝ) (kernel : Mode → Mode → ℂ) :
    Common.finiteGibbsExpectation (fermionEnergy (fun i => ε i - μ)) β
      (occupationDgamma kernel) =
      ∑ i, kernel i i * (Common.thermalOccupation .fermion (fun j => ε j - μ) β i : ℂ) := by
  rw [← imaginaryTimeEvolve_zero ε (occupationDgamma kernel),
    imaginaryTimeEvolve_occupationDgamma_eq_sum]
  simp only [map_sum, map_smul, smul_eq_mul]
  have h (i j : Mode) :
      Common.finiteGibbsExpectation (fermionEnergy (fun k => ε k - μ)) β
        (externalFieldOperator ε 0 (.creation i) * externalFieldOperator ε 0 (.annihilation j)) =
        Common.freeThermalPairValue .fermion (fun k => ε k - μ) β (.creation i) (.annihilation j) := by
    change grandCanonicalTimedFieldPairContraction ε β μ ⟨0, .creation i⟩ ⟨0, .annihilation j⟩ = _
    rw [grandCanonicalTimedFieldPairContraction_eq_freeThermalPairValue]
    simp
  simp only [h, Common.freeThermalPairValue, mul_ite, mul_zero, Fintype.sum_ite_eq]

/-- The diagonal of the lifted observable's one-particle input is weighted by
the Fermi–Dirac occupations in the energy basis. -/
theorem finiteGrandCanonicalGibbsDensityOperator_expectation_finiteSecondQuantization
    [LinearOrder Mode] (ε : Mode → ℝ) (β μ : ℝ)
    (A : EuclideanSpace ℂ Mode →L[ℂ] EuclideanSpace ℂ Mode) :
    (finiteGrandCanonicalGibbsDensityOperator ε β μ).expectation (finiteSecondQuantization A) =
      ∑ i, inner ℂ (Common.finiteHilbertOrthonormalBasis i)
        (A (Common.finiteHilbertOrthonormalBasis i)) *
        (Common.thermalOccupation .fermion (fun k => ε k - μ) β i : ℂ) := by
  obtain ⟨B, rfl⟩ := Common.finiteHilbertOperatorAlgEquiv.surjective A
  rw [finiteSecondQuantization_ofAlgebraic]
  change (finiteGrandCanonicalGibbsDensityOperator ε β μ).expectation
    (AlgebraicFock.finiteHilbertDgamma Finsupp.basisSingleOne B) = _
  rw [finiteHilbertDgamma_eq_occupationDgamma _ _]
  simp only [Common.finiteHilbertOrthonormalBasis_apply, Common.inner_finiteHilbertOperator_basisState]
  change Common.finiteGibbsExpectation
    (Common.grandCanonicalEnergy (Config := Occupation Mode) ε μ) β _ = _
  rw [funext (Common.grandCanonicalEnergy_eq_shifted (Config := Occupation Mode) ε μ)]
  exact finiteGibbsExpectation_occupationDgamma ε β μ _

end
end SecondQuantization.Fermionic
