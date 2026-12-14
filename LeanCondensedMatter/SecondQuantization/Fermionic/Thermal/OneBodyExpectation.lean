import LeanCondensedMatter.SecondQuantization.Fermionic.Algebra.AlgebraicFock.OccupationFieldEquivalence
import LeanCondensedMatter.SecondQuantization.Common.Thermal.FiniteGibbsExpectationBridge
import LeanCondensedMatter.SecondQuantization.Fermionic.Thermal.Completed.BlochDeDominicis
import LeanCondensedMatter.SecondQuantization.Fermionic.Thermal.TimedFieldContraction
import LeanCondensedMatter.SecondQuantization.Common.Thermal.GibbsExpectation
import LeanCondensedMatter.SecondQuantization.Fermionic.Algebra.AlgebraicFock.FiniteHilbertRealization

set_option linter.style.header false

/-!
# Free thermal expectation of one-body observables

Finite sums of completed creation-annihilation bilinears are bounded even when the mode type is
infinite. Their mean is stated through the general summability-aware completed Gibbs
expectation; the proof uses the existing grand-canonical CAR/KMS two-point theorem.
The finite second-quantization formula follows directly from the algebraic finite Gibbs
number-operator mean, without passing through the completed-space expectation.

The energies `ε` are diagonal in the specified mode basis. For the finite full-Fock
state with grand-canonical energy `E - μ N`, the expectation of `dΓ(A)` is the sum
of the diagonal entries of `A` weighted by Fermi–Dirac occupations at `ε - μ`.
These occupations are not normalized one-particle Gibbs probabilities.
No self-adjointness of the observable or positivity of `β` is required.
-/

namespace SecondQuantization.Fermionic

open scoped BigOperators
open AlgebraicFock (finiteSecondQuantization finiteSecondQuantization_ofAlgebraic)

noncomputable section

variable {Mode : Type*} [LinearOrder Mode]

/-- The general, summability-aware completed Gibbs expectation of a one-body observable
supported on finitely many specified modes has the Fermi-weighted diagonal mean.
Neither the mode type nor the completed Fock space needs to be finite. The observable
must be a finite sum of bounded mode bilinears, not an arbitrary unbounded operator. -/
theorem grandCanonicalGibbsExpectation_sum_create_comp_annihilate
    (ε : Mode → ℝ) (β μ : ℝ) (hsum : QuantumTheory.EigenbasisGibbsSummable
      (Common.grandCanonicalEnergy (Config := Occupation Mode) ε μ) β)
    (s : Finset Mode) (a : Mode → Mode → ℂ) :
    Common.gibbsExpectation
        (Common.grandCanonicalEnergy (Config := Occupation Mode) ε μ) β hsum
        (∑ i ∈ s, ∑ j ∈ s, a i j • (completedCreate i * completedAnnihilate j)) =
      ∑ i ∈ s, a i i * (Common.thermalOccupation .fermion (fun k => ε k - μ) β i : ℂ) := by
  classical
  change (Common.grandCanonicalGibbsDensityOperator
      (Config := Occupation Mode) ε β μ hsum).expectation _ = _
  simp only [map_sum, map_smul,
    grandCanonicalGibbsDensityOperator_expectation_create_comp_annihilate, smul_eq_mul]
  apply Finset.sum_congr rfl
  intro i hi
  simp [mul_ite, hi]

variable [Fintype Mode]

/-- In an energy mode basis, the free Gibbs mean of a second-quantized observable is its
one-particle diagonal weighted by the Fermi–Dirac occupations. The inverse coordinate
equivalence extracts the matrix entries of the bounded one-particle operator. -/
theorem finiteGrandCanonicalGibbsDensityOperator_expectation_finiteSecondQuantization
    (ε : Mode → ℝ) (β μ : ℝ)
    (A : EuclideanSpace ℂ Mode →L[ℂ] EuclideanSpace ℂ Mode) :
    (QuantumTheory.eigenbasisGibbsDensityOperator
      (Common.finiteHilbertBasis (Config := Occupation Mode))
      (Common.grandCanonicalEnergy (Config := Occupation Mode) ε μ) β
      (QuantumTheory.eigenbasisGibbsSummable_of_finite
        (Common.grandCanonicalEnergy (Config := Occupation Mode) ε μ) β)).expectation
        (finiteSecondQuantization A) =
      ∑ i, ((Common.finiteHilbertOperatorAlgEquiv.symm A) (Finsupp.single i 1)) i *
        (Common.thermalOccupation .fermion (fun k => ε k - μ) β i : ℂ) := by
  classical
  obtain ⟨B, rfl⟩ := Common.finiteHilbertOperatorAlgEquiv.surjective A
  rw [finiteSecondQuantization_ofAlgebraic, AlgEquiv.symm_apply_apply]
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
