import LeanCondensedMatter.SecondQuantization.Fermionic.ImaginaryTime.ExternalField
import LeanCondensedMatter.SecondQuantization.Fermionic.Algebra.AlgebraicFock.OccupationFieldEquivalence
import LeanCondensedMatter.Math.Algebra.ConnectedCorrelation
import Mathlib.LinearAlgebra.Multilinear.Basic

set_option linter.style.header false

/-!
# Finite bilinear observables in imaginary time

A supplied one-particle matrix gives the number-conserving Fock insertion
`∑ i j, a i j • cᵢ†(τ) cⱼ(τ)`. Its two- and four-field expansions require
only linearity of the expectation. Even composite operators exchange with
positive sign, and `Common.timeOrderedProduct` uses half-symmetrized equal-time
ordering. A physical connected expectation requires a normalized state.
-/

namespace SecondQuantization.Fermionic

open scoped BigOperators

noncomputable section

variable {Mode : Type*} [LinearOrder Mode] [Fintype Mode]

/-- A finite one-body observable kernel inserted on occupation Fock space at
imaginary time `τ`. It is a sum of creation-annihilation bilinears; the
kernel is supplied rather than identified with a particular hopping model. -/
noncomputable def bilinearObservableInsertion (ε : Mode → ℝ) (τ : ℝ)
    (kernel : Mode → Mode → ℂ) :
    OccupationFock Mode →ₗ[ℂ] OccupationFock Mode :=
  ∑ i : Mode, ∑ j : Mode,
    kernel i j •
      (externalFieldOperator ε τ (.creation i)).comp
        (externalFieldOperator ε τ (.annihilation j))

/-- Multiplying two finite bilinear observable insertions is exactly a sum
over four elementary fermionic external-field operators, with the order
inside each composite observable kept fixed. No four-field connectedness or
vacuum-bubble cancellation is claimed. -/
theorem bilinearObservableInsertion_comp_eq_four_fields
    (ε : Mode → ℝ) (τ τ' : ℝ)
    (leftKernel rightKernel : Mode → Mode → ℂ) :
    (bilinearObservableInsertion ε τ leftKernel).comp
        (bilinearObservableInsertion ε τ' rightKernel) =
      ∑ i : Mode, ∑ j : Mode, ∑ k : Mode, ∑ l : Mode,
        (leftKernel i j * rightKernel k l) •
          (((externalFieldOperator ε τ (.creation i)).comp
              (externalFieldOperator ε τ (.annihilation j))).comp
            ((externalFieldOperator ε τ' (.creation k)).comp
              (externalFieldOperator ε τ' (.annihilation l)))) := by
  simp only [bilinearObservableInsertion, ← Module.End.mul_eq_comp]
  simp_rw [Finset.sum_mul]
  simp_rw [Finset.mul_sum]
  simp only [smul_mul_assoc, mul_smul_comm, smul_smul, mul_comm]

/-- Time ordering of two even-parity composite observables. The positive
exchange sign here is not the negative exchange sign of individual
fermionic external fields. -/
noncomputable def timeOrderedBilinearObservables
    (ε : Mode → ℝ) (leftKernel rightKernel : Mode → Mode → ℂ) (τ τ' : ℝ) :
    OccupationFock Mode →ₗ[ℂ] OccupationFock Mode :=
  Common.timeOrderedProduct Common.Statistics.boson
    (bilinearObservableInsertion ε τ leftKernel)
    (bilinearObservableInsertion ε τ' rightKernel) τ τ'

/-- In the strictly ordered time chamber `τ' < τ`, the two-observable
time-ordered product is exactly the four-field operator sum. -/
theorem timeOrderedBilinearObservables_eq_four_fields_of_gt
    (ε : Mode → ℝ) (leftKernel rightKernel : Mode → Mode → ℂ)
    {τ τ' : ℝ} (h : τ' < τ) :
    timeOrderedBilinearObservables ε leftKernel rightKernel τ τ' =
      ∑ i : Mode, ∑ j : Mode, ∑ k : Mode, ∑ l : Mode,
        (leftKernel i j * rightKernel k l) •
          (((externalFieldOperator ε τ (.creation i)).comp
              (externalFieldOperator ε τ (.annihilation j))).comp
            ((externalFieldOperator ε τ' (.creation k)).comp
              (externalFieldOperator ε τ' (.annihilation l)))) := by
  rw [timeOrderedBilinearObservables,
    Common.timeOrderedProduct_of_gt Common.Statistics.boson _ _ h]
  exact bilinearObservableInsertion_comp_eq_four_fields ε τ τ' leftKernel rightKernel

/-- The expectation of two observable insertions expands into the weighted sum of four-field
expectations for any complex-linear functional, independently of the statistical ensemble. -/
theorem bilinearObservablePair_expectation_eq_four_fields
    (ε : Mode → ℝ) (τ τ' : ℝ)
    (expectation : (OccupationFock Mode →ₗ[ℂ] OccupationFock Mode) →ₗ[ℂ] ℂ)
    (leftKernel rightKernel : Mode → Mode → ℂ) :
    expectation
        ((bilinearObservableInsertion ε τ leftKernel).comp
          (bilinearObservableInsertion ε τ' rightKernel)) =
      ∑ i : Mode, ∑ j : Mode, ∑ k : Mode, ∑ l : Mode,
        (leftKernel i j * rightKernel k l) *
          expectation
            (((externalFieldOperator ε τ (.creation i)).comp
                (externalFieldOperator ε τ (.annihilation j))).comp
              ((externalFieldOperator ε τ' (.creation k)).comp
                (externalFieldOperator ε τ' (.annihilation l)))) := by
  rw [bilinearObservableInsertion_comp_eq_four_fields]
  simp only [map_sum, map_smul, smul_eq_mul]


/-- The reversed imaginary-time chamber contains the opposite ordering of
the two **even** observable vertices. No extra fermionic minus sign is attached
to exchanging two composite observable operators. -/
theorem timeOrderedBilinearObservables_eq_four_fields_of_lt
    (ε : Mode → ℝ) (leftKernel rightKernel : Mode → Mode → ℂ)
    {τ τ' : ℝ} (h : τ < τ') :
    timeOrderedBilinearObservables ε leftKernel rightKernel τ τ' =
      ∑ k : Mode, ∑ l : Mode, ∑ i : Mode, ∑ j : Mode,
        (rightKernel k l * leftKernel i j) •
          (((externalFieldOperator ε τ' (.creation k)).comp
              (externalFieldOperator ε τ' (.annihilation l))).comp
            ((externalFieldOperator ε τ (.creation i)).comp
              (externalFieldOperator ε τ (.annihilation j)))) := by
  rw [timeOrderedBilinearObservables,
    Common.timeOrderedProduct_of_lt Common.Statistics.boson _ _ h]
  simp only [Common.Statistics.zetaInt_boson, Int.cast_one, one_smul]
  exact bilinearObservableInsertion_comp_eq_four_fields ε τ' τ rightKernel leftKernel

/-- Equal-time observable ordering uses the symmetric convention for **even**
composite insertions, not the antisymmetric elementary-fermion rule. -/
theorem timeOrderedBilinearObservables_self_time
    (ε : Mode → ℝ) (leftKernel rightKernel : Mode → Mode → ℂ) (τ : ℝ) :
    timeOrderedBilinearObservables ε leftKernel rightKernel τ τ =
      (2⁻¹ : ℂ) •
        ((bilinearObservableInsertion ε τ leftKernel).comp
            (bilinearObservableInsertion ε τ rightKernel) +
          (bilinearObservableInsertion ε τ rightKernel).comp
            (bilinearObservableInsertion ε τ leftKernel)) := by
  rw [timeOrderedBilinearObservables,
    Common.timeOrderedProduct_self_time Common.Statistics.boson]
  simp only [Common.Statistics.zetaInt_boson, Int.cast_one, one_smul]

/-- Any complex-linear expectation of a observable insertion is the finite weighted sum of
two elementary fermionic fields. -/
theorem bilinearObservable_expectation_eq_two_fields
    (ε : Mode → ℝ) (τ : ℝ)
    (expectation : (OccupationFock Mode →ₗ[ℂ] OccupationFock Mode) →ₗ[ℂ] ℂ)
    (kernel : Mode → Mode → ℂ) :
    expectation
        (bilinearObservableInsertion ε τ kernel) =
      ∑ i : Mode, ∑ j : Mode,
        kernel i j *
          expectation
            ((externalFieldOperator ε τ (.creation i)).comp
              (externalFieldOperator ε τ (.annihilation j))) := by
  simp only [bilinearObservableInsertion, map_sum, map_smul, smul_eq_mul]

/-- The connected two-observable subtraction is a four-field sum with only the
**disconnected observable-vertex product** removed. Wick contractions joining the
composite observable vertices survive even if four elementary field legs are not
one cumulant component. No Wick assumption is used. -/
theorem connectedCorrelation_bilinearObservableInsertion_eq_four_fields
    (ε : Mode → ℝ) (τ τ' : ℝ)
    (expectation : (OccupationFock Mode →ₗ[ℂ] OccupationFock Mode) →ₗ[ℂ] ℂ)
    (leftKernel rightKernel : Mode → Mode → ℂ) :
    connectedCorrelation expectation
        (bilinearObservableInsertion ε τ leftKernel)
        (bilinearObservableInsertion ε τ' rightKernel) =
      ∑ i : Mode, ∑ j : Mode, ∑ k : Mode, ∑ l : Mode,
        (leftKernel i j * rightKernel k l) *
          (expectation
              (((externalFieldOperator ε τ (.creation i)).comp
                  (externalFieldOperator ε τ (.annihilation j))).comp
                ((externalFieldOperator ε τ' (.creation k)).comp
                  (externalFieldOperator ε τ' (.annihilation l)))) -
            expectation
                ((externalFieldOperator ε τ (.creation i)).comp
                  (externalFieldOperator ε τ (.annihilation j))) *
              expectation
                ((externalFieldOperator ε τ' (.creation k)).comp
                  (externalFieldOperator ε τ' (.annihilation l)))) := by
  simp only [connectedCorrelation, Module.End.mul_eq_comp]
  rw [bilinearObservablePair_expectation_eq_four_fields,
    bilinearObservable_expectation_eq_two_fields,
    bilinearObservable_expectation_eq_two_fields]
  simp only [mul_sub, Finset.sum_sub_distrib]
  congr 1
  simp_rw [Finset.sum_mul]
  simp_rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro k _
  apply Finset.sum_congr rfl
  intro l _
  ring

/-- The imaginary-time insertion is the free evolution of the second-quantized
one-particle operator in any finite ordered basis. No self-adjointness of the
operator or disorder hypothesis is needed. -/
theorem imaginaryTimeEvolve_occupationConjugate_dGamma_eq_bilinearObservableInsertion
    {H : Type*} [AddCommGroup H] [Module ℂ H]
    (b : Module.Basis Mode ℂ H) (A : H →ₗ[ℂ] H) (ε : Mode → ℝ) (τ : ℝ) :
    imaginaryTimeEvolve ε τ (AlgebraicFock.occupationConjugate b
      (AlgebraicFock.dGamma H A)) =
      bilinearObservableInsertion ε τ (fun i j => b.repr (A (b j)) i) := by
  rw [AlgebraicFock.occupationConjugate_dGamma_eq_sum]
  simp only [imaginaryTimeEvolve, bilinearObservableInsertion, externalFieldOperator_creation,
    externalFieldOperator_annihilation, ← Module.End.mul_eq_comp, map_sum, map_smul, map_mul]

end
end SecondQuantization.Fermionic
