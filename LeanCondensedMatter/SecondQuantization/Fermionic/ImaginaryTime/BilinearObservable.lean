import LeanCondensedMatter.SecondQuantization.Fermionic.ImaginaryTime.ExternalField
import LeanCondensedMatter.SecondQuantization.Fermionic.Algebra.AlgebraicFock.OccupationFieldEquivalence
import LeanCondensedMatter.SecondQuantization.Fermionic.Algebra.AlgebraicFock.FiniteHilbertRealization
import LeanCondensedMatter.Math.Algebra.ConnectedCorrelation
import Mathlib.LinearAlgebra.Multilinear.Basic

set_option linter.style.header false

/-!
# Finite bilinear observables in imaginary time

A supplied one-particle matrix gives the number-conserving Fock insertion
`∑ i j, a i j • cᵢ†(τ) cⱼ(τ)`. Its two- and four-field expansions require
only linearity of the expectation. The even insertions use the positive sign in
`Common.symmetricTimeOrderedProduct`. A physical connected expectation needs a normalized state.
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
      (externalFieldOperator ε τ (.creation i) * externalFieldOperator ε τ (.annihilation j))

/-- Multiplying two finite bilinear observable insertions is exactly a sum
over four elementary fermionic external-field operators, with the order
inside each composite observable kept fixed. No four-field connectedness or
vacuum-bubble cancellation is claimed. -/
theorem bilinearObservableInsertion_comp_eq_four_fields
    (ε : Mode → ℝ) (τ τ' : ℝ)
    (leftKernel rightKernel : Mode → Mode → ℂ) :
    (bilinearObservableInsertion ε τ leftKernel * bilinearObservableInsertion ε τ' rightKernel) =
      ∑ i : Mode, ∑ j : Mode, ∑ k : Mode, ∑ l : Mode,
        (leftKernel i j * rightKernel k l) •
          (((externalFieldOperator ε τ (.creation i) * externalFieldOperator ε τ (.annihilation j)) * (externalFieldOperator ε τ' (.creation k) * externalFieldOperator ε τ' (.annihilation l)))) := by
  simp only [bilinearObservableInsertion]
  simp_rw [Finset.sum_mul]
  simp_rw [Finset.mul_sum]
  simp only [smul_mul_assoc, mul_smul_comm, smul_smul, mul_comm]

/-- Time ordering is bilinear and exchanging two pairs of odd fields has positive sign
(Kugler, Lee and von Delft, arXiv:2101.00707, Eqs. (17), (32)–(34), for distinct times).
The symmetric tie is a separate prescription. The order inside each pair stays fixed. -/
theorem symmetricTimeOrderedProduct_bilinearObservableInsertion_eq_four_fields
    (ε : Mode → ℝ) (leftKernel rightKernel : Mode → Mode → ℂ) (τ τ' : ℝ) :
    Common.symmetricTimeOrderedProduct 1 τ τ' (bilinearObservableInsertion ε τ leftKernel)
        (bilinearObservableInsertion ε τ' rightKernel) =
      ∑ i, ∑ j, ∑ k, ∑ l, (leftKernel i j * rightKernel k l) •
        Common.symmetricTimeOrderedProduct 1 τ τ'
          (externalFieldOperator ε τ (.creation i) * externalFieldOperator ε τ (.annihilation j))
          (externalFieldOperator ε τ' (.creation k) * externalFieldOperator ε τ' (.annihilation l)) := by
  unfold bilinearObservableInsertion
  simp_rw [LinearMap.map_sum₂, LinearMap.map_smul₂, map_sum,
    map_smul, Finset.smul_sum, smul_smul]

/-- Any complex-linear expectation of an observable insertion is the finite weighted sum of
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
            ((externalFieldOperator ε τ (.creation i) * externalFieldOperator ε τ (.annihilation j))) := by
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
              (((externalFieldOperator ε τ (.creation i) * externalFieldOperator ε τ (.annihilation j)) * (externalFieldOperator ε τ' (.creation k) * externalFieldOperator ε τ' (.annihilation l)))) -
            expectation
                ((externalFieldOperator ε τ (.creation i) * externalFieldOperator ε τ (.annihilation j))) *
              expectation
                ((externalFieldOperator ε τ' (.creation k) * externalFieldOperator ε τ' (.annihilation l)))) := by
  unfold connectedCorrelation
  rw [bilinearObservableInsertion_comp_eq_four_fields,
    bilinearObservable_expectation_eq_two_fields,
    bilinearObservable_expectation_eq_two_fields]
  simp only [map_sum, map_smul, smul_eq_mul, mul_sub, Finset.sum_sub_distrib]
  congr 1
  simp_rw [Finset.sum_mul]
  simp_rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
    Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
  exact mul_mul_mul_comm _ _ _ _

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
    externalFieldOperator_annihilation, map_sum, map_smul, map_mul]

/-- At zero imaginary time the bilinear kernel of a one-particle operator
is precisely its exterior second quantization in occupation coordinates. -/
theorem bilinearObservableInsertion_zero_eq_occupationConjugate_dGamma
    {H : Type*} [AddCommGroup H] [Module ℂ H]
    (b : Module.Basis Mode ℂ H) (A : H →ₗ[ℂ] H) (ε : Mode → ℝ) :
    bilinearObservableInsertion ε 0 (fun i j => b.repr (A (b j)) i) =
      AlgebraicFock.occupationConjugate b (AlgebraicFock.dGamma H A) := by
  rw [AlgebraicFock.occupationConjugate_dGamma_eq_sum]
  simp only [bilinearObservableInsertion, externalFieldOperator_creation,
    externalFieldOperator_annihilation, imaginaryTimeEvolve_create, imaginaryTimeEvolve_annihilate,
    Complex.ofReal_zero, zero_mul, neg_zero, Complex.exp_zero, one_smul]

/-- The bounded one-body lift in the chosen occupation-Hilbert coordinates
is the zero-time bilinear insertion with the matrix elements in that basis.
In particular this applies to measured currents, source currents and
one-body contact operators without introducing new current definitions. -/
theorem finiteHilbertDgamma_eq_bilinearObservableInsertion_zero
    {H : Type*} [AddCommGroup H] [Module ℂ H]
    (b : Module.Basis Mode ℂ H) (A : H →ₗ[ℂ] H) (ε : Mode → ℝ) :
    AlgebraicFock.finiteHilbertDgamma b A =
      Common.finiteHilbertOperatorAlgEquiv
        (bilinearObservableInsertion ε 0 (fun i j => b.repr (A (b j)) i)) := by
  rw [bilinearObservableInsertion_zero_eq_occupationConjugate_dGamma]
  rfl

end
end SecondQuantization.Fermionic
