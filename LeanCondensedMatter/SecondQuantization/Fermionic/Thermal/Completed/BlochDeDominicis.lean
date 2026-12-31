import LeanCondensedMatter.QuantumTheory.Gibbs.Eigenbasis
import LeanCondensedMatter.SecondQuantization.Common.Thermal.PartitionFunction
import LeanCondensedMatter.SecondQuantization.Common.Thermal.GrandCanonical
import LeanCondensedMatter.SecondQuantization.Common.Thermal.Occupation
import LeanCondensedMatter.Math.Algebra.QCommutator
import LeanCondensedMatter.SecondQuantization.Common.Algebra.LadderExchange
import LeanCondensedMatter.Math.OperatorAlgebra.TraceClass.Ops
import LeanCondensedMatter.SecondQuantization.Fermionic.CompletedSpace.Basic
import LeanCondensedMatter.SecondQuantization.Fermionic.CompletedSpace.CanonicalAnticommutationRelations
import LeanCondensedMatter.SecondQuantization.Fermionic.Algebra.Hamiltonian
import LeanCondensedMatter.SecondQuantization.Common.Thermal.CanonicalGrandCanonicalCompatibility
import LeanCondensedMatter.SecondQuantization.Common.Thermal.BlochDeDominicis.ExpectationRecursion
import Mathlib.SetTheory.Cardinal.Order

set_option linter.style.header false

/-!
# Completed free-fermion Bloch--de Dominicis theorem

This module contains the representation-specific data needed to instantiate the generic
`Common.BlochDeDominicis.ExpectationPairingRecursion`: bounded ladder packaging, CAR peeling,
Gibbs/KMS rotation with the explicit grand-canonical generator `K = H - μ N̂`, the
first-pair reduction, and the completed fermionic grand-canonical pairing expansion.

These declarations form one proof pipeline rather than independent public subsystems, so they are
kept together while the statistics-independent pairing induction remains in `Common.Thermal`.
-/

namespace SecondQuantization
namespace Fermionic

open QuantumTheory

noncomputable section

variable {Mode : Type*} [LinearOrder Mode]

namespace CompletedThermalLadder

private abbrev operator (C : Common.LadderLabel Mode) :
    CompletedFockSpace Mode →L[ℂ] CompletedFockSpace Mode :=
  Common.LadderLabel.ladderOperator C completedCreate completedAnnihilate

/-- Uniform completed free-Gibbs intertwining for a creation or annihilation operator.
Compare Dereziński, §5.7, Theorem 18(1,3), with the Gibbs multiplier on each mode.
No bounded inverse of the one-particle Gibbs multiplier or full-Fock density is required. -/
theorem grandCanonicalGibbsDensityOperator_comp_operator
    (ε : Mode → ℝ) (β μ : ℝ) (hsum : EigenbasisGibbsSummable
      (Common.grandCanonicalEnergy (Config := Occupation Mode) ε μ) β)
    (C : Common.LadderLabel Mode) :
    (Common.grandCanonicalGibbsDensityOperator (Config := Occupation Mode) ε β μ hsum).op * operator C =
      C.kmsFactor (fun i => ε i - μ) β •
        (operator C *
          (Common.grandCanonicalGibbsDensityOperator (Config := Occupation Mode) ε β μ hsum).op) := by
  let ξ : Mode → ℝ := fun i => ε i - μ
  change _ = C.kmsFactor ξ β • _
  rw [Common.LadderLabel.kmsFactor, mul_comm β, ← neg_mul]
  apply eigenbasisGibbsDensityOperator_comp_eq_smul_comp_of_basis_shift
    (Common.completedHilbertBasis (Config := Occupation Mode))
    (Common.grandCanonicalEnergy (Config := Occupation Mode) ε μ) β (-C.energyShift ξ) hsum
  intro n
  simp only [Common.completedHilbertBasis_apply]
  cases C with
  | creation i =>
      by_cases hi : i ∈ n
      · exact Or.inl (by simp [operator, hi])
      · refine Or.inr ⟨insertOccupation i n, (fermionSign i n : ℂ),
          by simp [operator, hi], ?_⟩
        simp only [Common.grandCanonicalEnergy_eq_shifted]
        change fermionEnergy ξ n - fermionEnergy ξ (insertOccupation i n) = -ξ i
        rw [fermionEnergy_insertOccupation_of_not_mem hi, sub_add_eq_sub_sub, sub_self, zero_sub]
  | annihilation i =>
      by_cases hi : i ∈ n
      · refine Or.inr ⟨removeOccupation i n, (fermionSign i n : ℂ),
          by simp [operator, hi], ?_⟩
        simp only [Common.grandCanonicalEnergy_eq_shifted]
        change fermionEnergy ξ n - fermionEnergy ξ (removeOccupation i n) = -(-ξ i)
        rw [fermionEnergy_removeOccupation_of_mem hi, sub_sub_cancel, neg_neg]
      · exact Or.inl (by simp [operator, hi])

/-- Uniform completed CAR: the anticommutator of any two thermal ladder operators is their scalar
coefficient times the identity. -/
theorem completedAnticomm_operator_operator
    (C D : Common.LadderLabel Mode) :
    ScalarExchange.qCommutator (-1 : ℂ) (operator C) (operator D) =
      Common.LadderLabel.exchangeValue .fermion C D •
        ContinuousLinearMap.id ℂ (CompletedFockSpace Mode) := by
  simpa only [Common.Statistics.zetaInt_fermion, Int.cast_neg, Int.cast_one] using!
    completedExchangeAlgebra.qCommutator_ladderOperator C D

/-- Right-associated bounded product of completed thermal ladder operators. -/
noncomputable def operatorProduct (l : List (Common.LadderLabel Mode)) :
    CompletedFockSpace Mode →L[ℂ] CompletedFockSpace Mode :=
  (l.map operator).prod

@[simp]
theorem operatorProduct_nil :
    operatorProduct ([] : List (Common.LadderLabel Mode)) = 1 := rfl

@[simp]
theorem operatorProduct_cons (C : Common.LadderLabel Mode)
    (t : List (Common.LadderLabel Mode)) :
    operatorProduct (C :: t) = operator C * operatorProduct t := by
  simp only [operatorProduct, List.map_cons, List.prod_cons]

/-- Products respect list concatenation. -/
theorem operatorProduct_append (l₁ l₂ : List (Common.LadderLabel Mode)) :
    operatorProduct (l₁ ++ l₂) = operatorProduct l₁ * operatorProduct l₂ := by
  simp [operatorProduct, List.map_append, List.prod_append]

/-- Completed grand-canonical free-Gibbs expectation of an ordered thermal-ladder list. -/
noncomputable def grandCanonicalGibbsExpectation
    (ε : Mode → ℝ) (β μ : ℝ) (hsum : EigenbasisGibbsSummable
      (Common.grandCanonicalEnergy (Config := Occupation Mode) ε μ) β)
    (l : List (Common.LadderLabel Mode)) : ℂ :=
  (Common.grandCanonicalGibbsDensityOperator (Config := Occupation Mode) ε β μ hsum).expectation (operatorProduct l)

@[simp]
theorem grandCanonicalGibbsExpectation_nil
    (ε : Mode → ℝ) (β μ : ℝ) (hsum : EigenbasisGibbsSummable
      (Common.grandCanonicalEnergy (Config := Occupation Mode) ε μ) β) :
    grandCanonicalGibbsExpectation ε β μ hsum [] = 1 := by
  rw [grandCanonicalGibbsExpectation, operatorProduct_nil]
  exact DensityOperator.expectation_id _

/-- Completed free-Gibbs KMS rotation for one thermal ladder and an arbitrary bounded operator:
`⟨C A⟩β = gβ(C) ⟨A C⟩β`.  The scalar `gβ(C)` is the same factor appearing in
`ρβ C = gβ(C) C ρβ`. -/
theorem grandCanonicalGibbsExpectation_operator_comp
    (ε : Mode → ℝ) (β μ : ℝ) (hsum : EigenbasisGibbsSummable
      (Common.grandCanonicalEnergy (Config := Occupation Mode) ε μ) β)
    (C : Common.LadderLabel Mode)
    (A : CompletedFockSpace Mode →L[ℂ] CompletedFockSpace Mode) :
    (Common.grandCanonicalGibbsDensityOperator (Config := Occupation Mode) ε β μ hsum).expectation (operator C * A) =
      C.kmsFactor (fun i => ε i - μ) β *
        (Common.grandCanonicalGibbsDensityOperator (Config := Occupation Mode) ε β μ hsum).expectation (A * operator C) := by
  exact DensityOperator.expectation_comp_rotate_of_intertwine
    (Common.grandCanonicalGibbsDensityOperator (Config := Occupation Mode) ε β μ hsum)
    (operator C) A (C.kmsFactor (fun i => ε i - μ) β)
    (grandCanonicalGibbsDensityOperator_comp_operator ε β μ hsum C)

omit [LinearOrder Mode] in
private theorem kmsFactor_add_one_ne_zero (ξ : Mode → ℝ) (β : ℝ) (C : Common.LadderLabel Mode) :
    C.kmsFactor ξ β + 1 ≠ 0 := by
  simpa using sub_ne_zero.mpr ((C.kmsFactor_ne_zetaInt_iff .fermion ξ β).mpr (by simp))

/-- For an odd tail, completed CAR exchange followed by KMS rotation solves the wrapped term.
For the head-first order the coefficient is `q / (q + 1)`: the occupation for a creation
head and its complement for an annihilation head, with `q = exp(-β ΔE)`.
Compare Schönhammer, arXiv:1707.05111, (25)–(28), upper sign, where (27) has the rotated order. -/
theorem grandCanonicalGibbsExpectation_cons_eq_kmsRatio_mul_peel
    (ε : Mode → ℝ) (β μ : ℝ) (hsum : EigenbasisGibbsSummable
      (Common.grandCanonicalEnergy (Config := Occupation Mode) ε μ) β)
    (C : Common.LadderLabel Mode) (l : List (Common.LadderLabel Mode)) (hodd : Odd l.length)
    (hne : C.kmsFactor (fun i => ε i - μ) β + 1 ≠ 0) :
    grandCanonicalGibbsExpectation ε β μ hsum (C :: l) =
      (C.kmsFactor (fun i => ε i - μ) β / (C.kmsFactor (fun i => ε i - μ) β + 1)) *
        (Common.grandCanonicalGibbsDensityOperator (Config := Occupation Mode) ε β μ hsum).expectation
          (ScalarExchange.peelSum operator (Common.LadderLabel.exchangeValue .fermion C) (-1 : ℂ) l) := by
  have hpeel := congrArg
    (Common.grandCanonicalGibbsDensityOperator (Config := Occupation Mode) ε β μ hsum).expectation
    (ScalarExchange.mul_prod_eq_peelSum operator (Common.LadderLabel.exchangeValue .fermion C)
      (-1 : ℂ) (operator C) l
      (fun D _ => sub_eq_iff_eq_add.mp (completedAnticomm_operator_operator C D)))
  simp only [map_add, map_smul, smul_eq_mul, hodd.neg_one_pow] at hpeel
  have hkms := grandCanonicalGibbsExpectation_operator_comp ε β μ hsum C (operatorProduct l)
  have hden : C.kmsFactor (fun i => ε i - μ) β - (-1 : ℂ) ≠ 0 := by
    simpa only [sub_neg_eq_add] using hne
  rw [grandCanonicalGibbsExpectation, operatorProduct_cons]
  simpa only [sub_neg_eq_add, operatorProduct] using
    ScalarExchange.eq_ratio_mul_of_exchange_rotation hpeel hkms hden

/-- The completed Gibbs two-point function is the common free contraction, including
both orderings and the vanishing like-operator contractions. -/
theorem grandCanonicalGibbsExpectation_pair_eq_freeThermalPairValue
    (ε : Mode → ℝ) (β μ : ℝ) (hsum : EigenbasisGibbsSummable
      (Common.grandCanonicalEnergy (Config := Occupation Mode) ε μ) β)
    (C D : Common.LadderLabel Mode) :
    grandCanonicalGibbsExpectation ε β μ hsum [C, D] =
      Common.freeThermalPairValue .fermion (fun i => ε i - μ) β C D := by
  have hden := kmsFactor_add_one_ne_zero (fun i => ε i - μ) β C
  have hz : C.kmsFactor (fun i => ε i - μ) β - (Common.Statistics.fermion.zetaInt : ℂ) ≠ 0 := by
    simpa using hden
  rw [grandCanonicalGibbsExpectation_cons_eq_kmsRatio_mul_peel ε β μ hsum C [D] (by simp) hden]
  have hone : (1 : CompletedFockSpace Mode →L[ℂ] CompletedFockSpace Mode) =
      ContinuousLinearMap.id ℂ (CompletedFockSpace Mode) := rfl
  simpa [ScalarExchange.peelSum, hone] using
    Common.kmsRatio_mul_exchangeValue_eq_freeThermalPairValue .fermion
      (fun i => ε i - μ) β C D (sub_ne_zero.mp hz)

open Combinatorics

/-- Completed free-fermion Bloch--de Dominicis expansion obtained by feeding the completed Gibbs
recursion data into the common pairing induction. -/
theorem grandCanonicalGibbsExpectation_eq_sum_pairing
    (ε : Mode → ℝ) (β μ : ℝ) (hsum : EigenbasisGibbsSummable
      (Common.grandCanonicalEnergy (Config := Occupation Mode) ε μ) β)
    (n : ℕ) (C : Fin (2 * n) → Common.LadderLabel Mode) :
    grandCanonicalGibbsExpectation ε β μ hsum (List.ofFn C) =
      ∑ pairing : Pairing n,
        pairing.weight Common.Statistics.fermion *
          ∏ pr ∈ pairing.pairs,
            grandCanonicalGibbsExpectation ε β μ hsum [C pr.1, C pr.2] := by
  let ξ := fun i => ε i - μ
  have hden := kmsFactor_add_one_ne_zero ξ β
  let R := Common.BlochDeDominicis.ExpectationPairingRecursion.ofIndexedPeel .fermion
    (grandCanonicalGibbsExpectation ε β μ hsum)
    (Common.LadderLabel.exchangeValue .fermion)
    (fun C => C.kmsFactor ξ β / (C.kmsFactor ξ β + 1))
    (grandCanonicalGibbsExpectation_nil ε β μ hsum)
    (fun C l hodd => by
      rw [grandCanonicalGibbsExpectation_cons_eq_kmsRatio_mul_peel ε β μ hsum C l hodd (hden C)]
      simp only [ScalarExchange.peelSum, map_sum, map_smul, smul_eq_mul,
        grandCanonicalGibbsExpectation, operatorProduct, Common.Statistics.zetaInt_fermion,
        Int.cast_neg, Int.cast_one, ξ])
  exact R.bloch_de_dominicis n C trivial

open Classical in
/-- The probability-weighted canonical-sector expectations of the same ordered product sum to
the grand-canonical Wick pairing expansion. The contractions on the right are grand-canonical;
an individual fixed-number state need not satisfy Wick's theorem. -/
theorem hasSum_weightedCanonicalGibbsExpectation_eq_sum_pairing
    (ε : Mode → ℝ) (β μ : ℝ) (hsum : EigenbasisGibbsSummable
      (Common.grandCanonicalEnergy (Config := Occupation Mode) ε μ) β)
    (n : ℕ) (C : Fin (2 * n) → Common.LadderLabel Mode) :
    HasSum (fun N : ℕ =>
      if hN : Nonempty (Common.ParticleNumberSector Mode (Occupation Mode) N) then
        letI : Nonempty (Common.ParticleNumberSector Mode (Occupation Mode) N) := hN
        (Common.grandCanonicalSectorProbability (Config := Occupation Mode) ε β μ hsum N : ℂ) *
          (Common.canonicalFullGibbsDensityOperator (Config := Occupation Mode) ε β N
            (Common.canonicalGibbsSummable_of_grandCanonical ε β μ N hsum)).expectation
              (operatorProduct (List.ofFn C))
      else 0)
      (∑ pairing : Pairing n,
        pairing.weight Common.Statistics.fermion *
          ∏ pr ∈ pairing.pairs,
            grandCanonicalGibbsExpectation ε β μ hsum [C pr.1, C pr.2]) := by
  rw [← grandCanonicalGibbsExpectation_eq_sum_pairing ε β μ hsum n C]
  exact Common.hasSum_grandCanonicalGibbsDensityOperator_expectation_canonical
    (Config := Occupation Mode) ε β μ hsum (operatorProduct (List.ofFn C))

end CompletedThermalLadder

/-- A bounded creation-annihilation bilinear has the diagonal Fermi--Dirac mean in the completed
normal Gibbs state. The mode type may be infinite and the chemical potential is explicit. -/
theorem grandCanonicalGibbsDensityOperator_expectation_create_comp_annihilate
    (ε : Mode → ℝ) (β μ : ℝ) (hsum : EigenbasisGibbsSummable
      (Common.grandCanonicalEnergy (Config := Occupation Mode) ε μ) β)
    (i j : Mode) :
    (Common.grandCanonicalGibbsDensityOperator
      (Config := Occupation Mode) ε β μ hsum).expectation
        (completedCreate j * completedAnnihilate i) =
      if i = j then (Common.thermalOccupation .fermion (fun k => ε k - μ) β i : ℂ) else 0 := by
  by_cases hij : i = j <;>
    simpa [CompletedThermalLadder.grandCanonicalGibbsExpectation,
      CompletedThermalLadder.operatorProduct_cons, CompletedThermalLadder.operatorProduct_nil,
      Common.freeThermalPairValue, eq_comm, hij] using
      CompletedThermalLadder.grandCanonicalGibbsExpectation_pair_eq_freeThermalPairValue
        ε β μ hsum (.creation j) (.annihilation i)

/-- The completed grand-canonical expectation of a one-body observable
supported on finitely many specified modes has the Fermi-weighted diagonal mean.
Neither the mode type nor the completed Fock space needs to be finite. The observable
must be a finite sum of bounded mode bilinears, not an arbitrary unbounded operator. -/
theorem grandCanonicalGibbsExpectation_sum_create_comp_annihilate
    (ε : Mode → ℝ) (β μ : ℝ) (hsum : QuantumTheory.EigenbasisGibbsSummable
      (Common.grandCanonicalEnergy (Config := Occupation Mode) ε μ) β)
    (s : Finset Mode) (a : Mode → Mode → ℂ) :
    (Common.grandCanonicalGibbsDensityOperator (Config := Occupation Mode) ε β μ hsum).expectation
        (∑ i ∈ s, ∑ j ∈ s, a i j • (completedCreate i * completedAnnihilate j)) =
      ∑ i ∈ s, a i i * (Common.thermalOccupation .fermion (fun k => ε k - μ) β i : ℂ) := by
  classical
  simp only [map_sum, map_smul,
    grandCanonicalGibbsDensityOperator_expectation_create_comp_annihilate, smul_eq_mul]
  apply Finset.sum_congr rfl
  intro i hi
  simp [mul_ite, hi]

/-- Fermi--Dirac occupation of one mode in the completed grand-canonical free
Gibbs state, for an arbitrary (possibly infinite) ordered mode type.
The single-mode number operator is bounded; only existence of the full-Fock
Gibbs density is required. No finite-mode sum or one-body trace formula occurs. -/
theorem grandCanonicalGibbsDensityOperator_expectation_completedNumberOperator
    (ε : Mode → ℝ) (β μ : ℝ) (hsum : EigenbasisGibbsSummable
      (Common.grandCanonicalEnergy (Config := Occupation Mode) ε μ) β)
    (i : Mode) :
    (Common.grandCanonicalGibbsDensityOperator
      (Config := Occupation Mode) ε β μ hsum).expectation (completedNumberOperator i) =
      (Common.thermalOccupation .fermion (fun k => ε k - μ) β i : ℂ) := by
  simpa only [completedCreate_comp_completedAnnihilate_eq_numberOperator, ite_true] using
    grandCanonicalGibbsDensityOperator_expectation_create_comp_annihilate ε β μ hsum i i

/-- Summing the Gibbs probabilities of configurations containing a mode gives
its Fermi–Dirac occupation. Only the proof using the bounded number operator
needs a choice of order on the modes. -/
theorem hasSum_grandCanonicalGibbsProbability_occupation {ι : Type*} [DecidableEq ι]
    (ε : ι → ℝ) (β μ : ℝ) (hsum : EigenbasisGibbsSummable
      (Common.grandCanonicalEnergy (Config := Occupation ι) ε μ) β) (i : ι) :
    HasSum (fun n : Occupation ι =>
      if i ∈ n then eigenbasisGibbsProbability (Common.grandCanonicalEnergy ε μ) β n else 0)
      (Common.thermalOccupation .fermion (fun j => ε j - μ) β i) := by
  letI : LinearOrder ι := (exists_wellFoundedLT ι).choose
  apply Complex.hasSum_ofReal.mp
  rw [← grandCanonicalGibbsDensityOperator_expectation_completedNumberOperator ε β μ hsum i]
  refine (hasSum_eigenbasisGibbsDensityOperator_expectation Common.completedHilbertBasis
    (Common.grandCanonicalEnergy (Config := Occupation ι) ε μ) β hsum _).congr_fun fun n => ?_
  by_cases hi : i ∈ n <;> simp [hi]

end
end Fermionic
end SecondQuantization
