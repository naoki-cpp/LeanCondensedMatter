import LeanCondensedMatter.SecondQuantization.Common.Thermal.PartitionFunction
import LeanCondensedMatter.SecondQuantization.Common.Thermal.GrandCanonical
import LeanCondensedMatter.SecondQuantization.Common.Thermal.Occupation
import LeanCondensedMatter.Math.Algebra.QCommutator
import LeanCondensedMatter.SecondQuantization.Common.Algebra.FieldLabel
import LeanCondensedMatter.Math.OperatorAlgebra.TraceClass.Ops
import LeanCondensedMatter.SecondQuantization.Fermionic.CompletedSpace.CanonicalAnticommutationRelations
import LeanCondensedMatter.SecondQuantization.Fermionic.Thermal.Completed.Gibbs
import LeanCondensedMatter.SecondQuantization.Common.Thermal.CanonicalGrandCanonicalCompatibility
import LeanCondensedMatter.SecondQuantization.Common.Thermal.BlochDeDominicis.ExpectationRecursion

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

/-- The bounded completed-Fock-space operator represented by a thermal ladder label. -/
noncomputable def operator : Common.FieldLabel Mode →
    CompletedFockSpace Mode →L[ℂ] CompletedFockSpace Mode
  | .creation i => completedCreate i
  | .annihilation i => completedAnnihilate i

@[simp]
theorem operator_create (i : Mode) :
    operator (Common.FieldLabel.creation i) = completedCreate i := rfl

@[simp]
theorem operator_annihilate (i : Mode) :
    operator (Common.FieldLabel.annihilation i) = completedAnnihilate i := rfl

/-- Uniform completed free-Gibbs intertwining for a creation or annihilation operator. -/
theorem grandCanonicalGibbsDensityOperator_comp_operator
    (ε : Mode → ℝ) (β μ : ℝ) (hsum : EigenbasisGibbsSummable
      (Common.grandCanonicalEnergy (Config := Occupation Mode) ε μ) β)
    (C : Common.FieldLabel Mode) :
    (Common.grandCanonicalGibbsDensityOperator (Config := Occupation Mode) ε β μ hsum).op * operator C =
      C.kmsFactor (fun i => ε i - μ) β •
        (operator C *
          (Common.grandCanonicalGibbsDensityOperator (Config := Occupation Mode) ε β μ hsum).op) := by
  cases C with
  | creation i =>
      simpa only [operator_create, Common.FieldLabel.kmsFactor, Common.FieldLabel.energyShift,
        Complex.ofReal_neg, Complex.ofReal_mul, neg_mul] using grandCanonicalGibbsDensityOperator_comp_create ε β μ hsum i
  | annihilation i =>
      simpa only [operator_annihilate, Common.FieldLabel.kmsFactor, Common.FieldLabel.energyShift,
        mul_neg, neg_neg, Complex.ofReal_mul] using grandCanonicalGibbsDensityOperator_comp_annihilate ε β μ hsum i

/-- Uniform completed CAR: the anticommutator of any two thermal ladder operators is their scalar
coefficient times the identity. -/
theorem completedAnticomm_operator_operator
    (C D : Common.FieldLabel Mode) :
    ScalarExchange.qCommutator (-1 : ℂ) (operator C) (operator D) =
      Common.FieldLabel.exchangeValue .fermion C D •
        ContinuousLinearMap.id ℂ (CompletedFockSpace Mode) := by
  cases C <;> cases D <;>
    simp only [operator_create, operator_annihilate, completedAnticomm_create_create,
      completedAnticomm_create_annihilate, completedAnticomm_annihilate_create,
      completedAnticomm_annihilate_annihilate, Common.FieldLabel.exchangeValue,
      Common.Statistics.zetaInt_fermion, Int.cast_neg, Int.cast_one, neg_neg,
      ite_smul, one_smul, zero_smul]


/-- Right-associated bounded product of completed thermal ladder operators. -/
noncomputable def operatorProduct (l : List (Common.FieldLabel Mode)) :
    CompletedFockSpace Mode →L[ℂ] CompletedFockSpace Mode :=
  (l.map operator).prod

@[simp]
theorem operatorProduct_nil :
    operatorProduct ([] : List (Common.FieldLabel Mode)) = 1 := rfl

@[simp]
theorem operatorProduct_cons (C : Common.FieldLabel Mode)
    (t : List (Common.FieldLabel Mode)) :
    operatorProduct (C :: t) = operator C * operatorProduct t := by
  simp only [operatorProduct, List.map_cons, List.prod_cons]

/-- Products respect list concatenation. -/
theorem operatorProduct_append (l₁ l₂ : List (Common.FieldLabel Mode)) :
    operatorProduct (l₁ ++ l₂) = operatorProduct l₁ * operatorProduct l₂ := by
  simp [operatorProduct, List.map_append, List.prod_append]

/-- Canonical completed free-Gibbs expectation of an ordered thermal-ladder list. -/
noncomputable def grandCanonicalGibbsExpectation
    (ε : Mode → ℝ) (β μ : ℝ) (hsum : EigenbasisGibbsSummable
      (Common.grandCanonicalEnergy (Config := Occupation Mode) ε μ) β)
    (l : List (Common.FieldLabel Mode)) : ℂ :=
  (Common.grandCanonicalGibbsDensityOperator (Config := Occupation Mode) ε β μ hsum).expectation (operatorProduct l)

@[simp]
theorem grandCanonicalGibbsExpectation_nil
    (ε : Mode → ℝ) (β μ : ℝ) (hsum : EigenbasisGibbsSummable
      (Common.grandCanonicalEnergy (Config := Occupation Mode) ε μ) β) :
    grandCanonicalGibbsExpectation ε β μ hsum [] = 1 := by
  rw [grandCanonicalGibbsExpectation, operatorProduct_nil]
  exact DensityOperator.expectation_id _

/-- Expectation-level exchange formula before the KMS rotation of the final term. -/
theorem grandCanonicalGibbsExpectation_cons_eq_peel_add_rotated
    (ε : Mode → ℝ) (β μ : ℝ) (hsum : EigenbasisGibbsSummable
      (Common.grandCanonicalEnergy (Config := Occupation Mode) ε μ) β)
    (C₁ : Common.FieldLabel Mode) (l : List (Common.FieldLabel Mode)) :
    grandCanonicalGibbsExpectation ε β μ hsum (C₁ :: l) =
      (Common.grandCanonicalGibbsDensityOperator (Config := Occupation Mode) ε β μ hsum).expectation (ScalarExchange.peelSum operator (Common.FieldLabel.exchangeValue .fermion C₁) (-1 : ℂ) l) +
        ((-1 : ℂ) ^ l.length) * grandCanonicalGibbsExpectation ε β μ hsum (l ++ [C₁]) := by
  have hpeel := ScalarExchange.mul_prod_eq_peelSum
    operator (Common.FieldLabel.exchangeValue .fermion C₁) (-1 : ℂ) (operator C₁) l
    (fun D _ => sub_eq_iff_eq_add.mp (completedAnticomm_operator_operator C₁ D))
  rw [grandCanonicalGibbsExpectation, operatorProduct_cons, operatorProduct, hpeel]
  rw [map_add, map_smul]
  simp only [smul_eq_mul]
  rw [grandCanonicalGibbsExpectation, operatorProduct_append]
  simp [operatorProduct]

/-- Completed free-Gibbs KMS rotation for one thermal ladder and an arbitrary bounded operator:
`⟨C A⟩β = gβ(C) ⟨A C⟩β`.  The scalar `gβ(C)` is the same factor appearing in
`ρβ C = gβ(C) C ρβ`. -/
theorem grandCanonicalGibbsExpectation_operator_comp
    (ε : Mode → ℝ) (β μ : ℝ) (hsum : EigenbasisGibbsSummable
      (Common.grandCanonicalEnergy (Config := Occupation Mode) ε μ) β)
    (C : Common.FieldLabel Mode)
    (A : CompletedFockSpace Mode →L[ℂ] CompletedFockSpace Mode) :
    (Common.grandCanonicalGibbsDensityOperator (Config := Occupation Mode) ε β μ hsum).expectation (operator C * A) =
      C.kmsFactor (fun i => ε i - μ) β *
        (Common.grandCanonicalGibbsDensityOperator (Config := Occupation Mode) ε β μ hsum).expectation (A * operator C) := by
  exact DensityOperator.expectation_comp_rotate_of_intertwine
    (Common.grandCanonicalGibbsDensityOperator (Config := Occupation Mode) ε β μ hsum)
    (operator C) A (C.kmsFactor (fun i => ε i - μ) β)
    (grandCanonicalGibbsDensityOperator_comp_operator ε β μ hsum C)

/-- For an odd tail, completed CAR exchange followed by KMS rotation solves the wrapped term.
For the head-first order the coefficient is `q / (q + 1)`: the occupation for a creation
head and its complement for an annihilation head, with `q = exp(-β ΔE)`.
Compare Schönhammer, arXiv:1707.05111, (25)–(28), upper sign, where (27) has the rotated order. -/
theorem grandCanonicalGibbsExpectation_cons_eq_kmsRatio_mul_peel
    (ε : Mode → ℝ) (β μ : ℝ) (hsum : EigenbasisGibbsSummable
      (Common.grandCanonicalEnergy (Config := Occupation Mode) ε μ) β)
    (C : Common.FieldLabel Mode) (l : List (Common.FieldLabel Mode)) (hodd : Odd l.length) :
    grandCanonicalGibbsExpectation ε β μ hsum (C :: l) =
      (C.kmsFactor (fun i => ε i - μ) β / (C.kmsFactor (fun i => ε i - μ) β + 1)) *
        (Common.grandCanonicalGibbsDensityOperator (Config := Occupation Mode) ε β μ hsum).expectation
          (ScalarExchange.peelSum operator (Common.FieldLabel.exchangeValue .fermion C) (-1 : ℂ) l) := by
  have hpeel := grandCanonicalGibbsExpectation_cons_eq_peel_add_rotated ε β μ hsum C l
  rw [hodd.neg_one_pow] at hpeel
  have hkms : grandCanonicalGibbsExpectation ε β μ hsum (C :: l) =
      C.kmsFactor (fun i => ε i - μ) β * grandCanonicalGibbsExpectation ε β μ hsum (l ++ [C]) := by
    rw [grandCanonicalGibbsExpectation, operatorProduct_cons,
      grandCanonicalGibbsExpectation_operator_comp ε β μ hsum C,
      grandCanonicalGibbsExpectation, operatorProduct_append]
    simp
  have hden : C.kmsFactor (fun i => ε i - μ) β - (-1 : ℂ) ≠ 0 := by
    apply sub_ne_zero.mpr
    simpa using (C.kmsFactor_ne_zetaInt_iff .fermion (fun i => ε i - μ) β).mpr (by simp)
  simpa only [sub_neg_eq_add] using
    ScalarExchange.eq_ratio_mul_of_exchange_rotation hpeel hkms hden

/-- The completed Gibbs two-point function is the common free contraction, including
both orderings and the vanishing like-field contractions. -/
theorem grandCanonicalGibbsExpectation_pair_eq_freeThermalPairValue
    (ε : Mode → ℝ) (β μ : ℝ) (hsum : EigenbasisGibbsSummable
      (Common.grandCanonicalEnergy (Config := Occupation Mode) ε μ) β)
    (C D : Common.FieldLabel Mode) :
    grandCanonicalGibbsExpectation ε β μ hsum [C, D] =
      Common.freeThermalPairValue .fermion (fun i => ε i - μ) β C D := by
  rw [grandCanonicalGibbsExpectation_cons_eq_kmsRatio_mul_peel ε β μ hsum C [D] (by simp)]
  have hone : (1 : CompletedFockSpace Mode →L[ℂ] CompletedFockSpace Mode) =
      ContinuousLinearMap.id ℂ (CompletedFockSpace Mode) := rfl
  simpa [ScalarExchange.peelSum, hone] using
    Common.kmsRatio_mul_exchangeValue_eq_freeThermalPairValue .fermion
      (fun i => ε i - μ) β C D (by rw [Common.FieldLabel.kmsFactor_ne_zetaInt_iff]; simp)

open Combinatorics

/-- The completed free-fermion Gibbs expectation as an implementation of the generic
Bloch--de Dominicis pairing-recursion contract. -/
noncomputable def grandCanonicalGibbsExpectationRecursion
    (ε : Mode → ℝ) (β μ : ℝ) (hsum : EigenbasisGibbsSummable
      (Common.grandCanonicalEnergy (Config := Occupation Mode) ε μ) β) :
    Common.BlochDeDominicis.ExpectationPairingRecursion
      (Common.FieldLabel Mode) Common.Statistics.fermion where
  expectation := grandCanonicalGibbsExpectation ε β μ hsum
  pairValue := Common.freeThermalPairValue .fermion (fun i => ε i - μ) β
  admissible := fun _ _ => True
  expectation_nil := grandCanonicalGibbsExpectation_nil ε β μ hsum
  admissible_erase := fun _ _ _ _ => trivial
  expectation_succ := by
    intro n C _
    rw [List.ofFn_succ, grandCanonicalGibbsExpectation_cons_eq_kmsRatio_mul_peel
      ε β μ hsum _ _ (by rw [List.length_ofFn]; exact ⟨n, rfl⟩)]
    simpa only [ScalarExchange.peelSum, map_sum, map_smul, smul_eq_mul,
      grandCanonicalGibbsExpectation, operatorProduct, Common.Statistics.zetaInt_fermion,
      Int.cast_neg, Int.cast_one, sub_neg_eq_add] using!
      (Common.BlochDeDominicis.indexedPeel_sum_eq_firstPair
        (-1 : ℂ)
        ((C 0).kmsFactor (fun i => ε i - μ) β /
          ((C 0).kmsFactor (fun i => ε i - μ) β - (Common.Statistics.fermion.zetaInt : ℂ)))
        (Common.FieldLabel.exchangeValue .fermion (C 0))
        (Common.freeThermalPairValue .fermion (fun i => ε i - μ) β (C 0))
        (grandCanonicalGibbsExpectation ε β μ hsum)
        (fun i : Fin (2 * n + 1) => C i.succ)
        (fun j => Common.kmsRatio_mul_exchangeValue_eq_freeThermalPairValue .fermion
          (fun i => ε i - μ) β (C 0) (C j.succ)
          (by rw [Common.FieldLabel.kmsFactor_ne_zetaInt_iff]; simp)))

/-- Completed free-fermion Bloch--de Dominicis expansion obtained by feeding the completed Gibbs
recursion data into the common pairing induction. -/
theorem grandCanonicalGibbsExpectation_eq_sum_pairing
    (ε : Mode → ℝ) (β μ : ℝ) (hsum : EigenbasisGibbsSummable
      (Common.grandCanonicalEnergy (Config := Occupation Mode) ε μ) β)
    (n : ℕ) (C : Fin (2 * n) → Common.FieldLabel Mode) :
    grandCanonicalGibbsExpectation ε β μ hsum (List.ofFn C) =
      ∑ pairing : Pairing n,
        pairing.weight Common.Statistics.fermion *
          ∏ pr ∈ pairing.pairs,
            grandCanonicalGibbsExpectation ε β μ hsum [C pr.1, C pr.2] := by
  simpa only [grandCanonicalGibbsExpectationRecursion,
    grandCanonicalGibbsExpectation_pair_eq_freeThermalPairValue] using
    (Common.BlochDeDominicis.ExpectationPairingRecursion.bloch_de_dominicis
      (grandCanonicalGibbsExpectationRecursion ε β μ hsum) n C trivial)

open Classical in
/-- The grand-canonical fermionic Wick pairing sum is also the
probability-weighted mixture of the fixed-particle-number canonical
expectations of the same ordered product. This identity does not assert
Wick factorization in any individual canonical sector. -/
theorem grandCanonicalGibbsExpectation_tsum_canonical_eq_sum_pairing
    (ε : Mode → ℝ) (β μ : ℝ) (hsum : EigenbasisGibbsSummable
      (Common.grandCanonicalEnergy (Config := Occupation Mode) ε μ) β)
    (n : ℕ) (C : Fin (2 * n) → Common.FieldLabel Mode) :
    (∑' N : ℕ,
      if hN : Nonempty (Common.ParticleNumberSector Mode (Occupation Mode) N) then
        letI : Nonempty (Common.ParticleNumberSector Mode (Occupation Mode) N) := hN
        (Common.grandCanonicalSectorProbability (Config := Occupation Mode) ε β μ N : ℂ) *
          (Common.canonicalFullGibbsDensityOperator (Config := Occupation Mode) ε β N
            (Common.canonicalGibbsSummable_of_grandCanonical ε β μ N hsum)).expectation
              (operatorProduct (List.ofFn C))
      else 0) =
      ∑ pairing : Pairing n,
        pairing.weight Common.Statistics.fermion *
          ∏ pr ∈ pairing.pairs,
            grandCanonicalGibbsExpectation ε β μ hsum [C pr.1, C pr.2] := by
  rw [(Common.hasSum_grandCanonicalGibbsDensityOperator_expectation_canonical
    (Config := Occupation Mode) ε β μ hsum (operatorProduct (List.ofFn C))).tsum_eq]
  exact grandCanonicalGibbsExpectation_eq_sum_pairing ε β μ hsum n C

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
  simpa [CompletedThermalLadder.grandCanonicalGibbsExpectation,
    CompletedThermalLadder.operatorProduct_cons, CompletedThermalLadder.operatorProduct_nil,
    Common.freeThermalPairValue, eq_comm] using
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

end
end Fermionic
end SecondQuantization
