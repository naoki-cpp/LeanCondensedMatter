import LeanCondensedMatter.Math.LinearAlgebra.Finsupp.Operator
import LeanCondensedMatter.SecondQuantization.Fermionic.Algebra.CanonicalAnticommutationRelations
import LeanCondensedMatter.SecondQuantization.Common.Algebra.ExchangeAlgebra
import Mathlib.Tactic.Abel

set_option linter.style.header false

/-!
# The fermionic number operator, and the reordering identity `c_i c_i† = id - N_i`

The single-mode number operator is the diagonal occupation projector, independent of mode order.
The identity `Nᵢ = cᵢ† cᵢ` is recovered from the signed ladder representation.
The concrete exchange-algebra instance supplies the reordering identity `cᵢ cᵢ† = id - Nᵢ`.
-/

namespace SecondQuantization
namespace Fermionic

variable {Mode : Type*}

section NumberOperator

variable [DecidableEq Mode]

/-- The single-mode number operator is the diagonal projector onto occupations containing `i`. -/
noncomputable def numberOperator (i : Mode) :
    OccupationFock Mode →ₗ[ℂ] OccupationFock Mode :=
  Finsupp.diagonalOperator (fun n : Occupation Mode => if i ∈ n then (1 : ℂ) else 0)

/-- Occupation-basis vectors have number eigenvalue zero or one. -/
theorem numberOperator_basisState (i : Mode) (n : Occupation Mode) :
    numberOperator i (basisState n) = if i ∈ n then basisState n else 0 := by
  change Finsupp.diagonalOperator _ (Common.basisState n) = _
  rw [Finsupp.diagonalOperator_single]
  by_cases hi : i ∈ n <;> simp [hi, basisState]

/-- **`Nᵢ` is idempotent**: its diagonal occupation eigenvalues are zero or one. -/
theorem numberOperator_comp_self (i : Mode) :
    (numberOperator i).comp (numberOperator i) = numberOperator i := by
  simp only [numberOperator, ← Module.End.mul_eq_comp, ← map_mul]
  congr 1
  funext n
  by_cases hi : i ∈ n <;> simp [hi]

end NumberOperator

variable [LinearOrder Mode]

/-- The fermionic exchange algebra. -/
noncomputable instance exchangeAlgebra :
    Common.ExchangeAlgebra Common.Statistics.fermion Mode (Occupation Mode) where
  annihilate := annihilate
  create := create
  annihilate_create i j := by
    simpa [Common.exchangeCommutator, Common.Statistics.zetaInt_fermion] using
      anticomm_annihilate_create i j
  annihilate_annihilate i j := by
    simpa [Common.exchangeCommutator, Common.Statistics.zetaInt_fermion] using
      anticomm_annihilate_annihilate i j
  create_create i j := by
    simpa [Common.exchangeCommutator, Common.Statistics.zetaInt_fermion] using
      anticomm_create_create i j

/-- The signed fermionic ladder representation recovers the order-independent occupation
projector: `cᵢ† cᵢ = Nᵢ`. -/
theorem create_comp_annihilate_eq_numberOperator (i : Mode) :
    (create i).comp (annihilate i) = numberOperator i := by
  apply Common.linearMap_ext_basisState
  intro n
  change create i (annihilate i (basisState n)) = numberOperator i (basisState n)
  rw [numberOperator_basisState]
  by_cases hi : i ∈ n
  · rw [ite_eq_left hi]
    have hnotmem : i ∉ removeOccupation i n := Finset.notMem_erase i n
    have heq : insertOccupation i (removeOccupation i n) = n := by
      rw [insertOccupation, removeOccupation, Finset.insert_erase hi]
    rw [annihilate_basisState_of_mem hi, map_smul, create_basisState_of_not_mem hnotmem,
      fermionSign_removeOccupation_of_not_lt (lt_irrefl i), heq, smul_smul,
      fermionSign_sq_complex, one_smul]
  · rw [ite_eq_right hi, annihilate_basisState_of_not_mem hi, map_zero]

/-- **`cᵢ cᵢ†` is idempotent**: `(cᵢ cᵢ†)(cᵢ cᵢ†) = cᵢ cᵢ†`, from `cᵢ cᵢ† = id - Nᵢ`
and `Nᵢ`'s idempotency. -/
theorem annihilate_comp_create_comp_self (i : Mode) :
    ((annihilate i).comp (create i)).comp ((annihilate i).comp (create i)) =
      (annihilate i).comp (create i) := by
  have horder : (annihilate i).comp (create i) = LinearMap.id - numberOperator i := by
    have h := Common.annihilate_comp_create_self (s := Common.Statistics.fermion)
      (Config := Occupation Mode) i
    rw [Common.Statistics.zetaInt_fermion, Int.cast_neg, Int.cast_one, neg_one_smul,
      ← sub_eq_add_neg] at h
    change (annihilate i).comp (create i) =
      LinearMap.id - (create i).comp (annihilate i) at h
    rwa [create_comp_annihilate_eq_numberOperator] at h
  simp only [horder, LinearMap.sub_comp, LinearMap.comp_sub,
    LinearMap.id_comp, LinearMap.comp_id, numberOperator_comp_self]
  abel

end Fermionic
end SecondQuantization
