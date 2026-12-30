import LeanCondensedMatter.Math.Analysis.InfiniteSum.FinsuppTrace
import LeanCondensedMatter.SecondQuantization.Bosonic.Algebra.CreationAnnihilation
import Mathlib.Analysis.Complex.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Basic

set_option linter.style.header false

/-!
# Bosonic ladder-operator diagonal-trace cyclicity

This file owns the occupation-basis reindexing needed to move one bosonic creation or annihilation
operator across `Finsupp.tsumTrace`. Convergence on one side gives convergence on the
other side with the same sum. No Hilbert-space trace class or Gibbs hypothesis is used.
-/

namespace SecondQuantization
namespace Bosonic

open Common

noncomputable section

variable {Mode : Type*}

/-- Each row has at most one contributing input, raised by one occupation. -/
private theorem annihilate_apply_coord (i : Mode) (x : FockSpace Mode) (n : Occupation Mode) :
    annihilate i x n =
      (Real.sqrt (n i + 1 : ℝ) : ℂ) * x (createOccupation i n) := by
  rw [(Finsupp.hasSum_linearMap_apply (annihilate i) x n).unique
    (hasSum_single (createOccupation i n) ?_)]
  · change Common.matrixCoeff (annihilate i) n (createOccupation i n) * _ = _
    simp [matrixCoeff_annihilate, removeOccupation_createOccupation]
  · intro a ha
    change Common.matrixCoeff (annihilate i) n a * x a = 0
    by_cases hi : a i = 0
    · simp [matrixCoeff_annihilate, hi]
    · have hne : n ≠ removeOccupation i a := by
        rintro rfl
        exact ha (createOccupation_removeOccupation_of_pos hi).symm
      rw [matrixCoeff_annihilate, ite_eq_right hne, zero_mul]

/-- The creation row is zero at empty occupation and otherwise has a unique predecessor. -/
private theorem create_apply_coord (i : Mode) (x : FockSpace Mode) (n : Occupation Mode) :
    create i x n =
      (Real.sqrt (n i : ℝ) : ℂ) * x (removeOccupation i n) := by
  rw [(Finsupp.hasSum_linearMap_apply (create i) x n).unique
    (hasSum_single (removeOccupation i n) ?_)]
  · change Common.matrixCoeff (create i) n (removeOccupation i n) * _ = _
    by_cases hi : n i = 0
    · have hne : n ≠ createOccupation i (removeOccupation i n) :=
        fun h => not_mem_range_createOccupation_of_zero hi ⟨_, h.symm⟩
      simp [matrixCoeff_create, hi, hne]
    · obtain ⟨a, rfl⟩ : n ∈ Set.range (createOccupation i) :=
        ⟨_, createOccupation_removeOccupation_of_pos hi⟩
      simp [matrixCoeff_create, removeOccupation_createOccupation]
  · intro a ha
    change Common.matrixCoeff (create i) n a * x a = 0
    have hne : n ≠ createOccupation i a := by
      rintro rfl
      exact ha (removeOccupation_createOccupation i a).symm
    rw [matrixCoeff_create, ite_eq_right hne, zero_mul]

/-- Reindex a diagonal supported on the image of the creation shift. -/
private theorem hasSum_createOccupation_iff (i : Mode) (f : Occupation Mode → ℂ) {z : ℂ}
    (hz : ∀ n : Occupation Mode, n i = 0 → f n = 0) :
    HasSum (fun n => f (createOccupation i n)) z ↔ HasSum f z := by
  apply (createOccupation_injective i).hasSum_iff
  intro n hn
  exact hz n (by
    by_contra hi
    exact hn ⟨_, createOccupation_removeOccupation_of_pos hi⟩)

/-- Diagonal `Finsupp.tsumTrace` cyclicity for one annihilation operator, proved by occupation reindexing. -/
theorem hasSum_diagonal_annihilate_comp (i : Mode)
    (A : FockSpace Mode →ₗ[ℂ] FockSpace Mode)
    (hA : Summable fun n => Common.matrixCoeff (A.comp (annihilate i)) n n) :
    HasSum (fun n => Common.matrixCoeff ((annihilate i).comp A) n n)
      (Finsupp.tsumTrace (A.comp (annihilate i)) hA) := by
  let f : Occupation Mode → ℂ := fun n =>
    Common.matrixCoeff (A.comp (annihilate i)) n n
  have hpoint : ∀ n : Occupation Mode,
      Common.matrixCoeff ((annihilate i).comp A) n n = f (createOccupation i n) := by
    intro n
    unfold f Common.matrixCoeff
    change annihilate i (A (basisState n)) n =
      (A (annihilate i (basisState (createOccupation i n)))) (createOccupation i n)
    rw [annihilate_apply_coord, annihilate_basisState_eq, removeOccupation_createOccupation,
      createOccupation_apply_same]
    simp only [map_smul, Finsupp.smul_apply, smul_eq_mul, Nat.cast_add, Nat.cast_one]
  refine ((hasSum_createOccupation_iff i f ?_).mpr hA.hasSum).congr_fun hpoint
  intro n hi
  unfold f Common.matrixCoeff
  change (A (annihilate i (basisState n))) n = 0
  rw [annihilate_basisState_of_zero hi, map_zero]
  rfl

/-- Diagonal `Finsupp.tsumTrace` cyclicity for one creation operator, proved by occupation reindexing. -/
theorem hasSum_diagonal_create_comp (i : Mode)
    (A : FockSpace Mode →ₗ[ℂ] FockSpace Mode)
    (hA : Summable fun n => Common.matrixCoeff (A.comp (create i)) n n) :
    HasSum (fun n => Common.matrixCoeff ((create i).comp A) n n)
      (Finsupp.tsumTrace (A.comp (create i)) hA) := by
  let f : Occupation Mode → ℂ := fun n =>
    Common.matrixCoeff ((create i).comp A) n n
  have hpoint : ∀ n : Occupation Mode,
      Common.matrixCoeff (A.comp (create i)) n n = f (createOccupation i n) := by
    intro n
    unfold f Common.matrixCoeff
    change (A (create i (basisState n))) n =
      create i (A (basisState (createOccupation i n))) (createOccupation i n)
    rw [create_basisState_eq, map_smul, Finsupp.smul_apply, create_apply_coord,
      removeOccupation_createOccupation, createOccupation_apply_same]
    simp only [smul_eq_mul, Nat.cast_add, Nat.cast_one]
  refine (hasSum_createOccupation_iff i f ?_).mp
    (hA.hasSum.congr_fun fun n => (hpoint n).symm)
  intro n hi
  unfold f Common.matrixCoeff
  change create i (A (basisState n)) n = 0
  rw [create_apply_coord, hi]
  simp

end
end Bosonic
end SecondQuantization
