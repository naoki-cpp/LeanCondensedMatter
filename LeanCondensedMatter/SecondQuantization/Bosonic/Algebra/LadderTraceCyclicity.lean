import LeanCondensedMatter.Math.Analysis.InfiniteSum.FinsuppTrace
import LeanCondensedMatter.SecondQuantization.Bosonic.Algebra.CreationAnnihilation
import Mathlib.Analysis.Complex.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Basic

set_option linter.style.header false

/-!
# Bosonic ladder-operator diagonal-trace cyclicity

This file owns the occupation-basis reindexing needed to move one bosonic creation or annihilation
operator across `Finsupp.tsumTrace`. These are identities of diagonal sums, not assertions
of summability or Hilbert-space trace class. No Gibbs or KMS hypothesis is used.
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
  rw [Finsupp.linearMap_apply_eq_tsum, tsum_eq_single (createOccupation i n)]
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
  rw [Finsupp.linearMap_apply_eq_tsum, tsum_eq_single (removeOccupation i n)]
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
private theorem tsum_createOccupation (i : Mode) (f : Occupation Mode → ℂ)
    (hz : ∀ n : Occupation Mode, n i = 0 → f n = 0) :
    ∑' n, f (createOccupation i n) = ∑' n, f n := by
  apply (createOccupation_injective i).tsum_eq
  intro n hn
  exact ⟨_, createOccupation_removeOccupation_of_pos fun hi => hn (hz n hi)⟩

/-- Diagonal `Finsupp.tsumTrace` cyclicity for one annihilation operator, proved by occupation reindexing. -/
theorem tsumTrace_annihilate_comp (i : Mode)
    (A : FockSpace Mode →ₗ[ℂ] FockSpace Mode) :
    Finsupp.tsumTrace ((annihilate i).comp A) =
      Finsupp.tsumTrace (A.comp (annihilate i)) := by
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
  refine (tsum_congr hpoint).trans (tsum_createOccupation i f ?_)
  intro n hi
  unfold f Common.matrixCoeff
  change (A (annihilate i (basisState n))) n = 0
  rw [annihilate_basisState_of_zero hi, map_zero]
  rfl

/-- Diagonal `Finsupp.tsumTrace` cyclicity for one creation operator, proved by occupation reindexing. -/
theorem tsumTrace_create_comp (i : Mode)
    (A : FockSpace Mode →ₗ[ℂ] FockSpace Mode) :
    Finsupp.tsumTrace ((create i).comp A) =
      Finsupp.tsumTrace (A.comp (create i)) := by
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
  symm
  refine (tsum_congr hpoint).trans (tsum_createOccupation i f ?_)
  intro n hi
  unfold f Common.matrixCoeff
  change create i (A (basisState n)) n = 0
  rw [create_apply_coord, hi]
  simp

end
end Bosonic
end SecondQuantization
