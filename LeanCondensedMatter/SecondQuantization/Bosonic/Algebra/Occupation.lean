import Mathlib.Data.Finsupp.Basic
import Mathlib.Algebra.BigOperators.Finsupp.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import LeanCondensedMatter.SecondQuantization.Common.Algebra.OccupationBasis
import LeanCondensedMatter.SecondQuantization.Common.Algebra.AlgebraicFock

set_option linter.style.header false

/-!
# Bosonic occupation-number states and algebraic Fock representation

A bosonic occupation state is a finitely supported function `Mode →₀ ℕ`. The support is finite even
when the mode type is not, so the occupation bookkeeping does not require `[Fintype Mode]`.

This file equips bosonic occupation states with the common occupation-basis interface and the total
particle-number grading and defines the algebraic Fock space as the free complex vector space
on bosonic occupation states. No Hilbert-space completion or operator-domain theory is included.
-/

namespace SecondQuantization
namespace Bosonic

variable {Mode : Type*}

/-- A finitely supported bosonic occupation-number state. -/
abbrev Occupation (Mode : Type*) := Mode →₀ ℕ

/-- The zero-particle occupation configuration. -/
def vacuum : Occupation Mode := 0

/-- The algebraic bosonic Fock space on occupation-number states. -/
abbrev FockSpace (Mode : Type*) :=
  Common.AlgebraicFock (Occupation Mode)

/-- The basis vector corresponding to occupation state `n`. -/
noncomputable def basisState (n : Occupation Mode) : FockSpace Mode :=
  Common.basisState n

/-- The basis vector of the zero-occupation state. -/
noncomputable def fockVacuum : FockSpace Mode := basisState vacuum

/-- The shared occupation-basis interface for bosonic occupation states. -/
instance occupationBasis : Common.OccupationBasis Mode (Occupation Mode) where
  vacuum := vacuum
  occupation n i := n i
  occupation_vacuum i := by simp [vacuum]
  support n := n.support
  mem_support_iff n i := Finsupp.mem_support_iff
  ext {m n} h := Finsupp.ext h

/-- Bosonic spelling of the statistics-independent particle-number grade from `Common`. -/
noncomputable abbrev particleNumber (n : Occupation Mode) : ℕ :=
  Common.particleNumber (Mode := Mode) (Config := Occupation Mode) n

/-- The common particle-number grade agrees with the native finitely-supported occupation sum. -/
theorem particleNumber_eq_finsupp_sum (n : Occupation Mode) :
    particleNumber n = n.sum fun _ k => k := by
  rfl

@[simp]
theorem particleNumber_zero : particleNumber (0 : Occupation Mode) = 0 := by
  rw [particleNumber_eq_finsupp_sum]
  simp

theorem particleNumber_add (m n : Occupation Mode) :
    particleNumber (m + n) = particleNumber m + particleNumber n := by
  rw [particleNumber_eq_finsupp_sum, particleNumber_eq_finsupp_sum,
    particleNumber_eq_finsupp_sum]
  exact Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl)

section FiniteMode

variable [Fintype Mode]

/-- On a finite mode type, the total particle number is the sum of the mode occupations. -/
theorem particleNumber_eq_sum_univ (n : Occupation Mode) :
    particleNumber n = ∑ i, n i := by
  rw [particleNumber_eq_finsupp_sum]
  simp only [Finsupp.sum]
  apply Finset.sum_subset (Finset.subset_univ _)
  intro i _ hi
  simp only [Finsupp.mem_support_iff, not_not] at hi
  simp [hi]

end FiniteMode

/-- Every mode occupation is bounded by the total particle number. -/
theorem occupation_le_particleNumber (n : Occupation Mode) (i : Mode) :
    n i ≤ particleNumber n := by
  classical
  rw [particleNumber_eq_finsupp_sum, Finsupp.sum]
  by_cases hi : i ∈ n.support
  · exact Finset.single_le_sum (fun j _ => Nat.zero_le (n j)) hi
  · have hi0 : n i = 0 := by
      simpa only [Finsupp.mem_support_iff, not_not] using hi
    simp [hi0]

/-- For finitely many modes, the bosonic fixed-particle-number occupation sector is
finite, even though the full bosonic occupation space is infinite. -/
instance finiteParticleNumberSector [Finite Mode] (N : ℕ) :
    Finite (Common.ParticleNumberSector Mode (Occupation Mode) N) := by
  classical
  letI : Fintype Mode := Fintype.ofFinite Mode
  let encode : Common.ParticleNumberSector Mode (Occupation Mode) N →
      Mode → Fin (N + 1) :=
    fun n i => ⟨n.val i, Nat.lt_succ_of_le (by
      calc
        n.val i ≤ particleNumber n.val := occupation_le_particleNumber n.val i
        _ = N := n.property)⟩
  refine Finite.of_injective encode ?_
  intro n m h
  apply Subtype.ext
  apply Finsupp.ext
  intro i
  exact congrArg Fin.val (congrFun h i)

/-- If a bosonic mode exists, every prescribed particle number can be realized. -/
instance nonemptyParticleNumberSector [Nonempty Mode] (N : ℕ) :
    Nonempty (Common.ParticleNumberSector Mode (Occupation Mode) N) := by
  classical
  obtain ⟨i⟩ := ‹Nonempty Mode›
  refine ⟨⟨Finsupp.single i N, ?_⟩⟩
  change particleNumber (Finsupp.single i N : Occupation Mode) = N
  rw [particleNumber_eq_finsupp_sum]
  simp

/-- The occupation state with one particle in mode `i`. -/
noncomputable def singleOccupation (i : Mode) : Occupation Mode := Finsupp.single i 1

@[simp]
theorem particleNumber_singleOccupation (i : Mode) :
    particleNumber (singleOccupation i : Occupation Mode) = 1 := by
  rw [particleNumber_eq_finsupp_sum]
  simp [singleOccupation]

/-- Add one particle in mode `i`. -/
noncomputable def createOccupation (i : Mode) (n : Occupation Mode) : Occupation Mode :=
  n + singleOccupation i

@[simp]
theorem particleNumber_createOccupation (i : Mode) (n : Occupation Mode) :
    particleNumber (createOccupation i n) = particleNumber n + 1 := by
  rw [createOccupation, particleNumber_add, particleNumber_singleOccupation]

@[simp]
theorem createOccupation_apply_same (i : Mode) (n : Occupation Mode) :
    createOccupation i n i = n i + 1 := by
  simp [createOccupation, singleOccupation]

theorem createOccupation_apply_ne {i j : Mode} (h : j ≠ i) (n : Occupation Mode) :
    createOccupation i n j = n j := by
  simp [createOccupation, singleOccupation, h]

/-- Creating at mode `i` cannot produce a configuration with zero occupancy there. -/
theorem not_mem_range_createOccupation_of_zero {i : Mode} {n : Occupation Mode}
    (hni : n i = 0) : n ∉ Set.range (createOccupation i) := by
  rintro ⟨m, rfl⟩
  simp at hni

/-- Remove one particle from mode `i`, with zero left unchanged. -/
noncomputable def removeOccupation (i : Mode) (n : Occupation Mode) : Occupation Mode :=
  n.update i (n i - 1)

@[simp]
theorem removeOccupation_apply_same (i : Mode) (n : Occupation Mode) :
    removeOccupation i n i = n i - 1 := by
  classical
  simp [removeOccupation, Finsupp.update_apply]

theorem removeOccupation_apply_ne {i j : Mode} (h : j ≠ i) (n : Occupation Mode) :
    removeOccupation i n j = n j := by
  classical
  simp [removeOccupation, Finsupp.update_apply, h]

theorem createOccupation_removeOccupation_of_pos {i : Mode} {n : Occupation Mode} (h : n i ≠ 0) :
    createOccupation i (removeOccupation i n) = n := by
  ext j
  rcases eq_or_ne j i with rfl | hj
  · rw [createOccupation_apply_same, removeOccupation_apply_same]; omega
  · rw [createOccupation_apply_ne hj, removeOccupation_apply_ne hj]

theorem removeOccupation_createOccupation (i : Mode) (n : Occupation Mode) :
    removeOccupation i (createOccupation i n) = n := by
  ext j
  rcases eq_or_ne j i with rfl | hj
  · rw [removeOccupation_apply_same, createOccupation_apply_same]; omega
  · rw [removeOccupation_apply_ne hj, createOccupation_apply_ne hj]

/-- Adding one particle in a fixed mode is injective on occupation configurations. -/
theorem createOccupation_injective (i : Mode) :
    Function.Injective (createOccupation i : Occupation Mode → Occupation Mode) := by
  intro m n h
  have h' := congrArg (removeOccupation i) h
  simpa only [removeOccupation_createOccupation] using h'

theorem particleNumber_removeOccupation_of_pos {i : Mode} {n : Occupation Mode} (h : n i ≠ 0) :
    particleNumber (removeOccupation i n) + 1 = particleNumber n := by
  conv_rhs => rw [← createOccupation_removeOccupation_of_pos h]
  rw [particleNumber_createOccupation]

/-- Creating particles in two modes commutes. -/
theorem createOccupation_comm (i j : Mode) (n : Occupation Mode) :
    createOccupation i (createOccupation j n) = createOccupation j (createOccupation i n) := by
  simp only [createOccupation]
  exact add_right_comm n (singleOccupation j) (singleOccupation i)

/-- Removing particles in distinct modes commutes. -/
theorem removeOccupation_comm {i j : Mode} (h : i ≠ j) (n : Occupation Mode) :
    removeOccupation i (removeOccupation j n) = removeOccupation j (removeOccupation i n) := by
  ext k
  rcases eq_or_ne k i with rfl | hki
  · rw [removeOccupation_apply_same, removeOccupation_apply_ne h,
      removeOccupation_apply_ne h, removeOccupation_apply_same]
  · rcases eq_or_ne k j with rfl | hkj
    · rw [removeOccupation_apply_ne (Ne.symm h), removeOccupation_apply_same,
        removeOccupation_apply_same, removeOccupation_apply_ne (Ne.symm h)]
    · rw [removeOccupation_apply_ne hki, removeOccupation_apply_ne hkj,
        removeOccupation_apply_ne hkj, removeOccupation_apply_ne hki]

/-- Creation and removal in distinct modes commute. -/
theorem removeOccupation_createOccupation_of_ne {i j : Mode} (h : i ≠ j) (n : Occupation Mode) :
    removeOccupation i (createOccupation j n) = createOccupation j (removeOccupation i n) := by
  ext k
  rcases eq_or_ne k i with rfl | hki
  · rw [removeOccupation_apply_same, createOccupation_apply_ne h,
      createOccupation_apply_ne h, removeOccupation_apply_same]
  · rcases eq_or_ne k j with rfl | hkj
    · rw [removeOccupation_apply_ne (Ne.symm h), createOccupation_apply_same,
        createOccupation_apply_same, removeOccupation_apply_ne (Ne.symm h)]
    · rw [removeOccupation_apply_ne hki, createOccupation_apply_ne hkj,
        createOccupation_apply_ne hkj, removeOccupation_apply_ne hki]

end Bosonic

end SecondQuantization
