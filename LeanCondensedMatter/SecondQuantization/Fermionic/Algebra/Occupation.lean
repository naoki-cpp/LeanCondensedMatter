import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Finset.SymmDiff
import LeanCondensedMatter.SecondQuantization.Common.Algebra.OccupationBasis
import LeanCondensedMatter.SecondQuantization.Common.Algebra.AlgebraicFock

set_option linter.style.header false

/-!
# Fermionic occupation-number states and algebraic Fock representation

Pauli exclusion means a fermionic occupation-number state is fully determined by *which* modes are
occupied — no mode can hold more than one particle — so `Occupation Mode := Finset Mode` (the set
of occupied modes), unlike the bosonic case's `Mode →₀ ℕ` in `Bosonic/Algebra/Occupation.lean`.

This file owns the algebraic occupation Fock representation and the occupation-number bookkeeping: the concrete vacuum and inserting,
removing, or toggling a mode in the occupied set. The statistics-independent total particle-number
grade is owned by `Common.OccupationBasis`; this module supplies the fermionic instance and its
`Finset.card` specialization. Creation and annihilation operators are defined separately in
`CreationAnnihilation.lean`, and their canonical anticommutation relations are proved in
`CanonicalAnticommutationRelations.lean`.
-/

namespace SecondQuantization
namespace Fermionic

open scoped symmDiff

variable {Mode : Type*}

/-- **Fermionic occupation-number state.** The set of occupied modes; Pauli exclusion means each
mode is either occupied (present) or empty (absent), with no multiplicity. -/
abbrev Occupation (Mode : Type*) := Finset Mode

/-- **The vacuum occupation configuration**: no mode occupied. -/
def vacuum : Occupation Mode := ∅

/-- **The fermionic occupation-basis instance**: `Occupation Mode` reads off each mode's
occupation number as `1`/`0` (occupied/empty), while the concrete configuration remains a
`Finset Mode`. The instance is noncomputable only to avoid imposing decidable equality on users
of the shared occupation-basis interface. -/
noncomputable instance occupationBasis : Common.OccupationBasis Mode (Occupation Mode) := by
  classical
  refine
    { vacuum := vacuum
      occupation := fun n i => if i ∈ n then 1 else 0
      occupation_vacuum := ?_
      support := fun n => n
      mem_support_iff := ?_
      ext := ?_ }
  · intro i
    simp [vacuum]
  · intro n i
    change i ∈ n ↔ (if i ∈ n then 1 else 0) ≠ 0
    by_cases hi : i ∈ n <;> simp [hi]
  · intro m n h
    exact Finset.ext fun i => by
      have hi := h i
      by_cases hm : i ∈ m <;> by_cases hn : i ∈ n <;> simp_all

open scoped Classical in
theorem occupationBasis_occupation (n : Occupation Mode) (i : Mode) :
    Common.OccupationBasis.occupation n i = if i ∈ n then 1 else 0 := rfl

/-- Fermionic spelling of the statistics-independent particle-number grade from `Common`. -/
noncomputable abbrev particleNumber (n : Occupation Mode) : ℕ :=
  Common.particleNumber (Mode := Mode) (Config := Occupation Mode) n

theorem particleNumber_eq_card (n : Occupation Mode) :
    particleNumber n = n.card := by
  classical
  change (∑ i ∈ n, if i ∈ n then 1 else 0) = n.card
  rw [Finset.card_eq_sum_ones]
  apply Finset.sum_congr rfl
  intro i hi
  simp [hi]

/-- For finitely many fermionic modes, the sharp-`N` occupation sector is
nonempty exactly when `N` does not exceed the number of modes. -/
theorem particleNumberSector_nonempty_iff_card [Fintype Mode] (N : ℕ) :
    Nonempty (Common.ParticleNumberSector Mode (Occupation Mode) N) ↔
      N ≤ Fintype.card Mode := by
  classical
  constructor
  · rintro ⟨⟨n, hn⟩⟩
    change particleNumber n = N at hn
    rw [particleNumber_eq_card] at hn
    exact hn ▸ Finset.card_le_univ n
  · intro h
    have hu : N ≤ (Finset.univ : Finset Mode).card := by simpa using h
    obtain ⟨n, _, hn⟩ := Finset.exists_subset_card_eq hu
    exact ⟨⟨n, (particleNumber_eq_card n).trans hn⟩⟩

/-- The occupation-basis representation of algebraic fermionic Fock space: the free `ℂ`-vector
space on finite occupation subsets. This is basis-dependent representation data, distinct from the
basis-independent exterior-algebra `AlgebraicFock`. -/
abbrev OccupationFock (Mode : Type*) :=
  Common.AlgebraicFock (Occupation Mode)

/-- **The basis vector** corresponding to occupation-number state `n`. -/
noncomputable def basisState (n : Occupation Mode) : OccupationFock Mode :=
  Common.basisState n

/-- **The occupation-basis Fock vacuum vector**, the basis vector of the empty occupation state. -/
noncomputable def fockVacuum : OccupationFock Mode := basisState vacuum

variable [DecidableEq Mode]

/-- **Occupying mode `i`.** Adds `i` to the occupied set; a no-op if `i` was already occupied
(Pauli exclusion — this is the set-level bookkeeping only, without the sign factor that
accompanies the actual fermionic creation operator). -/
def insertOccupation (i : Mode) (n : Occupation Mode) : Occupation Mode :=
  insert i n

/-- **Vacating mode `i`.** Removes `i` from the occupied set; a no-op if `i` was already empty. -/
def removeOccupation (i : Mode) (n : Occupation Mode) : Occupation Mode :=
  n.erase i

/-- Toggle one fermionic mode. This is symmetric difference with the singleton
mode, so the occupation bookkeeping inherits the canonical Boolean-algebra laws for finite sets. -/
def toggleOccupation (i : Mode) (n : Occupation Mode) : Occupation Mode :=
  n ∆ {i}

@[simp]
theorem mem_toggleOccupation (i : Mode) (n : Occupation Mode) :
    i ∈ toggleOccupation i n ↔ i ∉ n := by
  simp [toggleOccupation, Finset.mem_symmDiff]

@[simp]
theorem toggleOccupation_of_mem {i : Mode} {n : Occupation Mode} (h : i ∈ n) :
    toggleOccupation i n = removeOccupation i n := by
  ext j
  by_cases hj : j = i
  · subst j
    simp [toggleOccupation, Finset.mem_symmDiff, removeOccupation, h]
  · simp [toggleOccupation, Finset.mem_symmDiff, removeOccupation, hj]

@[simp]
theorem toggleOccupation_of_not_mem {i : Mode} {n : Occupation Mode} (h : i ∉ n) :
    toggleOccupation i n = insertOccupation i n := by
  ext j
  by_cases hj : j = i
  · subst j
    simp [toggleOccupation, Finset.mem_symmDiff, insertOccupation, h]
  · simp [toggleOccupation, Finset.mem_symmDiff, insertOccupation, hj]

@[simp]
theorem toggleOccupation_involutive (i : Mode) :
    Function.Involutive (toggleOccupation i) := by
  intro n
  change (n ∆ {i}) ∆ {i} = n
  exact symmDiff_symmDiff_cancel_right ({i} : Occupation Mode) n

/-- Toggling two modes commutes. -/
theorem toggleOccupation_comm (i j : Mode) (n : Occupation Mode) :
    toggleOccupation i (toggleOccupation j n) =
      toggleOccupation j (toggleOccupation i n) := by
  simpa [toggleOccupation] using
    (symmDiff_right_comm
      (a := n) (b := ({j} : Occupation Mode)) (c := ({i} : Occupation Mode)))

/-- Toggling one mode is an equivalence of the full occupation basis. -/
def toggleOccupationEquiv (i : Mode) : Occupation Mode ≃ Occupation Mode where
  toFun := toggleOccupation i
  invFun := toggleOccupation i
  left_inv := toggleOccupation_involutive i
  right_inv := toggleOccupation_involutive i

@[simp]
theorem toggleOccupationEquiv_apply (i : Mode) (n : Occupation Mode) :
    toggleOccupationEquiv i n = toggleOccupation i n :=
  rfl

@[simp]
theorem toggleOccupationEquiv_symm (i : Mode) :
    (toggleOccupationEquiv i).symm = toggleOccupationEquiv i :=
  rfl

theorem occupationFinsupp_insert {i : Mode} {n : Occupation Mode} (h : i ∉ n) :
    Common.occupationFinsupp (insertOccupation i n) =
      Common.occupationFinsupp n + Finsupp.single i 1 := by
  ext j
  simp only [Common.occupationFinsupp_apply, occupationBasis_occupation, Finsupp.add_apply]
  by_cases hj : j = i
  · subst j
    simp [insertOccupation, h]
  · simp [insertOccupation, hj, Finsupp.single_apply, Ne.symm hj]

theorem occupationFinsupp_remove {i : Mode} {n : Occupation Mode} (h : i ∈ n) :
    Common.occupationFinsupp n =
      Common.occupationFinsupp (removeOccupation i n) + Finsupp.single i 1 := by
  have he := occupationFinsupp_insert (n := removeOccupation i n) (Finset.notMem_erase i n)
  rwa [insertOccupation, removeOccupation, Finset.insert_erase h] at he

theorem particleNumber_insertOccupation_of_not_mem {i : Mode} {n : Occupation Mode}
    (h : i ∉ n) :
    particleNumber (insertOccupation i n) = particleNumber n + 1 :=
  Common.particleNumber_add_single (occupationFinsupp_insert h)

theorem particleNumber_removeOccupation_of_mem {i : Mode} {n : Occupation Mode}
    (h : i ∈ n) :
    particleNumber (removeOccupation i n) + 1 = particleNumber n :=
  (Common.particleNumber_add_single (occupationFinsupp_remove h)).symm

end Fermionic
end SecondQuantization
