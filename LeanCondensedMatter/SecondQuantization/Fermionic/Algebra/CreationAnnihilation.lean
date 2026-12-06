import LeanCondensedMatter.SecondQuantization.Fermionic.Algebra.Occupation
import LeanCondensedMatter.Math.LinearAlgebra.Finsupp.SupportShift
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Finsupp.LSum

set_option linter.style.header false

/-!
# Fermionic creation and annihilation operators

The creation and annihilation operators `create i`, `annihilate i : OccupationFock Mode →ₗ[ℂ]
OccupationFock Mode` are defined on basis states and extended linearly.

Unlike the bosonic case, these carry a **sign factor** (the Jordan–Wigner-style string): acting
with `create i`/`annihilate i` on the occupation state `n` picks up a factor `(-1)^k`, where `k`
is the number of *occupied* modes ordered strictly before `i`. This requires fixing a
`[LinearOrder Mode]` on the mode set so "before" is meaningful.

This file proves the basis-level action, including vacuum behavior, particle-number changes, and
Pauli exclusion, and the integer particle-number and parity shifts. The canonical anticommutation relations are proved separately in
`CanonicalAnticommutationRelations.lean`.
-/

namespace SecondQuantization
namespace Fermionic

variable {Mode : Type*} [LinearOrder Mode]

/-- **The fermionic exchange sign** for acting at mode `i` on occupation state `n`: `(-1)^k`
where `k` is the number of modes in `n` ordered strictly before `i`. Used identically for both
`create i` and `annihilate i` (the sign is a property of *where* `i` sits relative to `n`, not of
which operation is being performed). -/
def fermionSign (i : Mode) (n : Occupation Mode) : ℤ :=
  (-1) ^ (n.filter (· < i)).card

@[simp]
theorem fermionSign_vacuum (i : Mode) :
    fermionSign i (vacuum : Occupation Mode) = 1 := by
  simp [fermionSign, vacuum]

/-- Inserting an unoccupied mode before `i` flips the fermionic sign at `i`. -/
theorem fermionSign_insertOccupation_of_lt {i k : Mode} {n : Occupation Mode}
    (hk : k ∉ n) (h : k < i) :
    fermionSign i (insertOccupation k n) = -fermionSign i n := by
  have hfilter : (insertOccupation k n).filter (· < i) = insert k (n.filter (· < i)) := by
    rw [insertOccupation, Finset.filter_insert, ite_eq_left h]
  have hknotmem : k ∉ n.filter (· < i) := fun hmem => hk (Finset.mem_of_mem_filter k hmem)
  rw [fermionSign, fermionSign, hfilter, Finset.card_insert_of_notMem hknotmem, pow_succ']
  ring

/-- Inserting a mode not before `i` leaves the fermionic sign at `i` unchanged. -/
theorem fermionSign_insertOccupation_of_not_lt {i k : Mode} {n : Occupation Mode}
    (h : ¬k < i) :
    fermionSign i (insertOccupation k n) = fermionSign i n := by
  have hfilter : (insertOccupation k n).filter (· < i) = n.filter (· < i) := by
    rw [insertOccupation, Finset.filter_insert, ite_eq_right h]
  rw [fermionSign, fermionSign, hfilter]

/-- Removing an occupied mode before `i` flips the fermionic sign at `i`. -/
theorem fermionSign_removeOccupation_of_lt {i k : Mode} {n : Occupation Mode}
    (hk : k ∈ n) (h : k < i) :
    fermionSign i (removeOccupation k n) = -fermionSign i n := by
  have hfilter : (removeOccupation k n).filter (· < i) = (n.filter (· < i)).erase k := by
    rw [removeOccupation, Finset.filter_erase]
  have hkmem : k ∈ n.filter (· < i) := Finset.mem_filter.2 ⟨hk, h⟩
  have hcard : ((n.filter (· < i)).erase k).card + 1 = (n.filter (· < i)).card :=
    Finset.card_erase_add_one hkmem
  rw [fermionSign, fermionSign, hfilter, ← hcard, pow_succ]
  ring

/-- Removing a mode not before `i` leaves the fermionic sign at `i` unchanged. -/
theorem fermionSign_removeOccupation_of_not_lt {i k : Mode} {n : Occupation Mode}
    (h : ¬k < i) :
    fermionSign i (removeOccupation k n) = fermionSign i n := by
  have hfilter : (removeOccupation k n).filter (· < i) = n.filter (· < i) := by
    rw [removeOccupation, Finset.filter_erase, Finset.erase_eq_of_notMem]
    exact fun hmem => h (Finset.mem_filter.1 hmem).2
  rw [fermionSign, fermionSign, hfilter]

/-- Toggling mode `k` flips the fermionic sign at `i` exactly when `k` lies before `i`. -/
theorem fermionSign_toggleOccupation (i k : Mode) (n : Occupation Mode) :
    fermionSign i (toggleOccupation k n) =
      if k < i then -fermionSign i n else fermionSign i n := by
  by_cases hk : k ∈ n
  · rw [toggleOccupation_of_mem hk]
    by_cases hki : k < i
    · rw [ite_eq_left hki, fermionSign_removeOccupation_of_lt hk hki]
    · rw [ite_eq_right hki, fermionSign_removeOccupation_of_not_lt hki]
  · rw [toggleOccupation_of_not_mem hk]
    by_cases hki : k < i
    · rw [ite_eq_left hki, fermionSign_insertOccupation_of_lt hk hki]
    · rw [ite_eq_right hki, fermionSign_insertOccupation_of_not_lt hki]

theorem fermionSign_sq (i : Mode) (n : Occupation Mode) :
    fermionSign i n * fermionSign i n = 1 := by
  rw [fermionSign, ← pow_add, ← two_mul, pow_mul]
  norm_num

@[simp]
theorem fermionSign_sq_complex (i : Mode) (n : Occupation Mode) :
    (fermionSign i n : ℂ) * (fermionSign i n : ℂ) = 1 := by
  rw [← Int.cast_mul, fermionSign_sq, Int.cast_one]

/-- **Creation, on a basis state.** `0` if `i` is already occupied (Pauli exclusion); otherwise
the signed basis state with `i` newly occupied. -/
noncomputable def createBasis (i : Mode) (n : Occupation Mode) : OccupationFock Mode :=
  if i ∈ n then 0 else (fermionSign i n : ℂ) • basisState (insertOccupation i n)

/-- **Annihilation, on a basis state.** `0` if `i` is unoccupied; otherwise the signed basis
state with `i` newly vacated. -/
noncomputable def annihilateBasis (i : Mode) (n : Occupation Mode) :
    OccupationFock Mode :=
  if i ∈ n then (fermionSign i n : ℂ) • basisState (removeOccupation i n) else 0

/-- **The creation operator** at mode `i`, extended linearly from `createBasis`. -/
noncomputable def create (i : Mode) : OccupationFock Mode →ₗ[ℂ] OccupationFock Mode :=
  Finsupp.lift (OccupationFock Mode) ℂ (Occupation Mode) (createBasis i)

/-- **The annihilation operator** at mode `i`, extended linearly from `annihilateBasis`. -/
noncomputable def annihilate (i : Mode) : OccupationFock Mode →ₗ[ℂ] OccupationFock Mode :=
  Finsupp.lift (OccupationFock Mode) ℂ (Occupation Mode) (annihilateBasis i)

theorem create_basisState (i : Mode) (n : Occupation Mode) :
    create i (basisState n) = createBasis i n := by
  change Finsupp.lift _ ℂ _ (createBasis i) (Finsupp.single n 1) = createBasis i n
  simp [Finsupp.lift_apply, Finsupp.sum_single_index]

theorem annihilate_basisState (i : Mode) (n : Occupation Mode) :
    annihilate i (basisState n) = annihilateBasis i n := by
  change Finsupp.lift _ ℂ _ (annihilateBasis i) (Finsupp.single n 1) = annihilateBasis i n
  simp [Finsupp.lift_apply, Finsupp.sum_single_index]

/-- **Pauli exclusion.** Creating a particle in an already-occupied mode annihilates the state. -/
@[simp]
theorem create_basisState_of_mem {i : Mode} {n : Occupation Mode} (h : i ∈ n) :
    create i (basisState n) = 0 := by
  rw [create_basisState, createBasis, ite_eq_left h]

/-- **Creation raises the occupation.** Creating a particle in an unoccupied mode `i` produces
(up to the sign `fermionSign i n`) the basis state of `n` with `i` newly occupied — one more
particle than `n` (`particleNumber_insertOccupation_of_not_mem`). -/
theorem create_basisState_of_not_mem {i : Mode} {n : Occupation Mode} (h : i ∉ n) :
    create i (basisState n) = (fermionSign i n : ℂ) • basisState (insertOccupation i n) := by
  rw [create_basisState, createBasis, ite_eq_right h]

/-- **The empty mode cannot be annihilated.** -/
@[simp]
theorem annihilate_basisState_of_not_mem {i : Mode} {n : Occupation Mode} (h : i ∉ n) :
    annihilate i (basisState n) = 0 := by
  rw [annihilate_basisState, annihilateBasis, ite_eq_right h]

/-- **Annihilation lowers the occupation.** Annihilating a particle in an occupied mode `i`
produces (up to the sign `fermionSign i n`) the basis state of `n` with `i` newly vacated — one
fewer particle than `n` (`particleNumber_removeOccupation_of_mem`). -/
theorem annihilate_basisState_of_mem {i : Mode} {n : Occupation Mode} (h : i ∈ n) :
    annihilate i (basisState n) = (fermionSign i n : ℂ) • basisState (removeOccupation i n) := by
  rw [annihilate_basisState, annihilateBasis, ite_eq_left h]

/-- Uniform basis-state action of fermionic creation, with Pauli exclusion absorbed into the
scalar coefficient. -/
theorem create_basisState_eq (i : Mode) (n : Occupation Mode) :
    create i (basisState n) =
      (if i ∈ n then 0 else (fermionSign i n : ℂ)) • basisState (insertOccupation i n) := by
  by_cases h : i ∈ n
  · rw [create_basisState_of_mem h, ite_eq_left h, zero_smul]
  · rw [create_basisState_of_not_mem h, ite_eq_right h]

/-- Uniform basis-state action of fermionic annihilation, with the empty-mode case absorbed into
the scalar coefficient. -/
theorem annihilate_basisState_eq (i : Mode) (n : Occupation Mode) :
    annihilate i (basisState n) =
      (if i ∈ n then (fermionSign i n : ℂ) else 0) • basisState (removeOccupation i n) := by
  by_cases h : i ∈ n
  · rw [annihilate_basisState_of_mem h, ite_eq_left h]
  · rw [annihilate_basisState_of_not_mem h, ite_eq_right h, zero_smul]

/-- Matrix coefficients of fermionic creation are supported on the inserted occupation state. -/
theorem matrixCoeff_create (i : Mode) (m n : Occupation Mode) :
    Common.matrixCoeff (create i) m n =
      if m = insertOccupation i n then
        (if i ∈ n then 0 else (fermionSign i n : ℂ))
      else 0 := by
  classical
  by_cases h : m = insertOccupation i n <;>
    simpa [h] using
      (Common.matrixCoeff_eq_ite_of_basisState_smul (m := m) (create_basisState_eq i n))

/-- Matrix coefficients of fermionic annihilation are supported on the removed occupation state. -/
theorem matrixCoeff_annihilate (i : Mode) (m n : Occupation Mode) :
    Common.matrixCoeff (annihilate i) m n =
      if m = removeOccupation i n then
        (if i ∈ n then (fermionSign i n : ℂ) else 0)
      else 0 := by
  classical
  by_cases h : m = removeOccupation i n <;>
    simpa [h] using
      (Common.matrixCoeff_eq_ite_of_basisState_smul (m := m) (annihilate_basisState_eq i n))

/-- **The vacuum cannot be annihilated at any mode.** -/
@[simp]
theorem annihilate_fockVacuum (i : Mode) :
    annihilate i (fockVacuum : OccupationFock Mode) = 0 :=
  annihilate_basisState_of_not_mem (Finset.notMem_empty i)

/-- **Creating a particle in the vacuum** produces the single-particle basis state at mode `i`,
with sign `1` (no modes precede an empty occupation). -/
@[simp]
theorem create_fockVacuum (i : Mode) :
    create i (fockVacuum : OccupationFock Mode) =
      basisState ({i} : Occupation Mode) := by
  have hnotmem : i ∉ (vacuum : Occupation Mode) := Finset.notMem_empty i
  rw [fockVacuum, create_basisState_of_not_mem hnotmem, fermionSign_vacuum, Int.cast_one,
    one_smul, insertOccupation, vacuum]
  congr 1

/-- Creation and annihilation have conjugate-transpose occupation coefficients, for arbitrary modes. -/
theorem star_matrixCoeff_create_eq_matrixCoeff_annihilate
    (i : Mode) (m n : Occupation Mode) :
    star (Common.matrixCoeff (create i) n m) =
      Common.matrixCoeff (annihilate i) m n := by
  rw [matrixCoeff_create, matrixCoeff_annihilate]
  by_cases hm : i ∈ m
  · by_cases hn : i ∈ n
    · have hne : m ≠ removeOccupation i n := by
        intro h
        have hnot : i ∉ removeOccupation i n := by
          simp [removeOccupation]
        rw [← h] at hnot
        exact hnot hm
      simp [hm, hne]
    · simp [hm, hn]
  · by_cases hn : i ∈ n
    · by_cases hnm : n = insertOccupation i m
      · subst n
        have hremove : removeOccupation i (insertOccupation i m) = m := by
          simp [removeOccupation, insertOccupation, hm]
        have hi : i ∈ insertOccupation i m := by
          simp [insertOccupation]
        rw [ite_eq_left rfl, ite_eq_right hm, hremove, ite_eq_left rfl,
          ite_eq_left hi, fermionSign_insertOccupation_of_not_lt (lt_irrefl i)]
        simp
      · have hremove : m ≠ removeOccupation i n := by
          intro hmr
          apply hnm
          rw [hmr, insertOccupation, removeOccupation, Finset.insert_erase hn]
        simp [hnm, hremove]
    · have hne : n ≠ insertOccupation i m := by
        intro h
        have hi : i ∈ insertOccupation i m := Finset.mem_insert_self i m
        rw [← h] at hi
        exact hn hi
      simp [hn, hne]

/-! ## Particle-number charge and fermion parity -/

/-- **`annihilate i` carries particle-number charge `-1`**: it only ever connects a basis state
`m` to a basis state `n` with one fewer particle, `particleNumber m = particleNumber
n - 1`. -/
theorem carriesParticleNumberCharge_annihilate (i : Mode) :
    Finsupp.CarriesShift
      (fun n : Occupation Mode => (particleNumber n : ℤ)) (annihilate i) (-1) := by
  refine Finsupp.CarriesShift.of_single_smul
    (target := removeOccupation i)
    (coeff := fun n : Occupation Mode =>
      if i ∈ n then (fermionSign i n : ℂ) else 0)
    (annihilate_basisState_eq i) ?_
  intro n hn
  by_cases hi : i ∈ n
  · have hcard := particleNumber_removeOccupation_of_mem hi
    change (particleNumber (removeOccupation i n) : ℤ) =
      (particleNumber n : ℤ) + (-1)
    omega
  · simp [hi] at hn

/-- **`create i` carries particle-number charge `+1`**: it only ever connects a basis state `m` to
a basis state `n` with one more particle, `particleNumber m = particleNumber n +
1`. -/
theorem carriesParticleNumberCharge_create (i : Mode) :
    Finsupp.CarriesShift
      (fun n : Occupation Mode => (particleNumber n : ℤ)) (create i) 1 := by
  refine Finsupp.CarriesShift.of_single_smul
    (target := insertOccupation i)
    (coeff := fun n : Occupation Mode =>
      if i ∈ n then 0 else (fermionSign i n : ℂ))
    (create_basisState_eq i) ?_
  intro n hn
  by_cases hi : i ∈ n
  · simp [hi] at hn
  · have hcard := particleNumber_insertOccupation_of_not_mem hi
    change (particleNumber (insertOccupation i n) : ℤ) =
      (particleNumber n : ℤ) + 1
    omega

/-- A sum of one creation and one annihilation operator has fermion parity one,
although its two summands carry opposite integer particle-number shifts. -/
theorem carriesFermionParity_create_add_annihilate (i : Mode) :
    Finsupp.CarriesShift
      (fun n : Occupation Mode => ((particleNumber n : ℤ) : ZMod 2))
      (create i + annihilate i) 1 := by
  have hcreate : Finsupp.CarriesShift
      (fun n : Occupation Mode => ((particleNumber n : ℤ) : ZMod 2))
      (create i) 1 := by
    simpa [Function.comp_def] using
      (carriesParticleNumberCharge_create i).map (Int.castAddHom (ZMod 2))
  have hannihilate : Finsupp.CarriesShift
      (fun n : Occupation Mode => ((particleNumber n : ℤ) : ZMod 2))
      (annihilate i) 1 := by
    have hneg : ((-1 : ℤ) : ZMod 2) = 1 := by decide
    simpa [Function.comp_def, hneg] using
      (carriesParticleNumberCharge_annihilate i).map (Int.castAddHom (ZMod 2))
  exact hcreate.add hannihilate

end Fermionic
end SecondQuantization
