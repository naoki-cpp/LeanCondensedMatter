import LeanCondensedMatter.SecondQuantization.Bosonic.Algebra.CreationAnnihilation
import LeanCondensedMatter.Math.LinearAlgebra.Finsupp.SupportShift

set_option linter.style.header false

/-!
# Bosonic creation/annihilation operators carry particle-number charge `±1`

Creation raises the homogeneous degree by one. Annihilation lowers it by one
only on nonzero output; the vacuum is killed (Robinson, arXiv:1204.0712,
pp. 2–3). Here the degree is the total particle number, not a mode occupation.
-/

namespace SecondQuantization
namespace Bosonic

variable {Mode : Type*}

/-- **`annihilate i` carries particle-number charge `-1`**: it only ever connects a basis state
`m` to a basis state `n` with one fewer particle. -/
theorem carriesParticleNumberCharge_annihilate (i : Mode) :
    Finsupp.CarriesShift
      (fun n : Occupation Mode => (particleNumber n : ℤ)) (annihilate i) (-1) := by
  refine Finsupp.CarriesShift.of_single_smul (annihilate_basisState_eq i) ?_
  intro n hn
  have hi : n i ≠ 0 := fun h => hn (by simp [h])
  rw [← sub_eq_add_neg, eq_sub_iff_add_eq]
  exact_mod_cast particleNumber_removeOccupation_of_pos hi

/-- **`create i` carries particle-number charge `+1`**: it only ever connects a basis state `m` to
a basis state `n` with one more particle. -/
theorem carriesParticleNumberCharge_create (i : Mode) :
    Finsupp.CarriesShift
      (fun n : Occupation Mode => (particleNumber n : ℤ)) (create i) 1 := by
  refine Finsupp.CarriesShift.of_single_smul (create_basisState_eq i) ?_
  intro n _
  simp only [particleNumber_createOccupation, Nat.cast_add, Nat.cast_one]

end Bosonic
end SecondQuantization
