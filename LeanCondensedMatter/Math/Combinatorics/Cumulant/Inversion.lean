import LeanCondensedMatter.Math.Combinatorics.Cumulant.WeightedInversion
import LeanCondensedMatter.Math.Combinatorics.SetPartition.Mobius

set_option linter.style.header false

/-!
# Moment–cumulant inversion on the partition lattice

The finite-set moment transform is defined over commutative semirings in
`Combinatorics/Cumulant/Moment.lean`. This module adds the Möbius-inverse cumulant transform and the
pointwise inversion theorems, which require a commutative ring. Their low-level pointwise inversion
requires a nonempty finite set. The empty moment is one, while the empty cumulant is zero,
as in the partition-weighted inverse and the formal-log convention. The bundled equivalence
in `Combinatorics/Cumulant/Normalized.lean` enforces these distinct boundary values.
-/

open IncidenceAlgebra

variable {α R : Type*} [DecidableEq α] [CommRing R]

namespace Finpartition

/-- Cumulant transform obtained by Möbius inversion on nonempty partition supports,
with zero empty-set value (the constant coefficient of a normalized formal logarithm). -/
noncomputable def cumulantFromMoment (m : Finset α → R) (S : Finset α) : R :=
  if S = ∅ then 0 else ∑ π : Finpartition S, mu R π ⊤ * partitionProduct m π

/-- The empty cumulant vanishes independently of the input moment function. -/
@[simp]
theorem cumulantFromMoment_empty (m : Finset α → R) :
    cumulantFromMoment m ∅ = 0 := by
  simp [cumulantFromMoment]

/-- Pointwise Möbius inversion, away from the empty finite set. -/
theorem cumulantFromMoment_momentFromCumulant (κ : Finset α → R)
    {S : Finset α} (hS : S ≠ ⊥) :
    cumulantFromMoment (momentFromCumulant κ) S = κ S := by
  classical
  have hIic : Finset.Iic (⊤ : Finpartition S) = Finset.univ := by
    ext π
    simp
  have hmain := moebius_inversion_bot (α := Finpartition S)
    (fun π => partitionProduct κ π) (fun σ => ∑ π ∈ Finset.Iic σ, partitionProduct κ π)
    (fun _ => rfl) (⊤ : Finpartition S)
  rw [hIic] at hmain
  rw [partitionProduct_top hS κ] at hmain
  rw [hmain, cumulantFromMoment, ite_eq_right (show S ≠ ∅ from hS)]
  exact Finset.sum_congr rfl fun π _ => by rw [sum_Iic_partitionProduct_eq κ π]

/-- Möbius-weighted refinement sums factor into blockwise cumulants. -/
theorem sum_Iic_mu_partitionProduct_eq (m : Finset α → R)
    {S : Finset α} (π : Finpartition S) :
    (∑ ρ ∈ Finset.Iic π, mu R ρ π * partitionProduct m ρ) =
      partitionProduct (cumulantFromMoment m) π := by
  classical
  calc
    _ = ∏ B : π.parts, ∑ q : Finpartition (B : Finset α),
        mu R q ⊤ * partitionProduct m q := by
      apply sum_Iic_eq_prod_sum_of_bind π (fun ρ => mu R ρ π * partitionProduct m ρ)
        (fun _ q => mu R q ⊤ * partitionProduct m q)
      intro Q
      rw [partitionProduct_bind m π (fun B hB => Q ⟨B, hB⟩), ← Finset.univ_eq_attach,
        mu_eq_prod_restrict (R := R) (bind_le π (fun B hB => Q ⟨B, hB⟩)),
        ← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun B _ => by
        rw [restrict_bind_eq π (fun B hB => Q ⟨B, hB⟩) B.2]
    _ = ∏ B : π.parts, cumulantFromMoment m (B : Finset α) := by
      apply Finset.prod_congr rfl
      intro B _
      rw [cumulantFromMoment, ite_eq_right (show (B : Finset α) ≠ ∅ from π.ne_bot B.2)]
    _ = _ := Finset.prod_coe_sort π.parts (cumulantFromMoment m)

/-- Reverse pointwise inversion, by triangular uniqueness of the unit-top Möbius-weighted
transform. The empty-set value of the input moment is immaterial. -/
theorem momentFromCumulant_cumulantFromMoment (m : Finset α → R)
    {S : Finset α} (hS : S ≠ ⊥) :
    momentFromCumulant (cumulantFromMoment m) S = m S := by
  refine eq_on_nonempty_of_weightedMomentFromCumulant_eq
    (fun _ π => mu R π ⊤) (fun _ => by rw [mu_self])
    (momentFromCumulant (cumulantFromMoment m)) m ?_ S hS
  intro T hT
  simpa only [cumulantFromMoment, ite_eq_right (show T ≠ ∅ from hT),
    weightedMomentFromCumulant] using
    (cumulantFromMoment_momentFromCumulant (cumulantFromMoment m) hT)

/-- The ordinary Möbius formula is the unit-weight specialization of the recursive inverse,
including its zero value on empty support. -/
theorem weightedCumulantFromMoment_one (m : Finset α → R) :
    weightedCumulantFromMoment (fun _ _ => 1) m = cumulantFromMoment m := by
  apply weightedCumulantFromMoment_eq_of_moment_eq (fun _ _ => 1) m
    (cumulantFromMoment m) (fun _ => rfl) (cumulantFromMoment_empty m)
  intro S hS
  rw [weightedMomentFromCumulant_one, momentFromCumulant_cumulantFromMoment m hS]

end Finpartition
