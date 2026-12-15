module

public import Mathlib.Algebra.BigOperators.ModEq

-- Used only to rewrite casts of finite sums in proofs; not part of this module's public API.
import Mathlib.Algebra.BigOperators.Ring.Finset

public section

set_option linter.style.header false

/-!
# Finite sum congruences

Exact diagonal decomposition and modular congruence lemmas for sums indexed by finite sets. These statements depend only on finite
sets, functions, and (where needed) an order that selects one representative from each unordered
pair; they do not depend on perfect pairings.
-/

namespace Combinatorics

/-- Two off-diagonal sums are congruent modulo `n` when each unordered pair has the same
combined contribution modulo `n`. -/
theorem finset_sum_offDiag_modEq_of_pair_add_modEq {α : Type*}
    (n : ℕ) (s : Finset α) (f g : α → α → ℕ)
    (hpair : ∀ a ∈ s, ∀ b ∈ s, a ≠ b →
      Nat.ModEq n (f a b + f b a) (g a b + g b a)) :
    Nat.ModEq n
      (∑ p ∈ s.offDiag, f p.1 p.2)
      (∑ p ∈ s.offDiag, g p.1 p.2) := by
  rw [← ZMod.natCast_eq_natCast_iff, Nat.cast_sum, Nat.cast_sum, ← sub_eq_zero,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_involution (fun p _ => p.swap) ?_ ?_ ?_ (fun _ _ => rfl)
  · rintro ⟨a, b⟩ hp
    obtain ⟨ha, hb, hne⟩ := Finset.mem_offDiag.mp hp
    rw [sub_add_sub_comm, sub_eq_zero, ← Nat.cast_add, ← Nat.cast_add,
      ZMod.natCast_eq_natCast_iff]
    exact hpair a ha b hb hne
  · exact fun _ hp _ h => (Finset.mem_offDiag.mp hp).2.2 (congrArg Prod.snd h)
  · intro p hp
    obtain ⟨ha, hb, hne⟩ := Finset.mem_offDiag.mp hp
    exact Finset.mem_offDiag.mpr ⟨hb, ha, hne.symm⟩

/-- An injective order selects one representative from each unordered off-diagonal pair.
Only the selected orientation must match the combined contribution modulo `n`; the
value of `g` in the reverse orientation is unrestricted. -/
theorem finset_sum_offDiag_modEq_of_pair_add_modEq_of_order {α β : Type*}
    [LinearOrder β] (n : ℕ) (s : Finset α) (order : α → β) (horder : Set.InjOn order s)
    (f g : α → α → ℕ)
    (hpair : ∀ a ∈ s, ∀ b ∈ s, order a < order b →
      Nat.ModEq n (f a b + f b a) (g a b)) :
    Nat.ModEq n
      (∑ p ∈ s.offDiag, f p.1 p.2)
      (∑ p ∈ s.offDiag, if order p.1 < order p.2 then g p.1 p.2 else 0) := by
  apply finset_sum_offDiag_modEq_of_pair_add_modEq n s f
    (fun a b => if order a < order b then g a b else 0)
  intro a ha b hb hab
  have hne : order a ≠ order b := fun h => hab (horder ha hb h)
  rcases lt_or_gt_of_ne hne with h | h
  · simpa [h, asymm h] using hpair a ha b hb h
  · simpa [h, asymm h, add_comm] using hpair b hb a ha h

/-- A finite double sum splits exactly into its diagonal and ordered off-diagonal contributions. -/
theorem finset_sum_sum_eq_sum_diag_add_sum_offDiag {α M : Type*} [AddCommMonoid M]
    (s : Finset α) (f : α → α → M) :
    (∑ a ∈ s, ∑ b ∈ s, f a b) =
      (∑ a ∈ s, f a a) + ∑ p ∈ s.offDiag, f p.1 p.2 := by
  classical
  rw [← Finset.sum_product' s s f, ← Finset.diag_union_offDiag,
    Finset.sum_union (Finset.disjoint_diag_offDiag _), Finset.sum_diag]

end Combinatorics
