import LeanCondensedMatter.Math.Combinatorics.FiniteIndex.Block
import Mathlib.Logic.Equiv.Sum

set_option linter.style.header false

/-!
# Canonical order of external and quartic legs

The fixed leg coordinates do not require pairings, vertex labels, or a graph.
External legs come first, followed by each interaction vertex's four legs.
-/

namespace SecondQuantization.Common

open Combinatorics

variable {E N : ℕ}

/-- Flatten external and quartic interaction legs into the ordered finite type used by `Pairing`.

External insertions come first in their `Fin (2 * E)` order. Interaction legs follow, ordered by
increasing ambient interaction vertex and then by local leg index `0, 1, 2, 3`. -/
noncomputable def externalInsertionLegEquiv (E : ℕ) (S : Finset (Fin N)) :
    Fin (2 * (2 * S.card + E)) ≃ Fin (2 * E) ⊕ (↥S × Fin 4) :=
  (finCongr (by omega)).trans <|
    finSumFinEquiv.symm.trans <|
      Equiv.sumCongr (Equiv.refl (Fin (2 * E))) (FiniteIndex.evenBlockFinsetEquiv 2 S)

/-- At full support, use the actual indices of the time sequence; the
universal-subtype witness belongs only at the boundary with a diagram. -/
noncomputable def externalInsertionFullSlotLegEquiv (E n : ℕ) :
    Fin (2 * (2 * (Finset.univ : Finset (Fin n)).card + E)) ≃ Fin (2 * E) ⊕ (Fin n × Fin 4) :=
  (externalInsertionLegEquiv E (Finset.univ : Finset (Fin n))).trans
    (Equiv.sumCongr (Equiv.refl _)
      ((Equiv.subtypeUnivEquiv (fun v : Fin n => Finset.mem_univ v)).prodCongr (Equiv.refl _)))

/-- The flattened leg belonging to external insertion `e`. -/
noncomputable def externalInsertionExternalLeg (E : ℕ) (S : Finset (Fin N))
    (e : Fin (2 * E)) : Fin (2 * (2 * S.card + E)) :=
  (externalInsertionLegEquiv E S).symm (Sum.inl e)

/-- The flattened local leg `l` belonging to interaction vertex `v`. -/
noncomputable def externalInsertionInteractionLeg {E : ℕ} {S : Finset (Fin N)}
    (v : ↥S) (l : Fin 4) : Fin (2 * (2 * S.card + E)) :=
  (externalInsertionLegEquiv E S).symm (Sum.inr (v, l))

/-- Reason about a flattened leg by its external index or its interaction vertex
and local quartic index. Neither sector needs to be nonempty. -/
theorem externalInsertionLeg_cases {S : Finset (Fin N)}
    {motive : Fin (2 * (2 * S.card + E)) → Prop} (p : Fin (2 * (2 * S.card + E)))
    (external : ∀ e, motive (externalInsertionExternalLeg E S e))
    (interaction : ∀ (v : ↥S) (l : Fin 4), motive (externalInsertionInteractionLeg (E := E) v l)) :
    motive p := by
  obtain ⟨e | ⟨v, l⟩, rfl⟩ := (externalInsertionLegEquiv E S).symm.surjective p
  · exact external e
  · exact interaction v l

@[simp]
theorem externalInsertionExternalLeg_val (E : ℕ) (S : Finset (Fin N))
    (e : Fin (2 * E)) :
    (externalInsertionExternalLeg E S e).val = e.val := by
  simp [externalInsertionExternalLeg, externalInsertionLegEquiv]

@[simp]
theorem externalInsertionInteractionLeg_val {E : ℕ} {S : Finset (Fin N)}
    (v : ↥S) (l : Fin 4) :
    (externalInsertionInteractionLeg (E := E) v l).val =
      2 * E + l.val + 4 * ((S.orderIsoOfFin rfl).symm v).val := by
  simp [externalInsertionInteractionLeg, externalInsertionLegEquiv,
    FiniteIndex.evenBlockFinsetEquiv, FiniteIndex.evenBlockEquiv, FiniteIndex.blockEquiv,
    finProdFinEquiv]
  omega

/-- Every external leg precedes every interaction leg in the canonical order. -/
theorem externalInsertionExternalLeg_lt_interactionLeg {S : Finset (Fin N)}
    (e : Fin (2 * E)) (v : ↥S) (l : Fin 4) :
    externalInsertionExternalLeg E S e < externalInsertionInteractionLeg (E := E) v l := by
  simp only [Fin.lt_def, externalInsertionExternalLeg_val, externalInsertionInteractionLeg_val]
  have h := e.isLt
  omega

/-- The fixed interaction leg order is lexicographic in vertex and local leg. -/
theorem externalInsertionInteractionLeg_lt_iff {S : Finset (Fin N)}
    (v w : ↥S) (l k : Fin 4) :
    externalInsertionInteractionLeg (E := E) v l <
      externalInsertionInteractionLeg (E := E) w k ↔
      v < w ∨ (v = w ∧ l < k) := by
  have heq : (S.orderIsoOfFin rfl).symm v = (S.orderIsoOfFin rfl).symm w ↔ v = w :=
    ⟨fun h => (S.orderIsoOfFin rfl).symm.injective h,
      fun h => congrArg (fun x => (S.orderIsoOfFin rfl).symm x) h⟩
  change (externalInsertionInteractionLeg (E := E) v l).val <
    (externalInsertionInteractionLeg (E := E) w k).val ↔ _
  simp only [externalInsertionInteractionLeg_val, Nat.add_assoc, Nat.add_lt_add_iff_left,
    FiniteIndex.local_add_block_mul_lt_iff, (S.orderIsoOfFin rfl).symm.lt_iff_lt, heq]

/-- Including interaction vertices into a larger sector preserves the order of their
flattened quartic legs, independently of the number of external insertions. -/
theorem externalInsertionInteractionLeg_lt_of_subset
    {E' : ℕ} {T S : Finset (Fin N)} (hTS : T ⊆ S)
    (v w : ↥T) (l k : Fin 4)
    (h : externalInsertionInteractionLeg (E := E) v l <
      externalInsertionInteractionLeg (E := E) w k) :
    externalInsertionInteractionLeg (E := E')
        (⟨v.1, hTS v.2⟩ : ↥S) l <
      externalInsertionInteractionLeg (E := E')
        (⟨w.1, hTS w.2⟩ : ↥S) k := by
  rw [externalInsertionInteractionLeg_lt_iff] at h ⊢
  rcases h with h | ⟨h, hlocal⟩
  · exact Or.inl h
  · subst w
    exact Or.inr ⟨rfl, hlocal⟩

/-- A flattened-leg map preserving increasing external slots and including interaction
vertices into the ambient support preserves the entire canonical leg order. -/
theorem externalInsertionLegMap_strictMono
    {E' : ℕ} {T S : Finset (Fin N)} (hTS : T ⊆ S)
    (f : Fin (2 * (2 * T.card + E)) → Fin (2 * (2 * S.card + E')))
    (g : Fin (2 * E) → Fin (2 * E')) (hg : StrictMono g)
    (hext : ∀ e, f (externalInsertionExternalLeg E T e) =
      externalInsertionExternalLeg E' S (g e))
    (hint : ∀ (v : ↥T) (l : Fin 4), f (externalInsertionInteractionLeg (E := E) v l) =
      externalInsertionInteractionLeg (E := E') (⟨v.1, hTS v.2⟩ : ↥S) l) :
    StrictMono f := by
  intro a b hab
  cases a using externalInsertionLeg_cases (S := T) (E := E) <;>
    cases b using externalInsertionLeg_cases (S := T) (E := E)
  · rw [hext, hext]
    simp only [Fin.lt_def, externalInsertionExternalLeg_val] at hab ⊢
    exact hg hab
  · rw [hext, hint]
    exact externalInsertionExternalLeg_lt_interactionLeg _ _ _
  · exact (not_lt_of_ge (externalInsertionExternalLeg_lt_interactionLeg _ _ _).le hab).elim
  · rw [hint, hint]
    exact externalInsertionInteractionLeg_lt_of_subset hTS _ _ _ _ hab

end SecondQuantization.Common
