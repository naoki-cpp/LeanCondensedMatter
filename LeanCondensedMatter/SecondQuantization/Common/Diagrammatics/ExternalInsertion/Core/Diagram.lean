import LeanCondensedMatter.Math.Combinatorics.PerfectPairing.VertexGraph
import LeanCondensedMatter.Math.Combinatorics.FiniteIndex.Block
import Mathlib.Data.Finset.Sort

set_option linter.style.header false

/-!
# Diagrams with finitely many external insertions

This module owns the statistics-independent diagram syntax for an even external sector with quartic
interaction vertices.  The parameter `E` represents `2 * E` one-legged external insertions, so the
total number of legs is automatically even and the existing ordered `Pairing` API applies without
an additional parity witness.

At `E = 1`, this core has two external insertions and therefore the same external/interaction
shape as the established two-point diagram data; the two representations remain independent.
Odd external sectors are not represented by this paired-diagram type; a fermionic application that
needs them should prove the corresponding vanishing statement separately rather than weakening the
pairing invariant.
-/

namespace SecondQuantization
namespace Common

open Combinatorics

variable {ExternalLabel InternalLabel : Type*} {E N : ℕ}

/-- Vertices with `2 * E` distinguished external insertions and quartic interaction vertices. -/
abbrev ExternalInsertionVertex (E : ℕ) (S : Finset (Fin N)) : Type :=
  Fin (2 * E) ⊕ ↥S

/-- One leg for each external insertion and four legs for each quartic interaction vertex. -/
abbrev ExternalInsertionLeg (E : ℕ) (S : Finset (Fin N)) : Type :=
  Fin (2 * E) ⊕ (↥S × Fin 4)

/-- Enumerate interaction legs by increasing interaction vertex, then by local leg index. -/
private noncomputable def externalInsertionInteractionLegEquiv (S : Finset (Fin N)) :
    Fin (S.card * 4) ≃ ↥S × Fin 4 :=
  (finProdFinEquiv (m := S.card) (n := 4)).symm.trans
    ((S.orderIsoOfFin rfl).toEquiv.prodCongr (Equiv.refl (Fin 4)))

/-- Flatten external and quartic interaction legs into the ordered finite type used by `Pairing`.

External insertions come first in their `Fin (2 * E)` order. Interaction legs follow, ordered by
increasing ambient interaction vertex and then by local leg index `0, 1, 2, 3`. -/
noncomputable def externalInsertionLegEquiv (E : ℕ) (S : Finset (Fin N)) :
    Fin (2 * (2 * S.card + E)) ≃ ExternalInsertionLeg E S :=
  (finCongr (by omega)).trans <|
    finSumFinEquiv.symm.trans <|
      Equiv.sumCongr (Equiv.refl (Fin (2 * E))) (externalInsertionInteractionLegEquiv S)

/-- The flattened leg belonging to external insertion `e`. -/
noncomputable def externalInsertionExternalLeg (E : ℕ) (S : Finset (Fin N))
    (e : Fin (2 * E)) : Fin (2 * (2 * S.card + E)) :=
  (externalInsertionLegEquiv E S).symm (Sum.inl e)

/-- The flattened local leg `l` belonging to interaction vertex `v`. -/
noncomputable def externalInsertionInteractionLeg {E : ℕ} {S : Finset (Fin N)}
    (v : ↥S) (l : Fin 4) : Fin (2 * (2 * S.card + E)) :=
  (externalInsertionLegEquiv E S).symm (Sum.inr (v, l))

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
    externalInsertionInteractionLegEquiv, finProdFinEquiv]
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
  let localEquiv := externalInsertionLegEquiv E T
  intro a b hab
  obtain ⟨la, rfl⟩ := localEquiv.symm.surjective a
  obtain ⟨lb, rfl⟩ := localEquiv.symm.surjective b
  rcases la with e | ⟨v, l⟩ <;> rcases lb with e' | ⟨w, k⟩
  · change (externalInsertionExternalLeg E T e).val <
      (externalInsertionExternalLeg E T e').val at hab
    change f (externalInsertionExternalLeg E T e) <
      f (externalInsertionExternalLeg E T e')
    rw [hext, hext]
    change (externalInsertionExternalLeg E' S (g e)).val <
      (externalInsertionExternalLeg E' S (g e')).val
    have hef : e < e' := by simpa using hab
    simpa using hg hef
  · change f (externalInsertionExternalLeg E T e) <
      f (externalInsertionInteractionLeg (E := E) w k)
    rw [hext, hint]
    exact externalInsertionExternalLeg_lt_interactionLeg (g e) _ k
  · change externalInsertionInteractionLeg (E := E) v l <
      externalInsertionExternalLeg E T e' at hab
    exact (not_lt_of_ge (le_of_lt
      (externalInsertionExternalLeg_lt_interactionLeg e' v l)) hab).elim
  · change f (externalInsertionInteractionLeg (E := E) v l) <
      f (externalInsertionInteractionLeg (E := E) w k)
    rw [hint, hint]
    exact externalInsertionInteractionLeg_lt_of_subset hTS v w l k hab

/-- The vertex incident to a flattened external-insertion diagram leg. -/
noncomputable def externalInsertionVertexOfLeg {E : ℕ} {S : Finset (Fin N)}
    (leg : Fin (2 * (2 * S.card + E))) : ExternalInsertionVertex E S :=
  match externalInsertionLegEquiv E S leg with
  | Sum.inl e => Sum.inl e
  | Sum.inr p => Sum.inr p.1

@[simp]
theorem externalInsertionVertexOfLeg_externalLeg (E : ℕ) (S : Finset (Fin N))
    (e : Fin (2 * E)) :
    externalInsertionVertexOfLeg (externalInsertionExternalLeg E S e) =
      (Sum.inl e : ExternalInsertionVertex E S) := by
  simp [externalInsertionVertexOfLeg, externalInsertionExternalLeg]

@[simp]
theorem externalInsertionVertexOfLeg_interactionLeg {E : ℕ} {S : Finset (Fin N)}
    (v : ↥S) (l : Fin 4) :
    externalInsertionVertexOfLeg (externalInsertionInteractionLeg (E := E) v l) =
      (Sum.inr v : ExternalInsertionVertex E S) := by
  simp [externalInsertionVertexOfLeg, externalInsertionInteractionLeg]

/-- A diagram with `2 * E` labelled one-legged external insertions, labelled quartic interaction
vertices, and a perfect pairing of all `2 * E + 4 |S|` legs. -/
structure ExternalInsertionDiagram (ExternalLabel InternalLabel : Type*) (E N : ℕ)
    (S : Finset (Fin N)) where
  /-- Labels attached to the distinguished external insertions. -/
  externalLabel : Fin (2 * E) → ExternalLabel
  /-- Labels attached to quartic interaction vertices. -/
  vertexLabel : ↥S → InternalLabel
  /-- Perfect pairing of all external and interaction legs. -/
  pairing : Pairing (2 * S.card + E)

/-- Product of a commutative local weight over the quartic interaction vertices. External
insertions carry labels but no scalar interaction weight at this statistics-independent layer. -/
noncomputable def ExternalInsertionDiagram.vertexWeight {M : Type*} [CommMonoid M]
    {S : Finset (Fin N)}
    (d : ExternalInsertionDiagram ExternalLabel InternalLabel E N S)
    (w : InternalLabel → M) : M :=
  ∏ v : ↥S, w (d.vertexLabel v)

@[ext]
theorem ExternalInsertionDiagram.ext {S : Finset (Fin N)}
    {d₁ d₂ : ExternalInsertionDiagram ExternalLabel InternalLabel E N S}
    (he : d₁.externalLabel = d₂.externalLabel)
    (hv : d₁.vertexLabel = d₂.vertexLabel) (hp : d₁.pairing = d₂.pairing) : d₁ = d₂ := by
  cases d₁
  cases d₂
  cases he
  cases hv
  cases hp
  rfl

/-- An external-insertion diagram as its two label functions and pairing. -/
private def ExternalInsertionDiagram.equivData {S : Finset (Fin N)} :
    ExternalInsertionDiagram ExternalLabel InternalLabel E N S ≃
      (Fin (2 * E) → ExternalLabel) ×
        (↥S → InternalLabel) × Pairing (2 * S.card + E) where
  toFun d := (d.externalLabel, d.vertexLabel, d.pairing)
  invFun p := ⟨p.1, p.2.1, p.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance ExternalInsertionDiagram.instDecidableEq [DecidableEq ExternalLabel]
    [DecidableEq InternalLabel] {S : Finset (Fin N)} :
    DecidableEq (ExternalInsertionDiagram ExternalLabel InternalLabel E N S) :=
  ExternalInsertionDiagram.equivData.decidableEq

noncomputable instance ExternalInsertionDiagram.instFintype [Fintype ExternalLabel]
    [Fintype InternalLabel] {S : Finset (Fin N)} :
    Fintype (ExternalInsertionDiagram ExternalLabel InternalLabel E N S) :=
  Fintype.ofEquiv _ ExternalInsertionDiagram.equivData.symm

/-- The graph joining distinct external or interaction vertices whose legs are paired. -/
noncomputable def ExternalInsertionDiagram.vertexGraph {S : Finset (Fin N)}
    (d : ExternalInsertionDiagram ExternalLabel InternalLabel E N S) :
    SimpleGraph (ExternalInsertionVertex E S) :=
  d.pairing.vertexGraph (externalInsertionVertexOfLeg (E := E))

/-- Two dependent external-insertion diagrams are the same diagram
after equality of their external sizes and interaction supports, provided
their three original fields are equal in the heterogeneous sense. -/
theorem ExternalInsertionDiagram.heq_of_fields
    {ExternalLabel InternalLabel : Type*} {E₁ E₂ n : ℕ}
    {S₁ S₂ : Finset (Fin n)}
    (hE : E₁ = E₂) (hS : S₁ = S₂)
    (p : ExternalInsertionDiagram ExternalLabel InternalLabel E₁ n S₁)
    (q : ExternalInsertionDiagram ExternalLabel InternalLabel E₂ n S₂)
    (he : HEq p.externalLabel q.externalLabel)
    (hv : HEq p.vertexLabel q.vertexLabel)
    (hp : HEq p.pairing q.pairing) :
    HEq p q := by
  cases hE
  cases hS
  exact heq_of_eq (ExternalInsertionDiagram.ext
    (eq_of_heq he) (eq_of_heq hv) (eq_of_heq hp))

end Common
end SecondQuantization
