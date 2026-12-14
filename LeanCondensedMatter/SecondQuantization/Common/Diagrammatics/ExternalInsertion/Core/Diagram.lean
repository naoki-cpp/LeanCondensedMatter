import LeanCondensedMatter.Math.Combinatorics.PerfectPairing.VertexDiagram
import LeanCondensedMatter.Math.Combinatorics.FiniteIndex.Block
import Mathlib.Data.Finset.Sort
import Mathlib.Logic.Equiv.Sum
import Mathlib.Logic.Equiv.Prod

set_option linter.style.header false

/-!
# Diagrams with finitely many external insertions

This module owns the statistics-independent diagram syntax for an even external sector with quartic
interaction vertices.  The parameter `E` represents `2 * E` one-legged external insertions, so the
total number of legs is automatically even and the existing ordered `Pairing` API applies without
an additional parity witness.

At `E = 1`, this core directly represents two-point diagrams without a separate diagram type.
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

/-! ## Dependent vertex-diagram representation -/

/-- A single label function on the full external/internal vertex set. The sum tag
records the sector, rather than encoding its arity in a flattened index. -/
def externalInsertionCombinedLabel {S : Finset (Fin N)}
    (a : Fin (2 * E) → ExternalLabel) (q : ↥S → InternalLabel) :
    ↥(Finset.univ : Finset (ExternalInsertionVertex E S)) → ExternalLabel ⊕ InternalLabel :=
  fun v => Sum.elim (Sum.inl ∘ a) (Sum.inr ∘ q) v.1

/-- The mixed diagram's intrinsic legs, for any internal leg family. -/
def externalInsertionCombinedLegEquiv {S : Finset (Fin N)}
    (Leg : InternalLabel → Type*) (a : Fin (2 * E) → ExternalLabel)
    (q : ↥S → InternalLabel) :
    (Fin (2 * E) ⊕ (Σ v : ↥S, Leg (q v))) ≃
      (Σ v : ↥(Finset.univ : Finset (ExternalInsertionVertex E S)),
        Sum.elim (fun _ : ExternalLabel => PUnit) Leg
          (externalInsertionCombinedLabel a q v)) where
  toFun
    | .inl e => ⟨⟨.inl e, Finset.mem_univ _⟩, PUnit.unit⟩
    | .inr ⟨v, l⟩ => ⟨⟨.inr v, Finset.mem_univ _⟩, l⟩
  invFun
    | ⟨⟨.inl e, _⟩, _⟩ => .inl e
    | ⟨⟨.inr v, _⟩, l⟩ => .inr ⟨v, l⟩
  left_inv := by
    rintro (e | ⟨v, l⟩) <;> rfl
  right_inv := by
    rintro ⟨⟨e, h⟩, l⟩
    cases e with
    | inl e => cases l; rfl
    | inr v => rfl

/-- External-insertion diagrams with variable internal arity are ordinary vertex
diagrams on the full external/internal vertex set, with sector-compatible labels.
No additional diagram structure is required. -/
abbrev ExternalVertexDiagram (ExternalLabel InternalLabel : Type*)
    (Leg : InternalLabel → Type*) (E : ℕ) {N : ℕ} (S : Finset (Fin N)) :=
  {d : VertexDiagram (Sum.elim (fun _ : ExternalLabel => PUnit) Leg)
      (Finset.univ : Finset (ExternalInsertionVertex E S)) //
    ∃ a : Fin (2 * E) → ExternalLabel, ∃ q : ↥S → InternalLabel,
      d.vertexLabel = externalInsertionCombinedLabel a q}

/-- Quartic external insertions are a specialization of the intrinsic vertex
diagram. Flattened legs are a coordinate view, not a second stored pairing. -/
abbrev ExternalInsertionDiagram (ExternalLabel InternalLabel : Type*) (E N : ℕ)
    (S : Finset (Fin N)) :=
  ExternalVertexDiagram ExternalLabel InternalLabel (fun _ => Fin 4) E S

/-- The label of a distinguished external vertex, extracted from its sector tag. -/
def ExternalInsertionDiagram.externalLabel {S : Finset (Fin N)}
    (d : ExternalInsertionDiagram ExternalLabel InternalLabel E N S)
    (i : Fin (2 * E)) : ExternalLabel :=
  match h : d.1.vertexLabel ⟨Sum.inl i, Finset.mem_univ _⟩ with
  | .inl a => a
  | .inr _ => False.elim (by
      obtain ⟨a, q, he⟩ := d.2
      rw [he] at h
      cases h)

/-- The label of an interaction vertex, extracted from its sector tag. -/
def ExternalInsertionDiagram.vertexLabel {S : Finset (Fin N)}
    (d : ExternalInsertionDiagram ExternalLabel InternalLabel E N S)
    (i : ↥S) : InternalLabel :=
  match h : d.1.vertexLabel ⟨Sum.inr i, Finset.mem_univ _⟩ with
  | .inr q => q
  | .inl _ => False.elim (by
      obtain ⟨a, q, he⟩ := d.2
      rw [he] at h
      cases h)

private theorem ExternalInsertionDiagram.combinedLabel_eq {S : Finset (Fin N)}
    (d : ExternalInsertionDiagram ExternalLabel InternalLabel E N S) :
    d.1.vertexLabel = externalInsertionCombinedLabel d.externalLabel d.vertexLabel := by
  rcases d with ⟨⟨l, P⟩, a, q, h⟩
  change l = externalInsertionCombinedLabel a q at h
  subst l
  rfl

/-- Canonical increasing flattened coordinates for a prescribed quartic label family. -/
private noncomputable def externalInsertionFlatLegEquiv {S : Finset (Fin N)}
    (a : Fin (2 * E) → ExternalLabel) (q : ↥S → InternalLabel) :
    Fin (2 * (2 * S.card + E)) ≃
      (Σ v : ↥(Finset.univ : Finset (ExternalInsertionVertex E S)),
        Sum.elim (fun _ : ExternalLabel => PUnit) (fun _ : InternalLabel => Fin 4)
          (externalInsertionCombinedLabel a q v)) :=
  ((externalInsertionLegEquiv E S).trans
    (Equiv.sumCongr (Equiv.refl (Fin (2 * E))) (Equiv.sigmaEquivProd ↥S (Fin 4)).symm)).trans
    (externalInsertionCombinedLegEquiv (fun _ => Fin 4) a q)

/-- The canonical ordered coordinates identify the intrinsic vertex legs. -/
noncomputable def ExternalInsertionDiagram.vertexDiagramLegEquiv {S : Finset (Fin N)}
    (d : ExternalInsertionDiagram ExternalLabel InternalLabel E N S) :
    Fin (2 * (2 * S.card + E)) ≃
      (Σ v : ↥(Finset.univ : Finset (ExternalInsertionVertex E S)),
        Sum.elim (fun _ : ExternalLabel => PUnit) (fun _ : InternalLabel => Fin 4)
          (d.1.vertexLabel v)) :=
  (externalInsertionFlatLegEquiv d.externalLabel d.vertexLabel).trans
    (Equiv.cast (congrArg (fun l : ↥(Finset.univ : Finset (ExternalInsertionVertex E S)) →
      ExternalLabel ⊕ InternalLabel => Σ v,
        Sum.elim (fun _ : ExternalLabel => PUnit) (fun _ : InternalLabel => Fin 4) (l v))
      d.combinedLabel_eq.symm))

/-- Ordered pairing view for signs and timed field evaluation. -/
noncomputable def ExternalInsertionDiagram.pairing {S : Finset (Fin N)}
    (d : ExternalInsertionDiagram ExternalLabel InternalLabel E N S) :
    Pairing (2 * S.card + E) :=
  d.1.pairing.transport d.vertexDiagramLegEquiv

/-- Construct the intrinsic diagram from its canonical ordered coordinates. -/
noncomputable def ExternalInsertionDiagram.ofData {S : Finset (Fin N)}
    (a : Fin (2 * E) → ExternalLabel) (q : ↥S → InternalLabel)
    (P : Pairing (2 * S.card + E)) :
    ExternalInsertionDiagram ExternalLabel InternalLabel E N S :=
  ⟨⟨externalInsertionCombinedLabel a q,
    P.transport (externalInsertionFlatLegEquiv a q).symm⟩, ⟨a, q, rfl⟩⟩

@[simp]
theorem ExternalInsertionDiagram.ofData_externalLabel {S : Finset (Fin N)}
    (a : Fin (2 * E) → ExternalLabel) (q : ↥S → InternalLabel)
    (P : Pairing (2 * S.card + E)) :
    (ExternalInsertionDiagram.ofData a q P).externalLabel = a := rfl

@[simp]
theorem ExternalInsertionDiagram.ofData_vertexLabel {S : Finset (Fin N)}
    (a : Fin (2 * E) → ExternalLabel) (q : ↥S → InternalLabel)
    (P : Pairing (2 * S.card + E)) :
    (ExternalInsertionDiagram.ofData a q P).vertexLabel = q := rfl

@[simp]
theorem ExternalInsertionDiagram.ofData_pairing {S : Finset (Fin N)}
    (a : Fin (2 * E) → ExternalLabel) (q : ↥S → InternalLabel)
    (P : Pairing (2 * S.card + E)) :
    (ExternalInsertionDiagram.ofData a q P).pairing = P :=
  P.transport_symm_transport (externalInsertionFlatLegEquiv a q).symm

/-- The intrinsic diagram is recovered from its ordered coordinate view. -/
noncomputable def ExternalInsertionDiagram.equivData {S : Finset (Fin N)} :
    ExternalInsertionDiagram ExternalLabel InternalLabel E N S ≃
      ((Fin (2 * E) → ExternalLabel) × (↥S → InternalLabel)) ×
        Pairing (2 * S.card + E) where
  toFun d := ((d.externalLabel, d.vertexLabel), d.pairing)
  invFun p := ExternalInsertionDiagram.ofData p.1.1 p.1.2 p.2
  left_inv d := by
    rcases d with ⟨⟨l, P⟩, a, q, h⟩
    change l = externalInsertionCombinedLabel a q at h
    subst l
    apply Subtype.ext
    change (⟨externalInsertionCombinedLabel a q,
      (P.transport (externalInsertionFlatLegEquiv a q)).transport
        (externalInsertionFlatLegEquiv a q).symm⟩ : VertexDiagram _ _) = ⟨_, P⟩
    rw [PairingOn.transport_symm_transport]
  right_inv p := by
    rcases p with ⟨⟨a, q⟩, P⟩
    exact congrArg (fun Q => ((a, q), Q)) (ExternalInsertionDiagram.ofData_pairing a q P)

@[ext]
theorem ExternalInsertionDiagram.ext {S : Finset (Fin N)}
    {d₁ d₂ : ExternalInsertionDiagram ExternalLabel InternalLabel E N S}
    (he : d₁.externalLabel = d₂.externalLabel)
    (hv : d₁.vertexLabel = d₂.vertexLabel) (hp : d₁.pairing = d₂.pairing) : d₁ = d₂ :=
  ExternalInsertionDiagram.equivData.injective (Prod.ext (Prod.ext he hv) hp)

noncomputable instance ExternalInsertionDiagram.instDecidableEq [DecidableEq ExternalLabel]
    [DecidableEq InternalLabel] {S : Finset (Fin N)} :
    DecidableEq (ExternalInsertionDiagram ExternalLabel InternalLabel E N S) :=
  ExternalInsertionDiagram.equivData.decidableEq

noncomputable instance ExternalInsertionDiagram.instFintype [Fintype ExternalLabel]
    [Fintype InternalLabel] {S : Finset (Fin N)} :
    Fintype (ExternalInsertionDiagram ExternalLabel InternalLabel E N S) :=
  Fintype.ofEquiv _ ExternalInsertionDiagram.equivData.symm

/-- Product of a commutative local weight over the quartic interaction vertices. External
insertions carry labels but no scalar interaction weight at this statistics-independent layer. -/
noncomputable def ExternalInsertionDiagram.vertexWeight {M : Type*} [CommMonoid M]
    {S : Finset (Fin N)}
    (d : ExternalInsertionDiagram ExternalLabel InternalLabel E N S)
    (w : InternalLabel → M) : M :=
  ∏ v : ↥S, w (d.vertexLabel v)

/-- The graph joining distinct external or interaction vertices whose legs are paired. -/
noncomputable def ExternalInsertionDiagram.vertexGraph {S : Finset (Fin N)}
    (d : ExternalInsertionDiagram ExternalLabel InternalLabel E N S) :
    SimpleGraph (ExternalInsertionVertex E S) :=
  d.pairing.vertexGraph (externalInsertionVertexOfLeg (E := E))

/-- The flattened leg order does not change the incident vertex. -/
theorem ExternalInsertionDiagram.vertexDiagramLegEquiv_vertex {S : Finset (Fin N)}
    (d : ExternalInsertionDiagram ExternalLabel InternalLabel E N S)
    (p : Fin (2 * (2 * S.card + E))) :
    (d.vertexDiagramLegEquiv p).1.1 = externalInsertionVertexOfLeg p := by
  rcases d with ⟨⟨l, P⟩, a, q, h⟩
  change l = externalInsertionCombinedLabel a q at h
  subst l
  change (externalInsertionFlatLegEquiv a q p).1.1 = _
  unfold externalInsertionFlatLegEquiv externalInsertionVertexOfLeg
  simp only [Equiv.trans_apply]
  cases externalInsertionLegEquiv E S p with
  | inl e => rfl
  | inr v => rcases v with ⟨v, k⟩; rfl

/-- The ordered graph is just the intrinsic graph with its universal subtype removed. -/
noncomputable def ExternalInsertionDiagram.vertexDiagramGraphIso {S : Finset (Fin N)}
    (d : ExternalInsertionDiagram ExternalLabel InternalLabel E N S) :
    d.1.vertexGraph ≃g d.vertexGraph :=
  d.1.pairing.vertexGraphTransportIso d.vertexDiagramLegEquiv.symm
    Sigma.fst externalInsertionVertexOfLeg
    (Equiv.subtypeUnivEquiv (fun v => Finset.mem_univ v))
    (fun p => by
      rw [← d.vertexDiagramLegEquiv_vertex, Equiv.apply_symm_apply] ; rfl)

/-- A proper 1PI diagram has at least one interaction vertex and is irreducible
under cuts of pairs internal to the interaction sector. -/
def ExternalInsertionDiagram.IsOneParticleIrreducible {S : Finset (Fin N)}
    (d : ExternalInsertionDiagram ExternalLabel InternalLabel E N S) : Prop :=
  S.Nonempty ∧ d.pairing.IsBridgeFreeOn (externalInsertionVertexOfLeg (E := E))
    (fun v => ∃ w : ↥S, v = Sum.inr w)

section Family

variable {ι : Type*} {S : Finset (Fin N)}
    {pairs : ι → ℕ} {slots : ι → Finset (Fin N)}
    (source : Fin (2 * E) ≃ Σ B : ι, Fin (2 * pairs B))
    (interaction : ↥S ≃ Σ B : ι, ↥(slots B))

/-- Flatten arbitrary independently assigned sectors. In particular, a block
may have zero external pairs but nonempty interaction slots. No partition of
the external vertices into nonempty parts is required. -/
noncomputable def ExternalInsertion.familyLegEquiv :
    Fin (2 * (2 * S.card + E)) ≃
      Σ B : ι, Fin (2 * (2 * (slots B).card + pairs B)) := by
  classical
  let eInt := (interaction.prodCongr (Equiv.refl (Fin 4))).trans
    (Equiv.sigmaProdDistrib (fun B : ι => ↥(slots B)) (Fin 4))
  exact ((externalInsertionLegEquiv E S).trans
    (Equiv.sumCongr source eInt)).trans <|
    (Equiv.sigmaSumDistrib _ _).symm.trans (Equiv.sigmaCongrRight (fun B =>
      (externalInsertionLegEquiv (pairs B) (slots B)).symm))

/-- Vertex coordinates associated with the same arbitrary family of sectors. -/
noncomputable def ExternalInsertion.familyVertexEquiv :
    ExternalInsertionVertex E S ≃ Σ B : ι, ExternalInsertionVertex (pairs B) (slots B) :=
  (Equiv.sumCongr source interaction).trans (Equiv.sigmaSumDistrib _ _).symm

@[simp]
theorem ExternalInsertion.familyLegEquiv_externalLeg (e : Fin (2 * E)) :
    ExternalInsertion.familyLegEquiv source interaction (externalInsertionExternalLeg E S e) =
      ⟨(source e).1,
        externalInsertionExternalLeg (pairs (source e).1) (slots (source e).1) (source e).2⟩ := by
  simp [ExternalInsertion.familyLegEquiv, externalInsertionExternalLeg, Equiv.sigmaSumDistrib, Sigma.map]

@[simp]
theorem ExternalInsertion.familyLegEquiv_interactionLeg (v : ↥S) (i : Fin 4) :
    ExternalInsertion.familyLegEquiv source interaction (externalInsertionInteractionLeg (E := E) v i) =
      ⟨(interaction v).1,
        externalInsertionInteractionLeg (E := pairs (interaction v).1) (interaction v).2 i⟩ := by
  simp [ExternalInsertion.familyLegEquiv, externalInsertionInteractionLeg, Equiv.sigmaSumDistrib, Sigma.map]

/-- The family leg and vertex equivalences retain the same incident vertex. -/
theorem ExternalInsertion.familyVertexEquiv_vertexOfLeg (leg : Fin (2 * (2 * S.card + E))) :
    ExternalInsertion.familyVertexEquiv source interaction (externalInsertionVertexOfLeg leg) =
      ⟨(ExternalInsertion.familyLegEquiv source interaction leg).1,
        externalInsertionVertexOfLeg (ExternalInsertion.familyLegEquiv source interaction leg).2⟩ := by
  classical
  obtain ⟨x, rfl⟩ := (externalInsertionLegEquiv E S).symm.surjective leg
  cases x with
  | inl e =>
      rw [show (externalInsertionLegEquiv E S).symm (Sum.inl e) =
        externalInsertionExternalLeg E S e from rfl]
      rw [ExternalInsertion.familyLegEquiv_externalLeg]
      simp [ExternalInsertion.familyVertexEquiv, Equiv.sigmaSumDistrib, Sigma.map]
  | inr p =>
      obtain ⟨v, i⟩ := p
      rw [show (externalInsertionLegEquiv E S).symm (Sum.inr (v, i)) =
        externalInsertionInteractionLeg (E := E) v i from rfl]
      rw [ExternalInsertion.familyLegEquiv_interactionLeg]
      simp [ExternalInsertion.familyVertexEquiv, Equiv.sigmaSumDistrib, Sigma.map]

/-- Assemble an arbitrary family of paired diagrams in its given source and
interaction coordinates, without assuming that the local diagrams are connected
or that every block has an external leg. -/
noncomputable def ExternalInsertion.assembleFamily
    {ExternalLabel InternalLabel : Type*}
    (F : ∀ B : ι, ExternalInsertionDiagram ExternalLabel InternalLabel (pairs B) N (slots B)) :
    ExternalInsertionDiagram ExternalLabel InternalLabel E N S :=
  ExternalInsertionDiagram.ofData
    (fun i => (F (source i).1).externalLabel (source i).2)
    (fun v => (F (interaction v).1).vertexLabel (interaction v).2)
    ((PairingOn.sigmaCongrRight fun B => (F B).pairing).transport
      (ExternalInsertion.familyLegEquiv source interaction))

/-- The family assembly is closed under the local pairing of every block,
including blocks without external legs. -/
@[simp]
theorem ExternalInsertion.assembleFamily_partner
    {ExternalLabel InternalLabel : Type*}
    (F : ∀ B : ι, ExternalInsertionDiagram ExternalLabel InternalLabel (pairs B) N (slots B))
    (B : ι) (i : Fin (2 * (2 * (slots B).card + pairs B))) :
    (ExternalInsertion.assembleFamily source interaction F).pairing.partner
        ((ExternalInsertion.familyLegEquiv source interaction).symm ⟨B, i⟩) =
      (ExternalInsertion.familyLegEquiv source interaction).symm ⟨B, (F B).pairing.partner i⟩ := by
  simp [ExternalInsertion.assembleFamily]

end Family

end Common
end SecondQuantization
