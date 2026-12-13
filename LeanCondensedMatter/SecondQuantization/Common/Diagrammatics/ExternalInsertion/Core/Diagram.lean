import LeanCondensedMatter.Math.Combinatorics.PerfectPairing.VertexDiagram
import LeanCondensedMatter.Math.Combinatorics.FiniteIndex.Block
import Mathlib.Data.Finset.Sort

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
def ExternalInsertionDiagram.equivData {S : Finset (Fin N)} :
    ExternalInsertionDiagram ExternalLabel InternalLabel E N S ≃
      ((Fin (2 * E) → ExternalLabel) × (↥S → InternalLabel)) ×
        Pairing (2 * S.card + E) where
  toFun d := ((d.externalLabel, d.vertexLabel), d.pairing)
  invFun p := ⟨p.1.1, p.1.2, p.2⟩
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

/-- A proper 1PI diagram has at least one interaction vertex and is irreducible
under cuts of pairs internal to the interaction sector. -/
def ExternalInsertionDiagram.IsOneParticleIrreducible {S : Finset (Fin N)}
    (d : ExternalInsertionDiagram ExternalLabel InternalLabel E N S) : Prop :=
  S.Nonempty ∧ d.pairing.IsBridgeFreeOn (externalInsertionVertexOfLeg (E := E))
    (fun v => ∃ w : ↥S, v = Sum.inr w)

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

/-- Connectivity is invariant under transport of the diagram's finite indices. -/
theorem ExternalInsertionDiagram.preconnected_of_heq
    {ExternalLabel InternalLabel : Type*} {E₁ E₂ n : ℕ}
    {S₁ S₂ : Finset (Fin n)}
    (hE : E₁ = E₂) (hS : S₁ = S₂)
    (p : ExternalInsertionDiagram ExternalLabel InternalLabel E₁ n S₁)
    (q : ExternalInsertionDiagram ExternalLabel InternalLabel E₂ n S₂)
    (h : HEq p q) (hp : p.vertexGraph.Preconnected) :
    q.vertexGraph.Preconnected := by
  cases hE
  cases hS
  rw [← eq_of_heq h]
  exact hp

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

/-- The sector-compatible vertex diagrams are exactly the dependent pairing
data with separate external and interaction labels. This equivalence works
also for zero-leg and nonuniform internal vertices. -/
noncomputable def externalVertexDiagramEquiv {S : Finset (Fin N)}
    (Leg : InternalLabel → Type*) :
    (Σ q : (Fin (2 * E) → ExternalLabel) × (↥S → InternalLabel),
      PairingOn (Fin (2 * E) ⊕ (Σ v : ↥S, Leg (q.2 v)))) ≃
      ExternalVertexDiagram ExternalLabel InternalLabel Leg E S := by
  let V := ↥(Finset.univ : Finset (ExternalInsertionVertex E S))
  let p (l : V → ExternalLabel ⊕ InternalLabel) :=
    ∃ a : Fin (2 * E) → ExternalLabel, ∃ q : ↥S → InternalLabel,
      l = externalInsertionCombinedLabel a q
  let e : ((Fin (2 * E) → ExternalLabel) × (↥S → InternalLabel)) ≃
      {l : V → ExternalLabel ⊕ InternalLabel // p l} :=
    Equiv.ofBijective
      (fun x => ⟨externalInsertionCombinedLabel x.1 x.2, x.1, x.2, rfl⟩)
      ⟨by
        intro x y h
        have hl := congrArg Subtype.val h
        apply Prod.ext
        · funext i
          exact Sum.inl.inj (congrFun hl ⟨Sum.inl i, Finset.mem_univ _⟩)
        · funext i
          exact Sum.inr.inj (congrFun hl ⟨Sum.inr i, Finset.mem_univ _⟩),
        by
          rintro ⟨l, a, q, rfl⟩
          exact ⟨(a, q), rfl⟩⟩
  let F (l : V → ExternalLabel ⊕ InternalLabel) :=
    PairingOn (Σ v : V, Sum.elim (fun _ : ExternalLabel => PUnit) Leg (l v))
  let e' : (Σ q : (Fin (2 * E) → ExternalLabel) × (↥S → InternalLabel),
      PairingOn (Fin (2 * E) ⊕ (Σ v : ↥S, Leg (q.2 v)))) ≃
      (Σ l : {l : V → ExternalLabel ⊕ InternalLabel // p l}, F l.1) :=
    Equiv.sigmaCongr e (fun q =>
      PairingOn.transportEquiv (externalInsertionCombinedLegEquiv Leg q.1 q.2).symm)
  exact e'.trans ((Equiv.subtypeSigmaEquiv F p).symm.trans
    ((VertexDiagram.equivSigma (Leg := Sum.elim (fun _ : ExternalLabel => PUnit) Leg)
      (S := (Finset.univ : Finset (ExternalInsertionVertex E S)))).symm.subtypeEquiv
        (fun _ => Iff.rfl)))

/-- The existing quartic syntax is a coordinate realization of the dependent
vertex-diagram representation. -/
noncomputable def ExternalInsertionDiagram.vertexDiagramEquiv {S : Finset (Fin N)} :
    ExternalInsertionDiagram ExternalLabel InternalLabel E N S ≃
      ExternalVertexDiagram ExternalLabel InternalLabel (fun _ => Fin 4) E S := by
  let e : Fin (2 * E) ⊕ (Σ _ : ↥S, Fin 4) ≃ Fin (2 * (2 * S.card + E)) :=
    (Equiv.sumCongr (Equiv.refl (Fin (2 * E)))
      (Equiv.sigmaEquivProd ↥S (Fin 4))).trans (externalInsertionLegEquiv E S).symm
  exact ExternalInsertionDiagram.equivData.trans
    ((Equiv.prodCongr (Equiv.refl _) (PairingOn.transportEquiv e)).trans
      ((Equiv.sigmaEquivProd _ _).symm.trans
        (externalVertexDiagramEquiv (fun _ => Fin 4))))

/-- The flattened quartic coordinates identify exactly the intrinsic vertex legs. -/
noncomputable def ExternalInsertionDiagram.vertexDiagramLegEquiv {S : Finset (Fin N)}
    (d : ExternalInsertionDiagram ExternalLabel InternalLabel E N S) :
    Fin (2 * (2 * S.card + E)) ≃
      (Σ v : ↥(Finset.univ : Finset (ExternalInsertionVertex E S)),
        Sum.elim (fun _ : ExternalLabel => PUnit) (fun _ : InternalLabel => Fin 4)
          ((ExternalInsertionDiagram.vertexDiagramEquiv d).1.vertexLabel v)) :=
  ((externalInsertionLegEquiv E S).trans
    (Equiv.sumCongr (Equiv.refl (Fin (2 * E))) (Equiv.sigmaEquivProd ↥S (Fin 4)).symm)).trans
    (externalInsertionCombinedLegEquiv (fun _ => Fin 4) d.externalLabel d.vertexLabel)

/-- The coordinate change retains each leg's incident vertex. -/
theorem ExternalInsertionDiagram.vertexDiagramLegEquiv_vertex {S : Finset (Fin N)}
    (d : ExternalInsertionDiagram ExternalLabel InternalLabel E N S)
    (i : Fin (2 * (2 * S.card + E))) :
    (d.vertexDiagramLegEquiv i).1.1 = externalInsertionVertexOfLeg i := by
  let e := externalInsertionLegEquiv E S
  let g := Equiv.sumCongr (Equiv.refl (Fin (2 * E))) (Equiv.sigmaEquivProd ↥S (Fin 4)).symm
  let f := externalInsertionCombinedLegEquiv (fun _ => Fin 4) d.externalLabel d.vertexLabel
  obtain ⟨l, rfl⟩ := e.symm.surjective i
  rcases l with a | ⟨v, k⟩
  · change (f (g (e (e.symm (Sum.inl a))))).1.1 = externalInsertionVertexOfLeg (e.symm (Sum.inl a))
    rw [show externalInsertionVertexOfLeg (e.symm (Sum.inl a)) = Sum.inl a from
      externalInsertionVertexOfLeg_externalLeg E S a, e.apply_symm_apply]
    rfl
  · change (f (g (e (e.symm (Sum.inr (v, k)))))).1.1 = externalInsertionVertexOfLeg (e.symm (Sum.inr (v, k)))
    rw [show externalInsertionVertexOfLeg (e.symm (Sum.inr (v, k))) = Sum.inr v from
      externalInsertionVertexOfLeg_interactionLeg (E := E) v k, e.apply_symm_apply]
    rfl

/-- The pairing of the vertex diagram is exactly the transported quartic pairing. -/
theorem ExternalInsertionDiagram.vertexDiagram_pairing {S : Finset (Fin N)}
    (d : ExternalInsertionDiagram ExternalLabel InternalLabel E N S) :
    (ExternalInsertionDiagram.vertexDiagramEquiv d).1.pairing =
      d.pairing.transport d.vertexDiagramLegEquiv.symm := by
  change (d.pairing.transport
    ((Equiv.sumCongr (Equiv.refl (Fin (2 * E))) (Equiv.sigmaEquivProd ↥S (Fin 4))).trans
      (externalInsertionLegEquiv E S).symm)).transport
        (externalInsertionCombinedLegEquiv (fun _ => Fin 4) d.externalLabel d.vertexLabel).symm = _
  rw [PairingOn.transport_trans]
  rfl

/-- The dependent representation preserves the incidence graph, including all
external vertices. This is a coordinate change, not a change of connectivity. -/
noncomputable def ExternalInsertionDiagram.vertexDiagramGraphIso {S : Finset (Fin N)}
    (d : ExternalInsertionDiagram ExternalLabel InternalLabel E N S) :
    d.vertexGraph ≃g ((ExternalInsertionDiagram.vertexDiagramEquiv d).1).vertexGraph where
  toEquiv := (Equiv.subtypeUnivEquiv
    fun x : ExternalInsertionVertex E S => Finset.mem_univ x).symm
  map_rel_iff' := by
    intro u v
    change (PairingOn.vertexGraph ((ExternalInsertionDiagram.vertexDiagramEquiv d).1.pairing)
      Sigma.fst).Adj ⟨u, Finset.mem_univ _⟩ ⟨v, Finset.mem_univ _⟩ ↔ d.vertexGraph.Adj u v
    rw [d.vertexDiagram_pairing]
    exact (d.pairing.vertexGraphTransportIso d.vertexDiagramLegEquiv
      (externalInsertionVertexOfLeg (E := E)) Sigma.fst
      (Equiv.subtypeUnivEquiv fun x : ExternalInsertionVertex E S => Finset.mem_univ x).symm
      (fun i => Subtype.ext (d.vertexDiagramLegEquiv_vertex i))).map_rel_iff'

/-- Both graph descriptions have the same connected-component partition on
the original finite vertex set. -/
theorem ExternalInsertionDiagram.vertexDiagram_componentPartition {S : Finset (Fin N)}
    (d : ExternalInsertionDiagram ExternalLabel InternalLabel E N S) :
    (ExternalInsertionDiagram.vertexDiagramEquiv d).1.vertexGraph.componentPartitionOn =
      d.vertexGraph.componentPartition := by
  let D := (ExternalInsertionDiagram.vertexDiagramEquiv d).1
  let φ := d.vertexDiagramGraphIso
  apply Finpartition.eq_of_part_eq_on
  intro v hv
  change D.vertexGraph.componentBlockOn ⟨v, hv⟩ = d.vertexGraph.componentBlock v
  ext x
  rw [D.vertexGraph.mem_componentBlockOn, d.vertexGraph.mem_componentBlock]
  constructor
  · rintro ⟨hx, hreach⟩
    exact (SimpleGraph.Iso.reachable_iff (φ := φ) (u := x) (v := v)).mp hreach
  · intro hreach
    exact ⟨Finset.mem_univ _, (SimpleGraph.Iso.reachable_iff (φ := φ) (u := x) (v := v)).mpr hreach⟩

/-- The component decomposition of an external-insertion diagram is the
ordinary vertex-diagram decomposition with the sector-label constraint.
The constraint on the output is expressed directly on the component labels,
using the partition's canonical vertex enumeration. -/
noncomputable def ExternalVertexDiagram.componentDecompositionEquiv
    {S : Finset (Fin N)} (Leg : InternalLabel → Type*) :
    ExternalVertexDiagram ExternalLabel InternalLabel Leg E S ≃
      {x : Σ π : Finpartition (Finset.univ : Finset (ExternalInsertionVertex E S)),
        ∀ B : π.parts,
          {d : VertexDiagram (Sum.elim (fun _ : ExternalLabel => PUnit) Leg)
            (B : Finset (ExternalInsertionVertex E S)) // d.IsConnected} //
        ∃ a : Fin (2 * E) → ExternalLabel, ∃ q : ↥S → InternalLabel,
          (fun v => (x.2 (x.1.equivSigmaParts v).1).1.vertexLabel
            (x.1.equivSigmaParts v).2) = externalInsertionCombinedLabel a q} :=
  VertexDiagram.componentDecompositionEquivWithLabels
    (fun l => ∃ a : Fin (2 * E) → ExternalLabel, ∃ q : ↥S → InternalLabel,
      l = externalInsertionCombinedLabel a q)

/-- Group elementary external vertices by an arbitrary observable partition,
leaving interaction vertices unchanged. The original dependent vertex data
and pairing are reused; no new diagram syntax is introduced. -/
noncomputable def ExternalInsertionDiagram.groupedVertexDiagram {S : Finset (Fin N)}
    (d : ExternalInsertionDiagram ExternalLabel InternalLabel E N S)
    (ρ : Finpartition (Finset.univ : Finset (Fin (2 * E)))) :=
  (ExternalInsertionDiagram.vertexDiagramEquiv d).1.grouped
    (T := (Finset.univ : Finset (ρ.parts ⊕ ↥S)))
    (fun v => ⟨v.1.elim
      (fun e => Sum.inl ((ρ.equivSigmaParts ⟨e, Finset.mem_univ e⟩).1))
      Sum.inr, Finset.mem_univ _⟩)

end Common
end SecondQuantization
