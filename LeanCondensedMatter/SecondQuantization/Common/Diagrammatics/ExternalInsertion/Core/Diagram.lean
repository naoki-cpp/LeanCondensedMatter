import LeanCondensedMatter.Math.Combinatorics.PerfectPairing.VertexDiagram
import LeanCondensedMatter.SecondQuantization.Common.Diagrammatics.ExternalInsertion.Core.LegOrder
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

/-- The vertex incident to a flattened external-insertion diagram leg. -/
noncomputable abbrev externalInsertionVertexOfLeg {E : ℕ} {S : Finset (Fin N)}
    (leg : Fin (2 * (2 * S.card + E))) : ExternalInsertionVertex E S :=
  Sum.map id Prod.fst (externalInsertionLegEquiv E S leg)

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

/-- The two label functions enforce the sector constraint by type. Each
external vertex has one leg and each interaction vertex has four, regardless
of the labels. The only pairing is the intrinsic one over these vertices. -/
abbrev ExternalInsertionDiagram (ExternalLabel InternalLabel : Type*) (E N : ℕ)
    (S : Finset (Fin N)) :=
  VertexDiagram.Data ((Fin (2 * E) → ExternalLabel) × (↥S → InternalLabel))
    (fun _ (v : ExternalInsertionVertex E S) => Fin (VertexDiagram.singletonBlockSize 4 v))

/-- Canonical external-first coordinates on the intrinsic legs. -/
private noncomputable def externalInsertionFlatLegEquiv (E : ℕ) (S : Finset (Fin N)) :
    Fin (2 * (2 * S.card + E)) ≃
      (Σ v : ExternalInsertionVertex E S, Fin (VertexDiagram.singletonBlockSize 4 v)) :=
  (externalInsertionLegEquiv E S).trans (VertexDiagram.singletonBlockLegEquiv 4).symm

/-- Ordered coordinates for evaluation and signs. The inverse uses the same
leg equivalence, so transporting the pairing back recovers the diagram. -/
noncomputable def ExternalInsertionDiagram.equivData {S : Finset (Fin N)} :
    ExternalInsertionDiagram ExternalLabel InternalLabel E N S ≃
      ((Fin (2 * E) → ExternalLabel) × (↥S → InternalLabel)) ×
        Pairing (2 * S.card + E) :=
  VertexDiagram.equivSigma.trans (Equiv.sigmaEquivProdOfEquiv fun _ =>
    PairingOn.transportEquiv (externalInsertionFlatLegEquiv E S))

/-- Labels of the distinguished external vertices. -/
def ExternalInsertionDiagram.externalLabel {S : Finset (Fin N)}
    (d : ExternalInsertionDiagram ExternalLabel InternalLabel E N S) :
    Fin (2 * E) → ExternalLabel := d.1.1

/-- Labels of the interaction vertices. -/
def ExternalInsertionDiagram.vertexLabel {S : Finset (Fin N)}
    (d : ExternalInsertionDiagram ExternalLabel InternalLabel E N S) :
    ↥S → InternalLabel := d.1.2

/-- Ordered pairing view for signs and timed field evaluation. -/
noncomputable def ExternalInsertionDiagram.pairing {S : Finset (Fin N)}
    (d : ExternalInsertionDiagram ExternalLabel InternalLabel E N S) :
    Pairing (2 * S.card + E) :=
  (ExternalInsertionDiagram.equivData d).2

/-- Construct the intrinsic diagram from its canonical ordered coordinates. -/
noncomputable def ExternalInsertionDiagram.ofData {S : Finset (Fin N)}
    (a : Fin (2 * E) → ExternalLabel) (q : ↥S → InternalLabel)
    (P : Pairing (2 * S.card + E)) :
    ExternalInsertionDiagram ExternalLabel InternalLabel E N S :=
  ExternalInsertionDiagram.equivData.symm ((a, q), P)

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
  congrArg Prod.snd (ExternalInsertionDiagram.equivData.apply_symm_apply ((a, q), P))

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
  cases leg using externalInsertionLeg_cases (S := S) (E := E)
  · rw [ExternalInsertion.familyLegEquiv_externalLeg]
    simp [ExternalInsertion.familyVertexEquiv, Equiv.sigmaSumDistrib, Sigma.map]
  · rw [ExternalInsertion.familyLegEquiv_interactionLeg]
    simp [ExternalInsertion.familyVertexEquiv, Equiv.sigmaSumDistrib, Sigma.map]

end Family

/-- Assemble a family of independently paired leg types with labels in ambient
coordinates. Local leg types need not be flattened external-insertion legs;
in particular, an ordinary quartic vacuum diagram can be assembled directly. -/
noncomputable def ExternalInsertion.assembleFamily
    {ι : Type*} {δ : ι → Type*} {S : Finset (Fin N)}
    (e : Fin (2 * (2 * S.card + E)) ≃ Σ B : ι, δ B)
    (a : Fin (2 * E) → ExternalLabel) (q : ↥S → InternalLabel)
    (P : ∀ B, PairingOn (δ B)) :
    ExternalInsertionDiagram ExternalLabel InternalLabel E N S :=
  ExternalInsertionDiagram.ofData a q ((PairingOn.sigmaCongrRight P).transport e)

/-- Assembly preserves the partner within each local leg type. -/
@[simp]
theorem ExternalInsertion.assembleFamily_partner
    {ι : Type*} {δ : ι → Type*} {S : Finset (Fin N)}
    (e : Fin (2 * (2 * S.card + E)) ≃ Σ B : ι, δ B)
    (a : Fin (2 * E) → ExternalLabel) (q : ↥S → InternalLabel)
    (P : ∀ B, PairingOn (δ B)) (B : ι) (i : δ B) :
    (ExternalInsertion.assembleFamily e a q P).pairing.partner (e.symm ⟨B, i⟩) =
      e.symm ⟨B, (P B).partner i⟩ := by
  simp [ExternalInsertion.assembleFamily]


end Common
end SecondQuantization
