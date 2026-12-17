import LeanCondensedMatter.Math.Combinatorics.PerfectPairing.VertexDiagram
import LeanCondensedMatter.Math.Combinatorics.FiniteIndex.Block
import Mathlib.Data.Finset.Sort
import Mathlib.Logic.Equiv.Sum
import Mathlib.Logic.Equiv.Prod
import LeanCondensedMatter.SecondQuantization.Common.Diagrammatics.ExternalComponents

set_option linter.style.header false

/-!
# Quartic vertex diagrams

The intrinsic diagram has one leg on each of its `2 * E` distinguished external vertices
and four legs on each interaction vertex. The even external sector fixes the pairing
size; odd-sector vanishing is a separate statement. Canonical flattened coordinates
put external vertices first and are used for evaluation and sign computations.
-/

namespace SecondQuantization
namespace Common

open Combinatorics

variable {ExternalLabel InternalLabel : Type*} {E N : ℕ}

/-- The two label functions enforce the sector constraint by type. Each
external vertex has one leg and each interaction vertex has four, regardless
of the labels. The only pairing is the intrinsic one over these vertices. -/
abbrev QuarticDiagram (ExternalLabel InternalLabel : Type*) (E N : ℕ)
    (S : Finset (Fin N)) :=
  VertexDiagram.Data ((Fin (2 * E) → ExternalLabel) × (↥S → InternalLabel))
    (fun _ (v : Fin (2 * E) ⊕ ↥S) => Fin (VertexDiagram.singletonBlockSize 4 v))

/-- Canonical external-first coordinates on the intrinsic legs. -/
private noncomputable def quarticLegEquiv (E : ℕ) (S : Finset (Fin N)) :
    Fin (2 * (2 * S.card + E)) ≃
      (Σ v : Fin (2 * E) ⊕ ↥S, Fin (VertexDiagram.singletonBlockSize 4 v)) :=
  (FiniteIndex.singletonBlockEquiv (r := 2) E S).trans (VertexDiagram.singletonBlockLegEquiv 4).symm

/-- Ordered coordinates for evaluation and signs. The inverse uses the same
leg equivalence, so transporting the pairing back recovers the diagram. -/
noncomputable def QuarticDiagram.equivData {S : Finset (Fin N)} :
    QuarticDiagram ExternalLabel InternalLabel E N S ≃
      ((Fin (2 * E) → ExternalLabel) × (↥S → InternalLabel)) ×
        Pairing (2 * S.card + E) :=
  VertexDiagram.fixedLegDataEquiv (quarticLegEquiv E S)

/-- Labels of the distinguished external vertices. -/
def QuarticDiagram.externalLabel {S : Finset (Fin N)}
    (d : QuarticDiagram ExternalLabel InternalLabel E N S) :
    Fin (2 * E) → ExternalLabel := d.1.1

/-- Labels of the interaction vertices. -/
def QuarticDiagram.vertexLabel {S : Finset (Fin N)}
    (d : QuarticDiagram ExternalLabel InternalLabel E N S) :
    ↥S → InternalLabel := d.1.2

/-- Ordered pairing view for signs and timed field evaluation. -/
noncomputable def QuarticDiagram.pairing {S : Finset (Fin N)}
    (d : QuarticDiagram ExternalLabel InternalLabel E N S) :
    Pairing (2 * S.card + E) :=
  (QuarticDiagram.equivData d).2

/-- Construct the intrinsic diagram from its canonical ordered coordinates. -/
noncomputable def QuarticDiagram.ofData {S : Finset (Fin N)}
    (a : Fin (2 * E) → ExternalLabel) (q : ↥S → InternalLabel)
    (P : Pairing (2 * S.card + E)) :
    QuarticDiagram ExternalLabel InternalLabel E N S :=
  QuarticDiagram.equivData.symm ((a, q), P)

@[simp]
theorem QuarticDiagram.ofData_externalLabel {S : Finset (Fin N)}
    (a : Fin (2 * E) → ExternalLabel) (q : ↥S → InternalLabel)
    (P : Pairing (2 * S.card + E)) :
    (QuarticDiagram.ofData a q P).externalLabel = a := rfl

@[simp]
theorem QuarticDiagram.ofData_vertexLabel {S : Finset (Fin N)}
    (a : Fin (2 * E) → ExternalLabel) (q : ↥S → InternalLabel)
    (P : Pairing (2 * S.card + E)) :
    (QuarticDiagram.ofData a q P).vertexLabel = q := rfl

@[simp]
theorem QuarticDiagram.ofData_pairing {S : Finset (Fin N)}
    (a : Fin (2 * E) → ExternalLabel) (q : ↥S → InternalLabel)
    (P : Pairing (2 * S.card + E)) :
    (QuarticDiagram.ofData a q P).pairing = P :=
  congrArg Prod.snd (QuarticDiagram.equivData.apply_symm_apply ((a, q), P))

@[ext]
theorem QuarticDiagram.ext {S : Finset (Fin N)}
    {d₁ d₂ : QuarticDiagram ExternalLabel InternalLabel E N S}
    (he : d₁.externalLabel = d₂.externalLabel)
    (hv : d₁.vertexLabel = d₂.vertexLabel) (hp : d₁.pairing = d₂.pairing) : d₁ = d₂ :=
  QuarticDiagram.equivData.injective (Prod.ext (Prod.ext he hv) hp)

noncomputable instance QuarticDiagram.instDecidableEq [DecidableEq ExternalLabel]
    [DecidableEq InternalLabel] {S : Finset (Fin N)} :
    DecidableEq (QuarticDiagram ExternalLabel InternalLabel E N S) :=
  QuarticDiagram.equivData.decidableEq

noncomputable instance QuarticDiagram.instFintype [Fintype ExternalLabel]
    [Fintype InternalLabel] {S : Finset (Fin N)} :
    Fintype (QuarticDiagram ExternalLabel InternalLabel E N S) :=
  Fintype.ofEquiv _ QuarticDiagram.equivData.symm

/-- Product of a commutative local weight over the quartic interaction vertices. External
insertions carry labels but no scalar interaction weight at this statistics-independent layer. -/
noncomputable def QuarticDiagram.vertexWeight {M : Type*} [CommMonoid M]
    {S : Finset (Fin N)}
    (d : QuarticDiagram ExternalLabel InternalLabel E N S)
    (w : InternalLabel → M) : M :=
  ∏ v : ↥S, w (d.vertexLabel v)

/-- The ordered pairing view induces exactly the intrinsic vertex graph,
including isolated vertices. -/
theorem QuarticDiagram.vertexGraph_eq_ordered {S : Finset (Fin N)}
    (d : QuarticDiagram ExternalLabel InternalLabel E N S) :
    d.vertexGraph = d.pairing.vertexGraph (FiniteIndex.singletonBlockVertex (r := 2)) := by
  unfold QuarticDiagram.pairing
  have h : (FiniteIndex.singletonBlockVertex (r := 2) (E := E) (S := S)) =
      Sigma.fst ∘ quarticLegEquiv E S := by
    funext p
    cases p using FiniteIndex.singletonBlock_cases (r := 2) (S := S) (E := E) <;>
      simp [quarticLegEquiv, FiniteIndex.singletonIndex, FiniteIndex.blockIndex,
        FiniteIndex.singletonBlockVertex, VertexDiagram.singletonBlockLegEquiv]
  rw [h]
  exact (VertexDiagram.fixedLegDataEquiv_vertexGraph (quarticLegEquiv E S) d).symm

/-- A proper 1PI diagram has at least one interaction vertex and is irreducible
under cuts of pairs internal to the interaction sector. -/
def QuarticDiagram.IsOneParticleIrreducible {S : Finset (Fin N)}
    (d : QuarticDiagram ExternalLabel InternalLabel E N S) : Prop :=
  S.Nonempty ∧ d.pairing.IsBridgeFreeOn (FiniteIndex.singletonBlockVertex (r := 2) (E := E))
    (fun v => ∃ w : ↥S, v = Sum.inr w)

section SlotCongr

variable {M : ℕ} {T : Finset (Fin N)} {U : Finset (Fin M)}

/-- The transport is an equivalence of diagram types. -/
private noncomputable def QuarticDiagram.slotCongrEquiv (e : ↥T ≃ ↥U) :
    QuarticDiagram ExternalLabel InternalLabel E N T ≃
      QuarticDiagram ExternalLabel InternalLabel E M U :=
  QuarticDiagram.equivData.trans
    ((Equiv.prodCongr
      (Equiv.prodCongr (Equiv.refl _) (Equiv.arrowCongr e (Equiv.refl InternalLabel)))
      (PairingOn.transportEquiv (FiniteIndex.singletonBlockCongr (r := 2) (E := E) e).symm)).trans
        QuarticDiagram.equivData.symm)

/-- Transport a diagram by the interaction-slot equivalence. -/
noncomputable def QuarticDiagram.slotCongr (e : ↥T ≃ ↥U)
    (d : QuarticDiagram ExternalLabel InternalLabel E N T) :
    QuarticDiagram ExternalLabel InternalLabel E M U :=
  QuarticDiagram.ofData d.externalLabel (fun v => d.vertexLabel (e.symm v))
    (d.pairing.transport (FiniteIndex.singletonBlockCongr (r := 2) (E := E) e).symm)

@[simp]
theorem QuarticDiagram.slotCongr_externalLabel (e : ↥T ≃ ↥U)
    (d : QuarticDiagram ExternalLabel InternalLabel E N T) :
    (d.slotCongr (M := M) e).externalLabel = d.externalLabel := rfl

/-- Relabeling interaction slots preserves every commutative product of vertex weights.
The result does not depend on any fermionic or time-ordering conventions. -/
theorem QuarticDiagram.slotCongr_vertexWeight
    {M : Type*} [CommMonoid M] (e : ↥T ≃ ↥U)
    (d : QuarticDiagram ExternalLabel InternalLabel E N T)
    (w : InternalLabel → M) :
    (d.slotCongr e).vertexWeight w = d.vertexWeight w := by
  classical
  change (∏ v : ↥U, w (d.vertexLabel (e.symm v))) =
    ∏ v : ↥T, w (d.vertexLabel v)
  exact Equiv.prod_comp e.symm (fun v : ↥T => w (d.vertexLabel v))

/-- Interaction-slot relabeling induces an isomorphism of vertex graphs. -/
private noncomputable def QuarticDiagram.slotCongrVertexGraphIso (e : ↥T ≃ ↥U)
    (d : QuarticDiagram ExternalLabel InternalLabel E N T) :
    d.vertexGraph ≃g (d.slotCongr (M := M) e).vertexGraph where
  toEquiv := Equiv.sumCongr (Equiv.refl (Fin (2 * E))) e
  map_rel_iff' := by
    intro u v
    simp only [QuarticDiagram.vertexGraph_eq_ordered,
      QuarticDiagram.slotCongr, QuarticDiagram.ofData_pairing]
    exact (d.pairing.vertexGraphTransportIso (FiniteIndex.singletonBlockCongr (r := 2) (E := E) e)
      (FiniteIndex.singletonBlockVertex (r := 2) (E := E) (S := T))
      (FiniteIndex.singletonBlockVertex (r := 2) (E := E) (S := U))
      (Equiv.sumCongr (Equiv.refl (Fin (2 * E))) e)
      (fun p => by
        cases p using FiniteIndex.singletonBlock_cases (r := 2) (S := T) (E := E) <;> simp)).map_rel_iff'

/-- Slot relabeling preserves the fiber of preconnected diagrams. -/
noncomputable def QuarticDiagram.preconnectedSlotCongrEquiv
    (e : ↥T ≃ ↥U) :
    {d : QuarticDiagram ExternalLabel InternalLabel E N T //
      d.vertexGraph.Preconnected} ≃
    {d : QuarticDiagram ExternalLabel InternalLabel E M U //
      d.vertexGraph.Preconnected} :=
  Equiv.subtypeEquiv
    (QuarticDiagram.slotCongrEquiv (E := E) e)
    (fun d => (d.slotCongrVertexGraphIso (M := M) e).preconnected_iff)

/-- Restrict interaction-slot relabeling to diagrams without purely vacuum components. -/
noncomputable def QuarticDiagram.vacuumFreeSlotCongrEquiv
    (e : ↥T ≃ ↥U) :
    {d : QuarticDiagram ExternalLabel InternalLabel E N T //
      HasNoVacuumComponent d.vertexGraph} ≃
    {d : QuarticDiagram ExternalLabel InternalLabel E M U //
      HasNoVacuumComponent d.vertexGraph} :=
  Equiv.subtypeEquiv (QuarticDiagram.slotCongrEquiv (E := E) e)
    (fun d => (hasNoVacuumComponent_congr_iff
      (d.slotCongrVertexGraphIso (M := M) e) (Equiv.refl (Fin (2 * E))) e
      (fun _ => rfl) (fun _ => rfl)).symm)

/-- Slot relabeling preserves the vacuum-free fiber over a fixed external partition. -/
noncomputable def QuarticDiagram.fixedPartitionVacuumFreeSlotCongrEquiv
    (e : ↥T ≃ ↥U)
    (π : Finpartition (Finset.univ : Finset (Fin (2 * E)))) :
    {d : {d : QuarticDiagram ExternalLabel InternalLabel E N T //
        HasNoVacuumComponent d.vertexGraph} //
      externalComponentPartition d.1.vertexGraph = π} ≃
    {d : {d : QuarticDiagram ExternalLabel InternalLabel E M U //
        HasNoVacuumComponent d.vertexGraph} //
      externalComponentPartition d.1.vertexGraph = π} :=
  Equiv.subtypeEquiv (QuarticDiagram.vacuumFreeSlotCongrEquiv
    (E := E) e) (fun d => by
    change externalComponentPartition d.1.vertexGraph = π ↔
      externalComponentPartition (d.1.slotCongr (M := M) e).vertexGraph = π
    rw [externalComponentPartition_congr_of_external_fixed
      (d.1.slotCongrVertexGraphIso (M := M) e) (fun _ => rfl)])

end SlotCongr

end Common
end SecondQuantization
