import LeanCondensedMatter.Math.Combinatorics.Order.Finite
import LeanCondensedMatter.SecondQuantization.Common.Diagrammatics.ExternalInsertion.Core.Diagram
import LeanCondensedMatter.SecondQuantization.Common.Diagrammatics.ExternalComponents

set_option linter.style.header false

/-!
# Interaction-slot relabeling for arbitrary external insertions

A relabeling changes the quartic interaction slots while leaving all `2 * E` external
insertions and their labels fixed. It transports the flattened-leg pairing through the
canonical external-first leg enumeration. The induced vertex-graph equivalence preserves
reachability and absence of purely vacuum components.
-/

namespace SecondQuantization
namespace Common

open Combinatorics
open scoped BigOperators

variable {ExternalLabel InternalLabel : Type*} {E N M : ℕ}
  {T : Finset (Fin N)} {U : Finset (Fin M)}

/-- Relabeling the interaction vertices relabels the flattened legs. -/
noncomputable def externalInsertionLegCongr (e : ↥T ≃ ↥U) :
    Fin (2 * (2 * T.card + E)) ≃ Fin (2 * (2 * U.card + E)) :=
  (externalInsertionLegEquiv E T).trans
    ((Equiv.sumCongr (Equiv.refl (Fin (2 * E))) (e.prodCongr (Equiv.refl (Fin 4)))).trans
      (externalInsertionLegEquiv E U).symm)

/-- Relabeling interaction vertices leaves every external source leg at
its exact original external insertion index. -/
@[simp]
theorem externalInsertionLegCongr_externalLeg
    (e : ↥T ≃ ↥U) (x : Fin (2 * E)) :
    externalInsertionLegCongr (E := E) e
      (externalInsertionExternalLeg E T x) =
      externalInsertionExternalLeg E U x := by
  apply (externalInsertionLegEquiv E U).injective
  simp [externalInsertionLegCongr, externalInsertionExternalLeg]

/-- Relabeling a quartic interaction vertex does not change the
corresponding local quartic leg number. -/
@[simp]
theorem externalInsertionLegCongr_interactionLeg
    (e : ↥T ≃ ↥U) (v : ↥T) (i : Fin 4) :
    externalInsertionLegCongr (E := E) e
      (externalInsertionInteractionLeg (E := E) v i) =
      externalInsertionInteractionLeg (E := E) (e v) i := by
  apply (externalInsertionLegEquiv E U).injective
  simp [externalInsertionLegCongr, externalInsertionInteractionLeg]

/-- **Transport an external-insertion diagram along a relabeling of its interaction vertices.** -/
noncomputable def ExternalInsertionDiagram.slotCongr (e : ↥T ≃ ↥U)
    (d : ExternalInsertionDiagram ExternalLabel InternalLabel E N T) :
    ExternalInsertionDiagram ExternalLabel InternalLabel E M U :=
  ExternalInsertionDiagram.ofData d.externalLabel (fun v => d.vertexLabel (e.symm v))
    (d.pairing.transport (externalInsertionLegCongr (E := E) e).symm)

@[simp]
theorem ExternalInsertionDiagram.slotCongr_externalLabel (e : ↥T ≃ ↥U)
    (d : ExternalInsertionDiagram ExternalLabel InternalLabel E N T) :
    (d.slotCongr (M := M) e).externalLabel = d.externalLabel := rfl

/-- Relabeling interaction slots preserves every commutative product of vertex weights.
The result does not depend on any fermionic or time-ordering conventions. -/
theorem ExternalInsertionDiagram.slotCongr_vertexWeight
    {M : Type*} [CommMonoid M] (e : ↥T ≃ ↥U)
    (d : ExternalInsertionDiagram ExternalLabel InternalLabel E N T)
    (w : InternalLabel → M) :
    (d.slotCongr e).vertexWeight w = d.vertexWeight w := by
  classical
  change (∏ v : ↥U, w (d.vertexLabel (e.symm v))) =
    ∏ v : ↥T, w (d.vertexLabel v)
  exact Equiv.prod_comp e.symm (fun v : ↥T => w (d.vertexLabel v))

/-- Interaction-slot relabeling induces an isomorphism of vertex graphs. -/
noncomputable def ExternalInsertionDiagram.slotCongrVertexGraphIso (e : ↥T ≃ ↥U)
    (d : ExternalInsertionDiagram ExternalLabel InternalLabel E N T) :
    d.vertexGraph ≃g (d.slotCongr (M := M) e).vertexGraph where
  toEquiv := Equiv.sumCongr (Equiv.refl (Fin (2 * E))) e
  map_rel_iff' := by
    intro u v
    change ((d.slotCongr e).pairing.vertexGraph externalInsertionVertexOfLeg).Adj _ _ ↔
      (d.pairing.vertexGraph externalInsertionVertexOfLeg).Adj u v
    simp only [ExternalInsertionDiagram.slotCongr, ExternalInsertionDiagram.ofData_pairing]
    exact (d.pairing.vertexGraphTransportIso (externalInsertionLegCongr (E := E) e)
      (externalInsertionVertexOfLeg (E := E) (S := T))
      (externalInsertionVertexOfLeg (E := E) (S := U))
      (Equiv.sumCongr (Equiv.refl (Fin (2 * E))) e)
      (fun p => by
        cases p using externalInsertionLeg_cases (S := T) (E := E) <;> simp)).map_rel_iff'

/-- The actual external-source connected-component partition is
invariant when arbitrary quartic interaction vertices are relabeled.
This strengthens reachability invariance to equality of the **entire
partition** over the same fixed external insertion slots. -/
theorem ExternalInsertionDiagram.slotCongr_externalComponentPartition
    (e : ↥T ≃ ↥U)
    (d : ExternalInsertionDiagram ExternalLabel InternalLabel E N T) :
    externalComponentPartition (d.slotCongr (M := M) e).vertexGraph =
      externalComponentPartition d.vertexGraph := by
  classical
  exact externalComponentPartition_congr_of_external_fixed
    (d.slotCongrVertexGraphIso (M := M) e) (fun _ => rfl)

/-- The transport is an equivalence of diagram types. -/
noncomputable def ExternalInsertionDiagram.slotCongrEquiv (e : ↥T ≃ ↥U) :
    ExternalInsertionDiagram ExternalLabel InternalLabel E N T ≃
      ExternalInsertionDiagram ExternalLabel InternalLabel E M U :=
  ExternalInsertionDiagram.equivData.trans
    ((Equiv.prodCongr
      (Equiv.prodCongr (Equiv.refl _) (Equiv.arrowCongr e (Equiv.refl InternalLabel)))
      (PairingOn.transportEquiv (externalInsertionLegCongr (E := E) e).symm)).trans
        ExternalInsertionDiagram.equivData.symm)

/-- A concrete equivalence between the preconnected local Wick-diagram
fibers under an arbitrary bijective interaction-slot relabeling. This is
the structural transport needed to compare independent connected
blocks belonging to different physical owner assignments of the same
interaction cardinalities. In particular, it does not insert an
additional permutation or multiplicity of local pairings. -/
noncomputable def ExternalInsertionDiagram.preconnectedSlotCongrEquiv
    (e : ↥T ≃ ↥U) :
    {d : ExternalInsertionDiagram ExternalLabel InternalLabel E N T //
      d.vertexGraph.Preconnected} ≃
    {d : ExternalInsertionDiagram ExternalLabel InternalLabel E M U //
      d.vertexGraph.Preconnected} :=
  Equiv.subtypeEquiv
    (ExternalInsertionDiagram.slotCongrEquiv (E := E) e)
    (fun d => (d.slotCongrVertexGraphIso (M := M) e).preconnected_iff)

/-- Restrict interaction-slot relabeling to diagrams without purely vacuum components. -/
noncomputable def ExternalInsertionDiagram.vacuumFreeSlotCongrEquiv
    (e : ↥T ≃ ↥U) :
    {d : ExternalInsertionDiagram ExternalLabel InternalLabel E N T //
      HasNoVacuumComponent d.vertexGraph} ≃
    {d : ExternalInsertionDiagram ExternalLabel InternalLabel E M U //
      HasNoVacuumComponent d.vertexGraph} :=
  Equiv.subtypeEquiv (ExternalInsertionDiagram.slotCongrEquiv (E := E) e)
    (fun d => (hasNoVacuumComponent_congr_iff
      (d.slotCongrVertexGraphIso (M := M) e) (Equiv.refl (Fin (2 * E))) e
      (fun _ => rfl) (fun _ => rfl)).symm)

/-- The entire fiber of **vacuum-free physical Wick diagrams** over a
fixed external-component partition is preserved bijectively by an
arbitrary interaction-slot relabeling. The external partition is not
reindexed, and vacuum-freeness follows from the actual graph
isomorphism. Thus a physical fixed-partition diagram sum may be
reindexed without inserting extra owner or shuffle multiplicities. -/
noncomputable def ExternalInsertionDiagram.fixedPartitionVacuumFreeSlotCongrEquiv
    (e : ↥T ≃ ↥U)
    (π : Finpartition (Finset.univ : Finset (Fin (2 * E)))) :
    {d : {d : ExternalInsertionDiagram ExternalLabel InternalLabel E N T //
        HasNoVacuumComponent d.vertexGraph} //
      externalComponentPartition d.1.vertexGraph = π} ≃
    {d : {d : ExternalInsertionDiagram ExternalLabel InternalLabel E M U //
        HasNoVacuumComponent d.vertexGraph} //
      externalComponentPartition d.1.vertexGraph = π} :=
  Equiv.subtypeEquiv (ExternalInsertionDiagram.vacuumFreeSlotCongrEquiv
    (E := E) e) (fun d => by
    change externalComponentPartition d.1.vertexGraph = π ↔
      externalComponentPartition (d.1.slotCongr (M := M) e).vertexGraph = π
    rw [d.1.slotCongr_externalComponentPartition (M := M) e])

/-- Canonically enumerate the interaction slots of a vacuum-free external diagram.
External insertion labels are not reordered. -/
noncomputable def ExternalInsertionDiagram.standardizeVacuumFree
    (T : Finset (Fin N)) {m : ℕ} (h : T.card = m) :
    {d : ExternalInsertionDiagram ExternalLabel InternalLabel E N T //
      HasNoVacuumComponent d.vertexGraph} ≃
    {d : ExternalInsertionDiagram ExternalLabel InternalLabel E m
        (Finset.univ : Finset (Fin m)) //
      HasNoVacuumComponent d.vertexGraph} :=
  ExternalInsertionDiagram.vacuumFreeSlotCongrEquiv
    (standardSlotEquivOfCardEq T h)

/-- The increasing support-slot standardization preserves the actual flattened
leg positions. Neither the external legs nor the internal four-leg blocks are
permuted within their sectors. -/
theorem externalInsertionLegCongr_standardize
    (T : Finset (Fin N)) :
    externalInsertionLegCongr (E := E)
      (standardSlotEquiv T) =
      finCongr (by simp) := by
  refine Equiv.ext fun p => Fin.ext ?_
  cases p using externalInsertionLeg_cases (S := T) (E := E)
  · rw [externalInsertionLegCongr_externalLeg, finCongr_apply_coe,
      externalInsertionExternalLeg_val, externalInsertionExternalLeg_val]
  · rw [externalInsertionLegCongr_interactionLeg, finCongr_apply_coe,
      externalInsertionInteractionLeg_val, externalInsertionInteractionLeg_val,
      univ_orderIsoOfFin_symm_val]
    rfl

end Common
end SecondQuantization
