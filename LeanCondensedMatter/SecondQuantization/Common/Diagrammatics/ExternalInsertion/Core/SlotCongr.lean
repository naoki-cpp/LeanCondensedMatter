import LeanCondensedMatter.Math.Combinatorics.FiniteIndex.Block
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

/-- The transport is an equivalence of diagram types. -/
private noncomputable def ExternalInsertionDiagram.slotCongrEquiv (e : ↥T ≃ ↥U) :
    ExternalInsertionDiagram ExternalLabel InternalLabel E N T ≃
      ExternalInsertionDiagram ExternalLabel InternalLabel E M U :=
  ExternalInsertionDiagram.equivData.trans
    ((Equiv.prodCongr
      (Equiv.prodCongr (Equiv.refl _) (Equiv.arrowCongr e (Equiv.refl InternalLabel)))
      (PairingOn.transportEquiv (FiniteIndex.singletonBlockCongr (r := 2) (E := E) e).symm)).trans
        ExternalInsertionDiagram.equivData.symm)

/-- Transport a diagram by the interaction-slot equivalence. -/
noncomputable def ExternalInsertionDiagram.slotCongr (e : ↥T ≃ ↥U)
    (d : ExternalInsertionDiagram ExternalLabel InternalLabel E N T) :
    ExternalInsertionDiagram ExternalLabel InternalLabel E M U :=
  ExternalInsertionDiagram.ofData d.externalLabel (fun v => d.vertexLabel (e.symm v))
    (d.pairing.transport (FiniteIndex.singletonBlockCongr (r := 2) (E := E) e).symm)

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
private noncomputable def ExternalInsertionDiagram.slotCongrVertexGraphIso (e : ↥T ≃ ↥U)
    (d : ExternalInsertionDiagram ExternalLabel InternalLabel E N T) :
    d.vertexGraph ≃g (d.slotCongr (M := M) e).vertexGraph where
  toEquiv := Equiv.sumCongr (Equiv.refl (Fin (2 * E))) e
  map_rel_iff' := by
    intro u v
    change ((d.slotCongr e).pairing.vertexGraph (FiniteIndex.singletonBlockVertex (r := 2))).Adj _ _ ↔
      (d.pairing.vertexGraph (FiniteIndex.singletonBlockVertex (r := 2))).Adj u v
    simp only [ExternalInsertionDiagram.slotCongr, ExternalInsertionDiagram.ofData_pairing]
    exact (d.pairing.vertexGraphTransportIso (FiniteIndex.singletonBlockCongr (r := 2) (E := E) e)
      (FiniteIndex.singletonBlockVertex (r := 2) (E := E) (S := T))
      (FiniteIndex.singletonBlockVertex (r := 2) (E := E) (S := U))
      (Equiv.sumCongr (Equiv.refl (Fin (2 * E))) e)
      (fun p => by
        cases p using FiniteIndex.singletonBlock_cases (r := 2) (S := T) (E := E) <;> simp)).map_rel_iff'

/-- Slot relabeling preserves the fiber of preconnected diagrams. -/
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

/-- Slot relabeling preserves the vacuum-free fiber over a fixed external partition. -/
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
    rw [externalComponentPartition_congr_of_external_fixed
      (d.1.slotCongrVertexGraphIso (M := M) e) (fun _ => rfl)])

end Common
end SecondQuantization
