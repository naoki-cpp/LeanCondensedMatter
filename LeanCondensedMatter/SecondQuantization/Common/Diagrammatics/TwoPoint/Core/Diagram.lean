import LeanCondensedMatter.SecondQuantization.Common.Diagrammatics.ExternalInsertion.Core.Diagram
import LeanCondensedMatter.SecondQuantization.Common.Diagrammatics.ExternalComponents
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Data.Fintype.EquivFin

set_option linter.style.header false

/-!
# Two-point diagrams with external legs

Two-point diagrams are the `E = 1` specialization of external-insertion diagrams.
All stored pairings use the same external-first leg coordinates.

Two connectedness notions are deliberately separated:

* `HasNoVacuumComponent d.vertexGraph` says that every interaction vertex lies in a component
  meeting the external sector. This is the condition produced by cancellation of vacuum bubbles in
  a normalized correlation function.
* `IsExternallyConnected` additionally requires the two external vertices to lie in the same
  component.  This is the connected two-point Green-function condition.
-/

namespace SecondQuantization
namespace Common

open Combinatorics

variable {ExternalLabel InternalLabel : Type*} {N : ℕ}

/-- The vertices of a two-point diagram: two external vertices and the interaction vertices. -/
abbrev TwoPointVertex (S : Finset (Fin N)) : Type := Fin 2 ⊕ ↥S

/-- The legs of a two-point diagram: one leg at each external vertex and four at each interaction
vertex. -/
abbrev TwoPointLeg (S : Finset (Fin N)) : Type := Fin 2 ⊕ (↥S × Fin 4)

/-- The canonical external-insertion leg enumeration at E = 1. -/
noncomputable abbrev twoPointLegEquiv (S : Finset (Fin N)) :
    Fin (2 * (2 * S.card + 1)) ≃ TwoPointLeg S :=
  externalInsertionLegEquiv 1 S

/-- The flattened leg belonging to external vertex `e`. -/
noncomputable def twoPointExternalLeg (S : Finset (Fin N)) (e : Fin 2) :
    Fin (2 * (2 * S.card + 1)) :=
  (twoPointLegEquiv S).symm (Sum.inl e)

/-- The flattened local leg `l` belonging to interaction vertex `v`. -/
noncomputable def twoPointInteractionLeg {S : Finset (Fin N)} (v : ↥S) (l : Fin 4) :
    Fin (2 * (2 * S.card + 1)) :=
  (twoPointLegEquiv S).symm (Sum.inr (v, l))

/-- The vertex incident to a flattened two-point leg. -/
noncomputable def twoPointVertexOfLeg {S : Finset (Fin N)}
    (leg : Fin (2 * (2 * S.card + 1))) : TwoPointVertex S :=
  match twoPointLegEquiv S leg with
  | Sum.inl e => Sum.inl e
  | Sum.inr p => Sum.inr p.1

@[simp]
theorem twoPointVertexOfLeg_externalLeg (S : Finset (Fin N)) (e : Fin 2) :
    twoPointVertexOfLeg (twoPointExternalLeg S e) = (Sum.inl e : TwoPointVertex S) := by
  simp [twoPointVertexOfLeg, twoPointExternalLeg]

@[simp]
theorem twoPointVertexOfLeg_interactionLeg {S : Finset (Fin N)} (v : ↥S) (l : Fin 4) :
    twoPointVertexOfLeg (twoPointInteractionLeg v l) = (Sum.inr v : TwoPointVertex S) := by
  simp [twoPointVertexOfLeg, twoPointInteractionLeg]

/-- A two-point diagram is an external-insertion diagram with two external legs. -/
abbrev TwoPointDiagram (ExternalLabel InternalLabel : Type*) (N : ℕ)
    (S : Finset (Fin N)) :=
  ExternalInsertionDiagram ExternalLabel InternalLabel 1 N S

/-- The two external vertices belong to the same graph component. -/
def TwoPointDiagram.ExternalVerticesConnected {S : Finset (Fin N)}
    (d : TwoPointDiagram ExternalLabel InternalLabel N S) : Prop :=
  d.vertexGraph.Reachable
    (Sum.inl (0 : Fin 2) : TwoPointVertex S)
    (Sum.inl (1 : Fin 2) : TwoPointVertex S)

/-- A connected two-point diagram: no vacuum component remains, and the two external vertices are
connected to one another. -/
def TwoPointDiagram.IsExternallyConnected {S : Finset (Fin N)}
    (d : TwoPointDiagram ExternalLabel InternalLabel N S) : Prop :=
  HasNoVacuumComponent d.vertexGraph ∧ d.ExternalVerticesConnected

/-- Two-point diagrams with no vacuum component. -/
def VacuumFreeTwoPointDiagram (ExternalLabel InternalLabel : Type*) (N : ℕ)
    (S : Finset (Fin N)) : Type _ :=
  {d : TwoPointDiagram ExternalLabel InternalLabel N S // HasNoVacuumComponent d.vertexGraph}

/-- Two-point diagrams connected relative to both external vertices. -/
def ExternallyConnectedTwoPointDiagram (ExternalLabel InternalLabel : Type*) (N : ℕ)
    (S : Finset (Fin N)) : Type _ :=
  {d : TwoPointDiagram ExternalLabel InternalLabel N S // d.IsExternallyConnected}

noncomputable instance VacuumFreeTwoPointDiagram.instFintype [Fintype ExternalLabel]
    [Fintype InternalLabel] {S : Finset (Fin N)} :
    Fintype (VacuumFreeTwoPointDiagram ExternalLabel InternalLabel N S) :=
  Fintype.ofFinite {d : TwoPointDiagram ExternalLabel InternalLabel N S // HasNoVacuumComponent d.vertexGraph}

noncomputable instance ExternallyConnectedTwoPointDiagram.instFintype [Fintype ExternalLabel]
    [Fintype InternalLabel] {S : Finset (Fin N)} :
    Fintype (ExternallyConnectedTwoPointDiagram ExternalLabel InternalLabel N S) :=
  Fintype.ofFinite {d : TwoPointDiagram ExternalLabel InternalLabel N S // d.IsExternallyConnected}

end Common
end SecondQuantization
