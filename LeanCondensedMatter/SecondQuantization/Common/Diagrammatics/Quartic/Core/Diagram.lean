import LeanCondensedMatter.SecondQuantization.Common.Diagrammatics.Quartic.Core.Leg
import LeanCondensedMatter.Math.Combinatorics.PerfectPairing.VertexDiagram

set_option linter.style.header false

/-!
# Labelled quartic diagrams

A quartic diagram is the constant four-leg specialization of a labelled vertex
diagram. Flattened pairings are used only at interfaces with finite-position
Wick and external-insertion constructions.
-/

namespace SecondQuantization
namespace Common

open Combinatorics

/-- The constant four-leg specialization of a dependent-leg vertex diagram. -/
abbrev QuarticDiagram (Label : Type*) (N : ℕ) (S : Finset (Fin N)) :=
  VertexDiagram (fun _ : Label => Fin 4) S

/-- Flatten the diagram's incident-vertex leg coordinates for finite-position interfaces. -/
noncomputable def QuarticDiagram.flatPairing {Label : Type*} {N : ℕ}
    {S : Finset (Fin N)} (d : QuarticDiagram Label N S) : Pairing (2 * S.card) :=
  d.pairing.transport ((quarticLegEquiv S).trans (Equiv.sigmaEquivProd ↥S (Fin 4)).symm)

/-- Connected diagrams in the constant four-leg family. -/
abbrev ConnectedQuarticDiagram (Label : Type*) (N : ℕ) (S : Finset (Fin N)) :=
  {d : QuarticDiagram Label N S // d.IsConnected}

noncomputable instance ConnectedQuarticDiagram.instFintype {Label : Type*} [Fintype Label]
    {N : ℕ} {S : Finset (Fin N)} : Fintype (ConnectedQuarticDiagram Label N S) :=
  Fintype.ofFinite _

end Common
end SecondQuantization
