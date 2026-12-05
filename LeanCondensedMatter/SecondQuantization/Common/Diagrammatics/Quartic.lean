import LeanCondensedMatter.Math.Combinatorics.FiniteIndex.Block
import LeanCondensedMatter.Math.Combinatorics.PerfectPairing.VertexDiagram
import Mathlib

set_option linter.style.header false

/-!
# Constant four-leg diagram specializations

Four-leg vertex diagrams specialize the dependent-leg `VertexDiagram`.
Only the four-leg type aliases remain here. Flat coordinates and ordered data
are supplied by the general `VertexDiagram` API.
-/

namespace SecondQuantization
namespace Common

open Combinatorics

/-- The constant four-leg specialization of a dependent-leg vertex diagram. -/
abbrev QuarticDiagram (Label : Type*) (N : ℕ) (S : Finset (Fin N)) :=
  VertexDiagram (fun _ : Label => Fin 4) S

/-- Connected diagrams in the constant four-leg family. -/
abbrev ConnectedQuarticDiagram (Label : Type*) (N : ℕ) (S : Finset (Fin N)) :=
  {d : QuarticDiagram Label N S // d.IsConnected}

noncomputable instance ConnectedQuarticDiagram.instFintype {Label : Type*} [Fintype Label]
    {N : ℕ} {S : Finset (Fin N)} : Fintype (ConnectedQuarticDiagram Label N S) :=
  Fintype.ofFinite _

end Common
end SecondQuantization
