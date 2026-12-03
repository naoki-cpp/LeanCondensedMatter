import LeanCondensedMatter.SecondQuantization.Common.Diagrammatics.Quartic.Core.Connected

set_option linter.style.header false

/-!
# Quartic component restriction

The label of a restricted vertex is its ambient label.
-/

namespace SecondQuantization
namespace Common

open Combinatorics

variable {Label : Type*} {N : ℕ}

/-- The restricted vertex label is its ambient label. -/
@[simp]
theorem QuarticDiagram.restrictComponent_vertexLabel_equivSigmaParts
    {S : Finset (Fin N)} (d : QuarticDiagram Label N S)
    (B : d.vertexGraph.componentPartitionOn.parts) (v : ↥(B : Finset (Fin N))) :
    (d.restrictComponent B.2).vertexLabel v =
      d.vertexLabel (d.vertexGraph.componentPartitionOn.equivSigmaParts.symm ⟨B, v⟩) :=
  rfl

end Common
end SecondQuantization
