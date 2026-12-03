import LeanCondensedMatter.Combinatorics.PerfectPairing.PairEndpoints
import LeanCondensedMatter.Combinatorics.PerfectPairing.ComponentDecomposition
import LeanCondensedMatter.Combinatorics.Shuffle.FinpartitionOrderShuffle
import LeanCondensedMatter.SecondQuantization.Common.Diagrammatics.Quartic.Core.Ordered

set_option linter.style.header false

/-!
# Component-local quartic pairing compatibility

The fixed-width flattened component leg map is a specialization of `FiniteIndex.blockMap`.
Normalized-pair decomposition uses the general `VertexDiagram` API.

The results depend only on `Common.QuarticDiagram`; no fermionic or bosonic operator realization is
used.
-/

namespace SecondQuantization
namespace Common

open Combinatorics

variable {Label : Type*} {N : ℕ}

/-- Embed a component-local ordered flattened leg into the assembled global ordered-leg
enumeration. -/
noncomputable def QuarticDiagram.componentOrderedLeg {S : Finset (Fin N)}
    (d : QuarticDiagram Label N S) (shuffle : d.vertexGraph.componentPartitionOn.PartShuffle)
    (B : d.vertexGraph.componentPartitionOn.parts) :
    Fin (2 * (2 * (B : Finset (Fin N)).card)) → Fin (2 * (2 * S.card)) :=
  FiniteIndex.blockMap
    (by ring : 2 * (2 * (B : Finset (Fin N)).card) = (B : Finset (Fin N)).card * 4)
    (by ring : 2 * (2 * S.card) = S.card * 4)
    (fun i => shuffle.slotEquiv ⟨B, i⟩)

@[simp]
theorem QuarticDiagram.orderedQuarticLegEquiv_componentOrderedLeg
    {S : Finset (Fin N)} (d : QuarticDiagram Label N S)
    (shuffle : d.vertexGraph.componentPartitionOn.PartShuffle) (B : d.vertexGraph.componentPartitionOn.parts)
    (p : Fin (2 * (2 * (B : Finset (Fin N)).card))) :
    orderedQuarticLegEquiv S.card (d.componentOrderedLeg shuffle B p) =
      (shuffle.slotEquiv ⟨B, (orderedQuarticLegEquiv (B : Finset (Fin N)).card p).1⟩,
        (orderedQuarticLegEquiv (B : Finset (Fin N)).card p).2) :=
  FiniteIndex.blockEquiv_blockMap
    (by ring : 2 * (2 * (B : Finset (Fin N)).card) = (B : Finset (Fin N)).card * 4)
    (by ring : 2 * (2 * S.card) = S.card * 4)
    (fun i => shuffle.slotEquiv ⟨B, i⟩) p

end Common
end SecondQuantization
