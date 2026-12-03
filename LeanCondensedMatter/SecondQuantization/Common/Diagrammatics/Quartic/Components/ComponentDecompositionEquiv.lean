import LeanCondensedMatter.Combinatorics.Cumulant.ConnectedDecomposition
import LeanCondensedMatter.SecondQuantization.Common.Diagrammatics.Quartic.Components.ComponentRestriction

set_option linter.style.header false

/-!
# Labelled quartic-diagram component decomposition

Packages the component partition and connected component restrictions of a labelled quartic diagram
as an equivalence with a dependent family of connected diagrams, one on each partition block.
The general dependent-leg decomposition supplies the cumulant interface directly.
-/

namespace SecondQuantization
namespace Common

variable {Label : Type*} {N : ℕ}

/-- The connected-decomposition interface for the constant four-leg family. -/
noncomputable abbrev quarticDiagramConnectedDecomposition
    (Label : Type*) [Fintype Label] (N : ℕ) :
    Combinatorics.ConnectedDecomposition (Fin N) :=
  Combinatorics.VertexDiagram.connectedDecomposition (fun _ : Label => Fin 4)

/-- Build a multiplicative weight on labelled quartic diagrams from an amplitude that factors over
connected components. This is the shared adapter used by statistics-specific quartic amplitudes. -/
noncomputable def QuarticDiagram.multiplicativeWeight
    [Fintype Label] {R : Type*} [CommSemiring R]
    (weight : ∀ {S : Finset (Fin N)}, QuarticDiagram Label N S → R)
    (hfactor : ∀ {S : Finset (Fin N)} (d : QuarticDiagram Label N S),
      weight d =
        ∏ B : d.vertexGraph.componentPartitionOn.parts,
          weight (d.restrictComponent B.2)) :
    Combinatorics.MultiplicativeWeight
      (quarticDiagramConnectedDecomposition Label N) R where
  objectWeight d := weight d
  connectedWeight d := weight d.1
  weight_decompose d := by
    change weight d =
      ∏ B : d.vertexGraph.componentPartitionOn.parts,
        weight (d.restrictComponent B.2)
    exact hfactor d

end Common
end SecondQuantization
