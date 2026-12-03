import LeanCondensedMatter.Combinatorics.Cumulant.ConnectedDecomposition
import LeanCondensedMatter.SecondQuantization.Common.Diagrammatics.Quartic.Components.ComponentRestriction

set_option linter.style.header false

/-!
# Labelled quartic-diagram component decomposition

Packages the component partition and connected component restrictions of a labelled quartic diagram
as an equivalence with a dependent family of connected diagrams, one on each partition block.
The equivalence is transported from the general dependent-leg construction. It is exposed through the
generic cumulant `ConnectedDecomposition` interface used by connected-diagram sums.
-/

namespace SecondQuantization
namespace Common

variable {Label : Type*} {N : ℕ}

/-- A labelled quartic diagram decomposed into its component partition and connected pieces. -/
noncomputable def QuarticDiagram.componentDecompose {S : Finset (Fin N)}
    (d : QuarticDiagram Label N S) :
    Σ π : Finpartition S,
      ∀ B : π.parts, ConnectedQuarticDiagram Label N (B : Finset (Fin N)) :=
  ⟨d.vertexGraph.componentPartitionOn, fun B => d.restrictComponentConnected B.2⟩

private theorem componentFamily_heq_of_partition_eq {S : Finset (Fin N)}
    (π σ : Finpartition S) (h : π = σ)
    (F : ∀ B : π.parts, ConnectedQuarticDiagram Label N (B : Finset (Fin N)))
    (G : ∀ B : σ.parts, ConnectedQuarticDiagram Label N (B : Finset (Fin N)))
    (hFG : ∀ (B : Finset (Fin N)) (hB : B ∈ π.parts) (hB' : B ∈ σ.parts),
      F ⟨B, hB⟩ = G ⟨B, hB'⟩) : HEq F G := by
  subst σ
  exact heq_of_eq (funext fun B => hFG B.1 B.2 B.2)

/-- Labelled quartic diagrams are equivalent to partitions carrying one connected
diagram per block, by transporting the general dependent-leg decomposition. -/
noncomputable def QuarticDiagram.componentDecompositionEquiv {S : Finset (Fin N)} :
    QuarticDiagram Label N S ≃
      Σ π : Finpartition S,
        ∀ B : π.parts, ConnectedQuarticDiagram Label N (B : Finset (Fin N)) := by
  let E := (quarticDiagramEquivVertexDiagram (Label := Label) S).trans
    (Combinatorics.VertexDiagram.componentDecompositionEquiv.trans
      (Equiv.sigmaCongrRight fun π : Finpartition S =>
        Equiv.piCongrRight fun B : π.parts =>
          (connectedQuarticDiagramEquivVertexDiagram (Label := Label) (B : Finset (Fin N))).symm))
  have hE (d : QuarticDiagram Label N S) : E d = d.componentDecompose := by
    let D := quarticDiagramEquivVertexDiagram S d
    have hπ : D.vertexGraph.componentPartitionOn = d.vertexGraph.componentPartitionOn :=
      congrArg (fun G : SimpleGraph ↥S => G.componentPartitionOn)
        (quarticDiagramEquivVertexDiagram_vertexGraph d)
    apply Sigma.ext hπ
    apply componentFamily_heq_of_partition_eq _ _ hπ
    intro B hB hB'
    apply (connectedQuarticDiagramEquivVertexDiagram (Label := Label) B).injective
    apply Subtype.ext
    change (connectedQuarticDiagramEquivVertexDiagram B
      ((connectedQuarticDiagramEquivVertexDiagram B).symm
        ⟨D.restrictComponent hB, D.restrictComponent_isConnected hB⟩)).1 =
      quarticDiagramEquivVertexDiagram B (d.restrictComponent hB')
    rw [Equiv.apply_symm_apply]
    exact (quarticDiagramEquivVertexDiagram_restrictComponent d hB' hB).symm
  exact {
    toFun := QuarticDiagram.componentDecompose
    invFun := E.symm
    left_inv := fun d => by rw [← hE, Equiv.symm_apply_apply]
    right_inv := fun x => by rw [← hE, Equiv.apply_symm_apply] }

/-- The statistics-independent connected-decomposition adapter for labelled quartic diagrams. -/
noncomputable def quarticDiagramConnectedDecomposition
    (Label : Type*) [Fintype Label] (N : ℕ) :
    Combinatorics.ConnectedDecomposition (Fin N) where
  Object S := QuarticDiagram Label N S
  ConnectedObject S := ConnectedQuarticDiagram Label N S
  fintypeObject _ := inferInstance
  fintypeConnectedObject _ := inferInstance
  decompose _ := QuarticDiagram.componentDecompositionEquiv

/-- Build a multiplicative weight on labelled quartic diagrams from an amplitude that factors over
connected components. This is the shared adapter used by statistics-specific quartic amplitudes. -/
noncomputable def QuarticDiagram.multiplicativeWeight
    [Fintype Label] {R : Type*} [CommSemiring R]
    (weight : ∀ {S : Finset (Fin N)}, QuarticDiagram Label N S → R)
    (hfactor : ∀ {S : Finset (Fin N)} (d : QuarticDiagram Label N S),
      weight d =
        ∏ B : d.vertexGraph.componentPartitionOn.parts,
          weight (d.restrictComponentConnected B.2).1) :
    Combinatorics.MultiplicativeWeight
      (quarticDiagramConnectedDecomposition Label N) R where
  objectWeight d := weight d
  connectedWeight d := weight d.1
  weight_decompose d := by
    change weight d =
      ∏ B : d.vertexGraph.componentPartitionOn.parts,
        weight (d.restrictComponentConnected B.2).1
    exact hfactor d

end Common
end SecondQuantization
