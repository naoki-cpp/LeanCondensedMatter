import LeanCondensedMatter.SecondQuantization.Common.Diagrammatics.Quartic.Factorization.ComponentEvaluation
import LeanCondensedMatter.SecondQuantization.Fermionic.Diagrammatics.Quartic.Wick.Amplitude

set_option linter.style.header false

/-!
# Component factorization of quartic Wick-diagram amplitudes

The statistics-independent component embeddings and pairing-evaluation factorization live in
`SecondQuantization.Common`. This module supplies locality of the time-labelled fermionic fields and continuity of the
contraction integrand to the Common integrated-amplitude factorization.
-/

namespace SecondQuantization
namespace Fermionic

variable {Mode : Type*} {N : ℕ}

/-- The time-labelled field of a component-embedded leg agrees with its local field. -/
private theorem quarticLegField_componentOrderedLeg {S : Finset (Fin N)} (d : QuarticWickDiagram Mode N S)
    (orders : d.vertexGraph.componentPartitionOn.PartOrders)
    (shuffle : d.vertexGraph.componentPartitionOn.PartShuffle)
    (τ : Fin S.card → ℝ) (B : d.vertexGraph.componentPartitionOn.parts)
    (p : Fin (2 * (2 * (B : Finset (Fin N)).card))) :
    quarticLegFieldForSequence (fun i => d.vertexLabel (d.vertexGraph.componentPartitionOn.assembleOrder orders shuffle i)) τ
        (Combinatorics.FiniteIndex.blockMap
          (by ring : 2 * (2 * B.1.card) = B.1.card * 4)
          (by ring : 2 * (2 * S.card) = S.card * 4)
          (fun i => shuffle.slotEquiv ⟨B, i⟩) p) =
      quarticLegFieldForSequence (fun i => (d.restrictComponent B.2).vertexLabel (orders B i))
        (shuffle.timeAssignment τ B) p := by
  unfold quarticLegFieldForSequence
  simp only [SecondQuantization.Common.orderedQuarticLegEquiv,
    Combinatorics.FiniteIndex.blockEquiv_blockMap,
    Combinatorics.FamilySlotShuffleTo.timeAssignment_apply]
  rw [d.restrictComponent_vertexLabel_assembleOrder orders shuffle B]

variable [LinearOrder Mode] [Fintype Mode]

/-! ## Component contraction integrand -/

/-- The Wick contraction integrand of an assembled vertex order is the product of the contraction
integrands of its connected components, evaluated on the corresponding restricted time
assignments. -/
theorem QuarticWickDiagram.contractionIntegrand_assembleVertexOrder_eq_prod_components
    (ε : Mode → ℝ) (β : ℝ) {S : Finset (Fin N)} (d : QuarticWickDiagram Mode N S)
    (orders : d.vertexGraph.componentPartitionOn.PartOrders)
    (shuffle : d.vertexGraph.componentPartitionOn.PartShuffle)
    (τ : Fin S.card → ℝ) :
    d.contractionIntegrand ε β (d.vertexGraph.componentPartitionOn.assembleOrder orders shuffle) τ =
      ∏ B : d.vertexGraph.componentPartitionOn.parts,
        QuarticWickDiagram.contractionIntegrand ε β
          (d.restrictComponent B.2) (orders B)
          (shuffle.timeAssignment τ B) := by
  classical
  simpa only [QuarticWickDiagram.contractionIntegrand, flatVertexLegPairingEvaluation] using
    d.pairingInOrder_evaluation_eq_prod_components Common.Statistics.fermion orders shuffle
      (flatVertexLegPairValue ε β (fun i => d.vertexLabel (d.vertexGraph.componentPartitionOn.assembleOrder orders shuffle i)) τ)
      (fun B => flatVertexLegPairValue ε β
        (fun i => (d.restrictComponent B.2).vertexLabel (orders B i))
        (shuffle.timeAssignment τ B))
      (fun B a b => by
        dsimp only
        unfold flatVertexLegPairValue
        rw [quarticLegField_componentOrderedLeg d orders shuffle τ B a,
          quarticLegField_componentOrderedLeg d orders shuffle τ B b])

/-! ## Wick amplitude factorization -/

/-- A quartic Wick-diagram amplitude is the product of the amplitudes of its connected components. -/
theorem quarticWickDiagramAmplitude_eq_prod_components
    (ε : Mode → ℝ) (β : ℝ) (g : QuarticVertexLabel Mode → ℂ)
    {S : Finset (Fin N)} (d : QuarticWickDiagram Mode N S) :
    quarticWickDiagramAmplitude ε β g d =
      ∏ B : d.vertexGraph.componentPartitionOn.parts,
        quarticWickDiagramAmplitude ε β g (d.restrictComponent B.2) := by
  exact Common.vertexDiagram_integratedAmplitude_eq_prod_components β g
    (fun {_} d order => QuarticWickDiagram.contractionIntegrand ε β d order) d
    (fun orders shuffle τ =>
      d.contractionIntegrand_assembleVertexOrder_eq_prod_components ε β orders shuffle τ)
    (fun B order => intervalIntegral.Continuous.measurableLocallyBounded
      (continuous_flatVertexLegPairingEvaluation ε β
        (fun i => (d.restrictComponent B.2).vertexLabel (order i))
        (Common.QuarticDiagram.pairingInOrder (d.restrictComponent B.2) order)))

/-- Empty-vertex normalization follows from the same component factorization. -/
@[simp]
theorem quarticWickDiagramAmplitude_empty (ε : Mode → ℝ) (β : ℝ) (g : QuarticVertexLabel Mode → ℂ)
    (d : QuarticWickDiagram Mode N (∅ : Finset (Fin N))) :
    quarticWickDiagramAmplitude ε β g d = 1 := by
  classical
  let π := d.vertexGraph.componentPartitionOn
  letI : IsEmpty (↥π.parts) := ⟨fun B => by
    obtain ⟨x, hx⟩ := π.nonempty_of_mem_parts B.2
    exact Finset.notMem_empty x (π.subset B.2 hx)⟩
  rw [quarticWickDiagramAmplitude_eq_prod_components]
  exact Finset.prod_of_isEmpty _

/-! ## Multiplicative weight for connected components -/

/-- The fermionic quartic Wick amplitude as a multiplicative weight on the shared connected
quartic-diagram decomposition. -/
noncomputable def quarticWickDiagramMultiplicativeWeight
    (ε : Mode → ℝ) (β : ℝ) (g : QuarticVertexLabel Mode → ℂ) :
    Combinatorics.MultiplicativeWeight
      (Combinatorics.VertexDiagram.connectedDecomposition (α := Fin N)
        (fun _ : QuarticVertexLabel Mode => Fin 4)) ℂ :=
  Combinatorics.VertexDiagram.multiplicativeWeight
    (α := Fin N) (Leg := fun _ : QuarticVertexLabel Mode => Fin 4)
    (fun d => quarticWickDiagramAmplitude ε β g d)
    (fun d => quarticWickDiagramAmplitude_eq_prod_components ε β g d)

end Fermionic
end SecondQuantization
