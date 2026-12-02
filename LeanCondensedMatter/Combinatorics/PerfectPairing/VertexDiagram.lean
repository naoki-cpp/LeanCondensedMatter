import LeanCondensedMatter.Combinatorics.PerfectPairing.VertexGraph
import LeanCondensedMatter.Combinatorics.PerfectPairing.Restriction

set_option linter.style.header false

/-!
# Labelled vertex diagrams with dependent leg types

The local leg type is determined by the vertex label. Pairing, connectivity and
restriction use no arity, ordering, particle statistics or operator algebra
assumptions. In particular, vertices with zero legs remain vertices of the graph.
-/

namespace Combinatorics

/-- A labelled finite vertex set equipped with a pairing of its dependent family
of legs. -/
structure VertexDiagram {α Label : Type*} (Leg : Label → Type*) (S : Finset α) where
  vertexLabel : ↥S → Label
  pairing : PairingOn (Σ v : ↥S, Leg (vertexLabel v))

namespace VertexDiagram

variable {α Label : Type*} {Leg : Label → Type*} {S : Finset α}

/-- Label functions and their dependent pairings are the entire diagram data. -/
def equivSigma : VertexDiagram Leg S ≃
    (Σ q : ↥S → Label, PairingOn (Σ v : ↥S, Leg (q v))) where
  toFun d := ⟨d.vertexLabel, d.pairing⟩
  invFun d := ⟨d.1, d.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Finite label and leg types give a finite family of diagrams. -/
noncomputable instance [Fintype Label] [∀ a, Fintype (Leg a)] :
    Fintype (VertexDiagram Leg S) := by
  classical
  exact Fintype.ofEquiv _ equivSigma.symm

/-- The incidence graph retains all vertices, independently of their arity. -/
noncomputable def vertexGraph (d : VertexDiagram Leg S) : SimpleGraph ↥S :=
  Pairing.vertexGraph d.pairing Sigma.fst

/-- A connected diagram has a nonempty, preconnected vertex graph. -/
def IsConnected (d : VertexDiagram Leg S) : Prop :=
  d.vertexGraph.Preconnected ∧ S.Nonempty

/-- Vertex-local commutative weight, independent of the leg types. -/
noncomputable def vertexWeight {M : Type*} [CommMonoid M]
    (d : VertexDiagram Leg S) (w : Label → M) : M :=
  ∏ v : ↥S, w (d.vertexLabel v)

variable [DecidableEq α]

/-- Every partner preserves the component of its incident vertex. -/
theorem componentBlock_partner (d : VertexDiagram Leg S)
    (p : Σ v : ↥S, Leg (d.vertexLabel v)) :
    d.vertexGraph.componentBlockOn p.1 =
      d.vertexGraph.componentBlockOn (d.pairing.partner p).1 :=
  Pairing.vertexGraph_componentBlockOn_partner d.pairing Sigma.fst p

/-- Include the legs above a subset of vertices into the ambient diagram. -/
private def includeLeg (d : VertexDiagram Leg S) {B : Finset α} (h : B ⊆ S) :
    (Σ v : ↥B, Leg (d.vertexLabel ⟨v.1, h v.2⟩)) →
      (Σ v : ↥S, Leg (d.vertexLabel v)) :=
  fun p => ⟨⟨p.1.1, h p.1.2⟩, p.2⟩

private theorem includeLeg_injective (d : VertexDiagram Leg S) {B : Finset α}
    (h : B ⊆ S) : Function.Injective (d.includeLeg h) := by
  rintro ⟨v, p⟩ ⟨w, q⟩ hp
  have hv : v = w := Subtype.ext (congrArg (fun x => x.1.1) hp)
  subst w
  exact congrArg (Sigma.mk v) (by
    simpa only [includeLeg, Sigma.mk.injEq, heq_eq_eq, true_and] using hp)

/-- Restrict a diagram to a component of its vertex graph. The restriction
uses the existing invariant-image pairing construction, not an arity-dependent
flattened leg count. -/
noncomputable def restrictComponent (d : VertexDiagram Leg S) {B : Finset α}
    (hB : B ∈ d.vertexGraph.componentPartitionOn.parts) : VertexDiagram Leg B where
  vertexLabel v := d.vertexLabel ⟨v.1, d.vertexGraph.componentPartitionOn.le hB v.2⟩
  pairing := d.pairing.restrictAlongInjection
    (d.includeLeg (d.vertexGraph.componentPartitionOn.le hB))
    (d.includeLeg_injective (d.vertexGraph.componentPartitionOn.le hB)) (by
      intro p
      let h := d.vertexGraph.componentPartitionOn.le hB
      let q := d.pairing.partner (d.includeLeg h p)
      have hp : (d.includeLeg h p).1.1 ∈ B := p.1.2
      have hpart := (d.vertexGraph.componentPartitionOn.part_eq_iff_mem hB).2 hp
      have heq := d.componentBlock_partner (d.includeLeg h p)
      have hq : q.1.1 ∈ B := (d.vertexGraph.componentPartitionOn.part_eq_iff_mem hB).1
        (heq.symm.trans hpart)
      refine ⟨⟨⟨q.1.1, hq⟩, ?_⟩, ?_⟩
      · exact q.2
      · rfl)

end VertexDiagram
end Combinatorics
