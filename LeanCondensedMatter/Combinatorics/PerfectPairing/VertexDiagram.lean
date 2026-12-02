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
  have hq : p = q := by
    simpa only [includeLeg, Sigma.mk.injEq, heq_eq_eq, true_and] using hp
  cases hq
  rfl

private theorem includeLeg_closed (d : VertexDiagram Leg S) {B : Finset α}
    (hB : B ∈ d.vertexGraph.componentPartitionOn.parts)
    (p : Σ v : ↥B, Leg (d.vertexLabel
      ⟨v.1, d.vertexGraph.componentPartitionOn.le hB v.2⟩)) :
    ∃ q, d.pairing.partner
      (d.includeLeg (d.vertexGraph.componentPartitionOn.le hB) p) =
        d.includeLeg (d.vertexGraph.componentPartitionOn.le hB) q := by
  let h := d.vertexGraph.componentPartitionOn.le hB
  let q := d.pairing.partner (d.includeLeg h p)
  have hp : (d.includeLeg h p).1.1 ∈ B := p.1.2
  have hpart := (d.vertexGraph.componentPartitionOn.part_eq_iff_mem hB).2 hp
  have heq := d.componentBlock_partner (d.includeLeg h p)
  have hq : q.1.1 ∈ B := (d.vertexGraph.componentPartitionOn.part_eq_iff_mem hB).1
    (heq.symm.trans hpart)
  exact ⟨⟨⟨q.1.1, hq⟩, q.2⟩, rfl⟩

/-- Restrict a diagram to a component of its vertex graph. The restriction
uses the existing invariant-image pairing construction, not an arity-dependent
flattened leg count. -/
noncomputable def restrictComponent (d : VertexDiagram Leg S) {B : Finset α}
    (hB : B ∈ d.vertexGraph.componentPartitionOn.parts) : VertexDiagram Leg B where
  vertexLabel v := d.vertexLabel ⟨v.1, d.vertexGraph.componentPartitionOn.le hB v.2⟩
  pairing := d.pairing.restrictAlongInjection
    (d.includeLeg (d.vertexGraph.componentPartitionOn.le hB))
    (d.includeLeg_injective (d.vertexGraph.componentPartitionOn.le hB))
    (d.includeLeg_closed hB)

private theorem restrictComponent_partner (d : VertexDiagram Leg S) {B : Finset α}
    (hB : B ∈ d.vertexGraph.componentPartitionOn.parts)
    (p : Σ v : ↥B, Leg ((d.restrictComponent hB).vertexLabel v)) :
    d.pairing.partner (d.includeLeg (d.vertexGraph.componentPartitionOn.le hB) p) =
      d.includeLeg (d.vertexGraph.componentPartitionOn.le hB)
        ((d.restrictComponent hB).pairing.partner p) :=
  d.pairing.restrictAlongInjection_partner _
    (d.includeLeg_injective (d.vertexGraph.componentPartitionOn.le hB))
    (d.includeLeg_closed hB) p

/-- Restriction to a component preserves and reflects adjacency under
the inclusion of its vertices. -/
theorem restrictComponent_adj_iff (d : VertexDiagram Leg S) {B : Finset α}
    (hB : B ∈ d.vertexGraph.componentPartitionOn.parts) (u v : ↥B) :
    (d.restrictComponent hB).vertexGraph.Adj u v ↔
      d.vertexGraph.Adj
        ⟨u.1, d.vertexGraph.componentPartitionOn.le hB u.2⟩
        ⟨v.1, d.vertexGraph.componentPartitionOn.le hB v.2⟩ := by
  let h := d.vertexGraph.componentPartitionOn.le hB
  let f : ↥B → ↥S := fun x => ⟨x.1, h x.2⟩
  have hf : Function.Injective f := fun _ _ he => Subtype.ext (congrArg Subtype.val he)
  change (d.restrictComponent hB).vertexGraph.Adj u v ↔ d.vertexGraph.Adj (f u) (f v)
  constructor
  · rintro ⟨hne, p, hp, hq⟩
    refine ⟨fun he => hne (hf he), d.includeLeg h p, congrArg f hp, ?_⟩
    rw [d.restrictComponent_partner hB]
    exact congrArg f hq
  · rintro ⟨hne, p, hp, hq⟩
    have hpB : p.1.1 ∈ B := by
      rw [hp]
      exact u.2
    let q : Σ x : ↥B, Leg ((d.restrictComponent hB).vertexLabel x) :=
      ⟨⟨p.1.1, hpB⟩, p.2⟩
    have he : d.includeLeg h q = p := by cases p; rfl
    refine ⟨fun huv => hne (congrArg f huv), q, ?_, ?_⟩
    · apply hf
      exact (congrArg Sigma.fst he).trans hp
    · apply hf
      change (d.includeLeg h ((d.restrictComponent hB).pairing.partner q)).1 = f v
      rw [← d.restrictComponent_partner hB, he]
      exact hq

/-- Restriction to a connected-component block is connected. This applies
also to an isolated zero-leg vertex. -/
theorem restrictComponent_isConnected (d : VertexDiagram Leg S) {B : Finset α}
    (hB : B ∈ d.vertexGraph.componentPartitionOn.parts) :
    (d.restrictComponent hB).IsConnected := by
  let h := d.vertexGraph.componentPartitionOn.le hB
  let f : ↥B → ↥S := fun x => ⟨x.1, h x.2⟩
  have hf : Function.Injective f := fun _ _ he => Subtype.ext (congrArg Subtype.val he)
  have hpart (u : ↥B) : d.vertexGraph.componentBlockOn (f u) = B :=
    (d.vertexGraph.componentPartitionOn.part_eq_iff_mem hB).2 u.2
  refine ⟨fun u v => ?_, d.vertexGraph.componentPartitionOn.nonempty_of_mem_parts hB⟩
  apply SimpleGraph.reachable_of_closed_image f hf
    (fun a b ha => (d.restrictComponent_adj_iff hB a b).2 ha)
  · intro a z haz
    have hz : d.vertexGraph.componentBlockOn z = B :=
      (d.vertexGraph.componentBlockOn_eq_of_reachable haz.reachable).symm.trans (hpart a)
    have hzB := (d.vertexGraph.componentPartitionOn.part_eq_iff_mem hB).1 hz
    exact ⟨⟨z.1, hzB⟩, rfl⟩
  · have hm : (f u).1 ∈ d.vertexGraph.componentBlockOn (f v) := by
      rw [hpart v]
      exact u.2
    obtain ⟨_, hr⟩ := (d.vertexGraph.mem_componentBlockOn (f v)).1 hm
    exact hr

end VertexDiagram
end Combinatorics
