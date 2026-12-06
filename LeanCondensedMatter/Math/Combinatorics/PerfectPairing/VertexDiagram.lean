import LeanCondensedMatter.Math.Combinatorics.PerfectPairing.VertexGraph
import LeanCondensedMatter.Math.Combinatorics.PerfectPairing.Restriction
import LeanCondensedMatter.Math.Combinatorics.Cumulant.ConnectedDecomposition
import LeanCondensedMatter.Math.Combinatorics.Shuffle.FinpartitionOrderShuffle
import LeanCondensedMatter.Math.Combinatorics.PerfectPairing.ComponentDecomposition
import LeanCondensedMatter.Math.Combinatorics.PerfectPairing.ComponentCrossing
import LeanCondensedMatter.Math.Combinatorics.SetPartition.FinpartitionProduct
import Mathlib.Order.Sigma
import LeanCondensedMatter.Math.Combinatorics.FiniteIndex.Block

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
  /-- The label of each vertex, determining its local leg type. -/
  vertexLabel : ↥S → Label
  /-- The perfect pairing of all legs in the dependent vertex family. -/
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

/-- Identify lexicographically ordered legs with their original incident vertices. -/
def orderedLegEquiv (q : ↥S → Label) {k : ℕ} (order : Fin k ≃ ↥S) :
    Lex (Σ i : Fin k, Leg (q (order i))) ≃ (Σ v : ↥S, Leg (q v)) :=
  ofLex.trans (Equiv.sigmaCongrLeft (β := fun v => Leg (q v)) order)

/-- Ordered vertex labels with a pairing on their dependent lexicographic legs. -/
abbrev OrderedData (Leg : Label → Type*) (k : ℕ) :=
  Σ q : Fin k → Label, PairingOn (Lex (Σ i : Fin k, Leg (q i)))

/-- Reindex a diagram by an arbitrary vertex order. The ordered pairing uses the
lexicographic dependent sum of the local leg types, so vertices may have
different arities (including zero). With linear orders on the local leg types,
Mathlib supplies the linear order on the resulting positions. -/
def orderedDataEquiv {k : ℕ} (order : Fin k ≃ ↥S) :
    VertexDiagram Leg S ≃
      OrderedData Leg k :=
  equivSigma.trans
    (Equiv.sigmaCongr (Equiv.arrowCongr order.symm (Equiv.refl Label)) fun q =>
      PairingOn.transportEquiv (orderedLegEquiv (Leg := Leg) q order))

/-- Ordered labels and a flat pairing for vertices of fixed even local width. -/
abbrev FlatOrderedData (r : ℕ) (Label : Type*) (k : ℕ) :=
  (Fin k → Label) × Pairing (r * k)

/-- Flatten incident-vertex legs using the chosen enumeration of the finite set. -/
noncomputable def flatPairing (r : ℕ)
    (d : VertexDiagram (fun _ : Label => Fin (2 * r)) S) : Pairing (r * S.card) :=
  d.pairing.transport ((FiniteIndex.evenBlockFinsetEquiv r S).trans
    (Equiv.sigmaEquivProd ↥S (Fin (2 * r))).symm)

/-- The dependent ordered coordinates reduce to a product of labels and flat pairings
when the local leg type is constant. -/
def flatOrderedDataEquiv (r : ℕ) (k : ℕ) :
    (Σ _q : Fin k → Label, PairingOn (Lex (Σ _ : Fin k, Fin (2 * r)))) ≃
      FlatOrderedData r Label k :=
  (Equiv.sigmaEquivProd (Fin k → Label)
    (PairingOn (Lex (Σ _ : Fin k, Fin (2 * r))))).trans
    (Equiv.prodCongr (Equiv.refl _)
      (PairingOn.transportEquiv
        ((FiniteIndex.evenBlockEquiv r k).trans
          ((Equiv.sigmaEquivProd (Fin k) (Fin (2 * r))).symm.trans toLex))))

/-- Flatten the general ordered data for a constant even local leg type. -/
noncomputable def orderedFlatDataEquiv (r : ℕ) {k : ℕ}
    (order : Fin k ≃ ↥S) :
    VertexDiagram (fun _ : Label => Fin (2 * r)) S ≃ FlatOrderedData r Label k :=
  (orderedDataEquiv order).trans (flatOrderedDataEquiv r k)

/-- The flat pairing in the specified vertex order. -/
noncomputable def pairingInOrder (r : ℕ) {k : ℕ}
    (d : VertexDiagram (fun _ : Label => Fin (2 * r)) S) (order : Fin k ≃ ↥S) :
    Pairing (r * k) :=
  (orderedFlatDataEquiv r order d).2

/-- Changing the block enumeration transports the flat pairing to the ordered pairing. -/
theorem flatPairing_transport_eq_pairingInOrder (r : ℕ) {k : ℕ}
    (d : VertexDiagram (fun _ : Label => Fin (2 * r)) S) (order : Fin k ≃ ↥S) :
    (d.flatPairing r).transport (FiniteIndex.evenBlockReindex r S order) =
      d.pairingInOrder r order := by
  change (d.flatPairing r).transport (FiniteIndex.evenBlockReindex r S order) =
    (d.pairing.transport (orderedLegEquiv (Leg := fun _ : Label => Fin (2 * r))
      d.vertexLabel order)).transport
      ((FiniteIndex.evenBlockEquiv r k).trans
        ((Equiv.sigmaEquivProd (Fin k) (Fin (2 * r))).symm.trans toLex))
  rw [flatPairing, PairingOn.transport_trans, PairingOn.transport_trans]
  apply congrArg d.pairing.transport
  apply Equiv.ext
  intro p
  simp [FiniteIndex.evenBlockReindex, orderedLegEquiv]

/-- Finite label and leg types give a finite family of diagrams. -/
noncomputable instance [Fintype Label] [∀ a, Fintype (Leg a)] :
    Fintype (VertexDiagram Leg S) := by
  classical
  exact Fintype.ofEquiv _ equivSigma.symm

/-- The incidence graph retains all vertices, independently of their arity. -/
noncomputable def vertexGraph (d : VertexDiagram Leg S) : SimpleGraph ↥S :=
  PairingOn.vertexGraph d.pairing Sigma.fst

/-- A connected diagram has a nonempty, preconnected vertex graph. -/
def IsConnected (d : VertexDiagram Leg S) : Prop :=
  d.vertexGraph.Preconnected ∧ S.Nonempty

/-- Connected labelled diagrams form a finite type for any finite local leg family. -/
noncomputable instance [Fintype Label] [∀ a, Fintype (Leg a)] :
    Fintype {d : VertexDiagram Leg S // d.IsConnected} :=
  Fintype.ofFinite _

/-- Vertex-local commutative weight, independent of the leg types. -/
noncomputable def vertexWeight {M : Type*} [CommMonoid M]
    (d : VertexDiagram Leg S) (w : Label → M) : M :=
  ∏ v : ↥S, w (d.vertexLabel v)

/-- Reindex the vertex weight along any enumeration of the vertices. -/
theorem vertexWeight_eq_prod_vertexLabel_order {M : Type*} [CommMonoid M] {k : ℕ}
    (d : VertexDiagram Leg S) (w : Label → M) (order : Fin k ≃ ↥S) :
    d.vertexWeight w = ∏ i : Fin k, w (d.vertexLabel (order i)) :=
  (Equiv.prod_comp order (fun v => w (d.vertexLabel v))).symm

variable [DecidableEq α]

/-- Every partner preserves the component of its incident vertex. -/
theorem componentBlock_partner (d : VertexDiagram Leg S)
    (p : Σ v : ↥S, Leg (d.vertexLabel v)) :
    d.vertexGraph.componentBlockOn p.1 =
      d.vertexGraph.componentBlockOn (d.pairing.partner p).1 :=
  PairingOn.vertexGraph_componentBlockOn_partner d.pairing Sigma.fst p

/-- Include the legs above a subset of vertices into the ambient diagram. -/
def includeLeg (d : VertexDiagram Leg S) {B : Finset α} (h : B ⊆ S) :
    (Σ v : ↥B, Leg (d.vertexLabel ⟨v.1, h v.2⟩)) →
      (Σ v : ↥S, Leg (d.vertexLabel v)) :=
  fun p => ⟨⟨p.1.1, h p.1.2⟩, p.2⟩

omit [DecidableEq α] in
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

/-- A constant factor per vertex and the vertex-local weights multiply over components. -/
theorem pow_card_mul_vertexWeight_eq_prod_components {M : Type*} [CommMonoid M]
    (d : VertexDiagram Leg S) (c : M) (w : Label → M) :
    c ^ S.card * d.vertexWeight w =
      ∏ B : d.vertexGraph.componentPartitionOn.parts,
        (c ^ (B : Finset α).card * (d.restrictComponent B.2).vertexWeight w) := by
  classical
  have hweight : d.vertexWeight w =
      ∏ B : d.vertexGraph.componentPartitionOn.parts,
        (d.restrictComponent B.2).vertexWeight w := by
    have hlabel (B : d.vertexGraph.componentPartitionOn.parts) (v : ↥(B : Finset α)) :
        (d.restrictComponent B.2).vertexLabel v =
          d.vertexLabel (d.vertexGraph.componentPartitionOn.equivSigmaParts.symm ⟨B, v⟩) :=
      rfl
    simpa only [vertexWeight, hlabel, Fintype.prod_sigma] using
      (Equiv.prod_comp d.vertexGraph.componentPartitionOn.equivSigmaParts.symm
        (fun v => w (d.vertexLabel v))).symm
  rw [Finpartition.pow_card_eq_prod_parts d.vertexGraph.componentPartitionOn c,
    hweight, Finset.prod_mul_distrib]

theorem restrictComponent_partner (d : VertexDiagram Leg S) {B : Finset α}
    (hB : B ∈ d.vertexGraph.componentPartitionOn.parts)
    (p : Σ v : ↥B, Leg ((d.restrictComponent hB).vertexLabel v)) :
    d.pairing.partner (d.includeLeg (d.vertexGraph.componentPartitionOn.le hB) p) =
      d.includeLeg (d.vertexGraph.componentPartitionOn.le hB)
        ((d.restrictComponent hB).pairing.partner p) :=
  d.pairing.restrictAlongInjection_partner _
    (d.includeLeg_injective (d.vertexGraph.componentPartitionOn.le hB))
    (d.includeLeg_closed hB) p

/-- Restriction and slot assembly identify the same vertex label. -/
theorem restrictComponent_vertexLabel_assembleOrder (d : VertexDiagram Leg S)
    (orders : d.vertexGraph.componentPartitionOn.PartOrders)
    (shuffle : d.vertexGraph.componentPartitionOn.PartShuffle)
    (B : d.vertexGraph.componentPartitionOn.parts) (i : Fin (B : Finset α).card) :
    (d.restrictComponent B.2).vertexLabel (orders B i) =
      d.vertexLabel (d.vertexGraph.componentPartitionOn.assembleOrder orders shuffle
        (shuffle.slotEquiv ⟨B, i⟩)) := by
  rw [Finpartition.assembleOrder_apply_slot]
  rfl

/-- Reindex the ordered legs of all connected components into the assembled
global order, retaining the dependent local leg type at every vertex. -/
noncomputable def componentOrderedLegEquiv (d : VertexDiagram Leg S)
    (orders : d.vertexGraph.componentPartitionOn.PartOrders)
    (shuffle : d.vertexGraph.componentPartitionOn.PartShuffle) :
    (Σ B : d.vertexGraph.componentPartitionOn.parts,
      Lex (Σ i : Fin (B : Finset α).card,
        Leg ((d.restrictComponent B.2).vertexLabel (orders B i)))) ≃
      Lex (Σ i : Fin S.card,
        Leg (d.vertexLabel (d.vertexGraph.componentPartitionOn.assembleOrder orders shuffle i))) :=
  shuffle.legEquiv (fun B i => Equiv.cast
    (congrArg Leg (d.restrictComponent_vertexLabel_assembleOrder orders shuffle B i)))

theorem componentOrderedLegEquiv_strictMono [∀ a, LinearOrder (Leg a)]
    (d : VertexDiagram Leg S)
    (orders : d.vertexGraph.componentPartitionOn.PartOrders)
    (shuffle : d.vertexGraph.componentPartitionOn.PartShuffle)
    (B : d.vertexGraph.componentPartitionOn.parts) :
    StrictMono (fun p : Lex (Σ i : Fin (B : Finset α).card,
      Leg ((d.restrictComponent B.2).vertexLabel (orders B i))) =>
        d.componentOrderedLegEquiv orders shuffle ⟨B, p⟩) := by
  apply shuffle.legEquiv_strictMono
  have hcast : ∀ {a b : Label} (h : a = b),
      StrictMono (Equiv.cast (congrArg Leg h)) := by
    intro a b h
    subst b
    exact fun _ _ h => h
  exact fun C i => hcast (d.restrictComponent_vertexLabel_assembleOrder orders shuffle C i)

/-- The ordered leg equivalence agrees with component inclusion in the original
vertex coordinates. -/
theorem orderedLegEquiv_componentOrderedLegEquiv (d : VertexDiagram Leg S)
    (orders : d.vertexGraph.componentPartitionOn.PartOrders)
    (shuffle : d.vertexGraph.componentPartitionOn.PartShuffle)
    (B : d.vertexGraph.componentPartitionOn.parts)
    (p : Lex (Σ i : Fin (B : Finset α).card,
      Leg ((d.restrictComponent B.2).vertexLabel (orders B i)))) :
    orderedLegEquiv (Leg := Leg) d.vertexLabel
        (d.vertexGraph.componentPartitionOn.assembleOrder orders shuffle)
        (d.componentOrderedLegEquiv orders shuffle ⟨B, p⟩) =
      d.includeLeg (d.vertexGraph.componentPartitionOn.le B.2)
        (orderedLegEquiv (Leg := Leg) (d.restrictComponent B.2).vertexLabel (orders B) p) := by
  obtain ⟨i, l⟩ := p
  apply Sigma.ext
  · exact Finpartition.assembleOrder_apply_slot _ orders shuffle B i
  · exact cast_heq _ _

/-- Local and global ordered pairing partners intertwine under the dependent
leg equivalence. -/
theorem orderedDataEquiv_partner_componentOrderedLegEquiv (d : VertexDiagram Leg S)
    (orders : d.vertexGraph.componentPartitionOn.PartOrders)
    (shuffle : d.vertexGraph.componentPartitionOn.PartShuffle)
    (B : d.vertexGraph.componentPartitionOn.parts)
    (p : Lex (Σ i : Fin (B : Finset α).card,
      Leg ((d.restrictComponent B.2).vertexLabel (orders B i)))) :
    ((orderedDataEquiv (d.vertexGraph.componentPartitionOn.assembleOrder orders shuffle)) d).2.partner
        (d.componentOrderedLegEquiv orders shuffle ⟨B, p⟩) =
      d.componentOrderedLegEquiv orders shuffle
        ⟨B, ((orderedDataEquiv (orders B)) (d.restrictComponent B.2)).2.partner p⟩ := by
  let eG := orderedLegEquiv (Leg := Leg) d.vertexLabel
    (d.vertexGraph.componentPartitionOn.assembleOrder orders shuffle)
  let eB := orderedLegEquiv (Leg := Leg) (d.restrictComponent B.2).vertexLabel (orders B)
  change (d.pairing.transport eG).partner (d.componentOrderedLegEquiv orders shuffle ⟨B, p⟩) =
    d.componentOrderedLegEquiv orders shuffle ⟨B, ((d.restrictComponent B.2).pairing.transport eB).partner p⟩
  apply eG.injective
  simp only [PairingOn.transport_partner, Equiv.apply_symm_apply]
  change d.pairing.partner (orderedLegEquiv (Leg := Leg) d.vertexLabel
      (d.vertexGraph.componentPartitionOn.assembleOrder orders shuffle)
      (d.componentOrderedLegEquiv orders shuffle ⟨B, p⟩)) =
    orderedLegEquiv (Leg := Leg) d.vertexLabel
      (d.vertexGraph.componentPartitionOn.assembleOrder orders shuffle)
      (d.componentOrderedLegEquiv orders shuffle ⟨B, eB.symm ((d.restrictComponent B.2).pairing.partner (eB p))⟩)
  rw [d.orderedLegEquiv_componentOrderedLegEquiv, d.orderedLegEquiv_componentOrderedLegEquiv]
  change d.pairing.partner (d.includeLeg (d.vertexGraph.componentPartitionOn.le B.2) (eB p)) =
    d.includeLeg (d.vertexGraph.componentPartitionOn.le B.2)
      (eB (eB.symm ((d.restrictComponent B.2).pairing.partner (eB p))))
  rw [Equiv.apply_symm_apply]
  exact d.restrictComponent_partner B.2 (eB p)

/-- Decompose normalized ordered pairs into the corresponding component-local pairs. -/
noncomputable def componentOrderedPairEquiv [∀ a, Fintype (Leg a)]
    [∀ a, LinearOrder (Leg a)] (d : VertexDiagram Leg S)
    (orders : d.vertexGraph.componentPartitionOn.PartOrders)
    (shuffle : d.vertexGraph.componentPartitionOn.PartShuffle) :
    (Σ B : d.vertexGraph.componentPartitionOn.parts,
      ((orderedDataEquiv (orders B)) (d.restrictComponent B.2)).2.NormalizedPair) ≃
      ((orderedDataEquiv (d.vertexGraph.componentPartitionOn.assembleOrder orders shuffle)) d).2.NormalizedPair :=
  ((orderedDataEquiv (d.vertexGraph.componentPartitionOn.assembleOrder orders shuffle)) d).2.normalizedPairSigmaEquiv
    (fun B => ((orderedDataEquiv (orders B)) (d.restrictComponent B.2)).2)
    (d.componentOrderedLegEquiv orders shuffle)
    (d.orderedDataEquiv_partner_componentOrderedLegEquiv orders shuffle)

/-- The component-pair equivalence preserves ordered endpoints. -/
theorem componentOrderedPairEquiv_apply [∀ a, Fintype (Leg a)]
    [∀ a, LinearOrder (Leg a)] (d : VertexDiagram Leg S)
    (orders : d.vertexGraph.componentPartitionOn.PartOrders)
    (shuffle : d.vertexGraph.componentPartitionOn.PartShuffle)
    (B : d.vertexGraph.componentPartitionOn.parts)
    (pr : ((orderedDataEquiv (orders B)) (d.restrictComponent B.2)).2.NormalizedPair) :
    (d.componentOrderedPairEquiv orders shuffle ⟨B, pr⟩).1 =
      (d.componentOrderedLegEquiv orders shuffle ⟨B, pr.1.1⟩,
        d.componentOrderedLegEquiv orders shuffle ⟨B, pr.1.2⟩) :=
  PairingOn.normalizedPairSigmaEquiv_apply_of_strictMono _ _
    (d.componentOrderedLegEquiv orders shuffle)
    (d.orderedDataEquiv_partner_componentOrderedLegEquiv orders shuffle)
    (d.componentOrderedLegEquiv_strictMono orders shuffle) B pr

/-- Across distinct components, the order of legs is determined by the shuffled vertex slots. -/
private theorem componentOrderedLegEquiv_lt_iff_slot_lt_of_ne
    [∀ a, LinearOrder (Leg a)] (d : VertexDiagram Leg S)
    (orders : d.vertexGraph.componentPartitionOn.PartOrders)
    (shuffle : d.vertexGraph.componentPartitionOn.PartShuffle)
    (B C : d.vertexGraph.componentPartitionOn.parts) (hBC : B ≠ C)
    (p : Lex (Σ i : Fin (B : Finset α).card,
      Leg ((d.restrictComponent B.2).vertexLabel (orders B i))))
    (q : Lex (Σ i : Fin (C : Finset α).card,
      Leg ((d.restrictComponent C.2).vertexLabel (orders C i)))) :
    d.componentOrderedLegEquiv orders shuffle ⟨B, p⟩ <
        d.componentOrderedLegEquiv orders shuffle ⟨C, q⟩ ↔
      shuffle.slotEquiv ⟨B, (ofLex p).1⟩ < shuffle.slotEquiv ⟨C, (ofLex q).1⟩ := by
  have hne : shuffle.slotEquiv ⟨B, (ofLex p).1⟩ ≠
      shuffle.slotEquiv ⟨C, (ofLex q).1⟩ :=
    fun h => hBC (congrArg Sigma.fst (shuffle.slotEquiv.injective h))
  rw [Sigma.Lex.lt_def]
  change (shuffle.slotEquiv ⟨B, (ofLex p).1⟩ <
      shuffle.slotEquiv ⟨C, (ofLex q).1⟩ ∨
    ∃ h : shuffle.slotEquiv ⟨B, (ofLex p).1⟩ =
      shuffle.slotEquiv ⟨C, (ofLex q).1⟩, _) ↔ _
  simp [hne]

/-- Every even local leg fiber contributes zero inter-component crossing parity.
The global ordered pairing therefore has the parity of its component pairings. -/
theorem orderedData_crossingCount_mod_two_eq_sum_components
    [∀ a, Fintype (Leg a)] [∀ a, LinearOrder (Leg a)]
    (d : VertexDiagram Leg S)
    (orders : d.vertexGraph.componentPartitionOn.PartOrders)
    (shuffle : d.vertexGraph.componentPartitionOn.PartShuffle)
    (heven : ∀ a, 2 ∣ Fintype.card (Leg a)) :
    ((orderedDataEquiv (d.vertexGraph.componentPartitionOn.assembleOrder orders shuffle)) d).2.crossingCount % 2 =
      (∑ B : d.vertexGraph.componentPartitionOn.parts,
        ((orderedDataEquiv (orders B)) (d.restrictComponent B.2)).2.crossingCount) % 2 := by
  classical
  refine PairingOn.crossingCount_mod_two_eq_sum_localCrossingCount_of_even_fiber
    (α := Lex (Σ i : Fin S.card,
      Leg (d.vertexLabel (d.vertexGraph.componentPartitionOn.assembleOrder orders shuffle i))))
    (ι := ↥d.vertexGraph.componentPartitionOn.parts)
    (V := fun B => Fin B.1.card)
    (L := fun B i => Leg ((d.restrictComponent B.2).vertexLabel (orders B i)))
    (δ := fun B => Lex (Σ i : Fin B.1.card,
      Leg ((d.restrictComponent B.2).vertexLabel (orders B i))))
    ((orderedDataEquiv (d.vertexGraph.componentPartitionOn.assembleOrder orders shuffle)) d).2
    (fun B => ((orderedDataEquiv (orders B)) (d.restrictComponent B.2)).2)
    (d.componentOrderedPairEquiv orders shuffle)
    (fun B p => d.componentOrderedLegEquiv orders shuffle ⟨B, p⟩)
    (d.componentOrderedLegEquiv_strictMono orders shuffle)
    (d.componentOrderedPairEquiv_apply orders shuffle)
    (fun B => ofLex) ?_
    (fun B i => heven ((d.restrictComponent B.2).vertexLabel (orders B i)))
  intro B C hBC p q r hqr
  rw [d.componentOrderedLegEquiv_lt_iff_slot_lt_of_ne orders shuffle C B hBC.symm q p,
    d.componentOrderedLegEquiv_lt_iff_slot_lt_of_ne orders shuffle C B hBC.symm r p, hqr]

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
  have hf : Function.Injective f := fun _ _ he => Subtype.ext (congrArg (fun x : ↥S => x.1) he)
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
  have hf : Function.Injective f := fun _ _ he => Subtype.ext (congrArg (fun x : ↥S => x.1) he)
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

/-- The legs of the reassembled label function are the dependent disjoint union
of the component legs. No uniform local arity is needed. -/
private noncomputable def assemblyLegEquiv (π : Finpartition S)
    (F : ∀ B : π.parts, VertexDiagram Leg (B : Finset α)) :
    (Σ v : ↥S, Leg ((F (π.equivSigmaParts v).1).vertexLabel (π.equivSigmaParts v).2)) ≃
      (Σ B : π.parts, Σ v : ↥(B : Finset α), Leg ((F B).vertexLabel v)) :=
  (Equiv.sigmaCongrLeft (β := fun x : Σ B : π.parts, ↥(B : Finset α) =>
    Leg ((F x.1).vertexLabel x.2)) π.equivSigmaParts).trans (Equiv.sigmaAssoc (fun (B : π.parts) (v : ↥(B : Finset α)) => Leg ((F B).vertexLabel v)))

/-- Assemble independent diagrams on the parts of a vertex partition. -/
noncomputable def reassemble (π : Finpartition S)
    (F : ∀ B : π.parts, VertexDiagram Leg (B : Finset α)) : VertexDiagram Leg S where
  vertexLabel v := (F (π.equivSigmaParts v).1).vertexLabel (π.equivSigmaParts v).2
  pairing := (PairingOn.sigmaCongrRight fun B => (F B).pairing).transport
    (assemblyLegEquiv π F)

private theorem assemblyLegEquiv_fst (π : Finpartition S)
    (F : ∀ B : π.parts, VertexDiagram Leg (B : Finset α))
    (p : Σ v : ↥S, Leg ((reassemble π F).vertexLabel v)) :
    (assemblyLegEquiv π F p).1 = (π.equivSigmaParts p.1).1 := rfl

private theorem assemblyLegEquiv_symm_vertex (π : Finpartition S)
    (F : ∀ B : π.parts, VertexDiagram Leg (B : Finset α))
    (B : π.parts) (p : Σ v : ↥(B : Finset α), Leg ((F B).vertexLabel v)) :
    ((assemblyLegEquiv π F).symm ⟨B, p⟩).1 = π.equivSigmaParts.symm ⟨B, p.1⟩ := rfl

/-- The inclusion of each block into the reassembled diagram preserves adjacency. -/
noncomputable def reassembleComponentHom (π : Finpartition S)
    (F : ∀ B : π.parts, VertexDiagram Leg (B : Finset α)) (B : π.parts) :
    (F B).vertexGraph →g (reassemble π F).vertexGraph where
  toFun v := π.equivSigmaParts.symm ⟨B, v⟩
  map_rel' := by
    intro u v hu
    obtain ⟨hne, p, hp, hq⟩ := hu
    let e := assemblyLegEquiv π F
    refine ⟨fun he => hne (by
      have hh := π.equivSigmaParts.symm.injective he
      simpa only [Sigma.mk.injEq, heq_eq_eq, true_and] using hh),
      e.symm ⟨B, p⟩, ?_, ?_⟩
    · rw [assemblyLegEquiv_symm_vertex, hp]
    · change (((PairingOn.sigmaCongrRight fun C => (F C).pairing).transport e).partner
          (e.symm ⟨B, p⟩)).1 = _
      rw [PairingOn.transport_partner, Equiv.apply_symm_apply,
        PairingOn.sigmaCongrRight_partner]
      rw [assemblyLegEquiv_symm_vertex, hq]

/-- If every input block is connected, reassembly recovers precisely the
original vertex partition. -/
theorem componentPartition_reassemble (π : Finpartition S)
    (F : ∀ B : π.parts, VertexDiagram Leg (B : Finset α))
    (hF : ∀ B, (F B).IsConnected) :
    (reassemble π F).vertexGraph.componentPartitionOn = π := by
  let G := (reassemble π F).vertexGraph
  have hadj (u v : ↥S) (hu : G.Adj u v) :
      (π.equivSigmaParts u).1 = (π.equivSigmaParts v).1 := by
    obtain ⟨_, p, hp, hq⟩ := hu
    rw [← hp, ← hq, ← assemblyLegEquiv_fst π F, ← assemblyLegEquiv_fst π F]
    exact (PairingOn.sigmaCongrRight_transport_partner_fst
      (fun B => (F B).pairing) (assemblyLegEquiv π F) p).symm
  have hreach (u v : ↥S) :
      G.Reachable u v ↔ (π.equivSigmaParts u).1 = (π.equivSigmaParts v).1 :=
    G.reachable_iff_same_fiber π.equivSigmaParts hadj
      (fun B u v => ((hF B).1 u v).map (reassembleComponentHom π F B)) u v
  exact G.componentPartitionOn_eq_of_reachable_iff_same_part π hreach

/-- Equality of label functions induces the canonical identification of legs. -/
private def labelLegEquiv {d e : VertexDiagram Leg S}
    (h : d.vertexLabel = e.vertexLabel) :
    (Σ v : ↥S, Leg (d.vertexLabel v)) ≃ (Σ v : ↥S, Leg (e.vertexLabel v)) :=
  Equiv.sigmaCongrRight fun v => Equiv.cast (congrArg Leg (congrFun h v))

omit [DecidableEq α] in
private theorem labelLegEquiv_snd {d e : VertexDiagram Leg S}
    (h : d.vertexLabel = e.vertexLabel) (p : Σ v : ↥S, Leg (d.vertexLabel v)) :
    HEq (labelLegEquiv h p).2 p.2 := by
  change HEq (cast (congrArg Leg (congrFun h p.1)) p.2) p.2
  exact cast_heq _ _

omit [DecidableEq α] in
private theorem eq_of_label_partner {d e : VertexDiagram Leg S}
    (h : d.vertexLabel = e.vertexLabel)
    (hp : ∀ p, labelLegEquiv h (d.pairing.partner p) =
      e.pairing.partner (labelLegEquiv h p)) : d = e := by
  cases d with
  | mk q P =>
    cases e with
    | mk r Q =>
      change q = r at h
      subst r
      have heq : P = Q := by
        apply PairingOn.ext
        apply Equiv.ext
        intro p
        simpa [labelLegEquiv, Equiv.cast] using hp p
      cases heq
      rfl

private theorem assemblyLegEquiv_symm_snd (π : Finpartition S)
    (F : ∀ B : π.parts, VertexDiagram Leg (B : Finset α))
    (B : π.parts) (p : Σ v : ↥(B : Finset α), Leg ((F B).vertexLabel v)) :
    HEq ((assemblyLegEquiv π F).symm ⟨B, p⟩).2 p.2 := by
  change HEq (Eq.recOn (motive := fun x _ => Leg ((F x.1).vertexLabel x.2))
    (π.equivSigmaParts.apply_symm_apply ⟨B, p.1⟩).symm p.2) p.2
  exact eqRec_heq (φ := fun x : Σ C : π.parts, ↥(C : Finset α) =>
    Leg ((F x.1).vertexLabel x.2))
    (π.equivSigmaParts.apply_symm_apply ⟨B, p.1⟩).symm p.2

private theorem reassemble_partner (π : Finpartition S)
    (F : ∀ B : π.parts, VertexDiagram Leg (B : Finset α))
    (B : π.parts) (p : Σ v : ↥(B : Finset α), Leg ((F B).vertexLabel v)) :
    (reassemble π F).pairing.partner ((assemblyLegEquiv π F).symm ⟨B, p⟩) =
      (assemblyLegEquiv π F).symm ⟨B, (F B).pairing.partner p⟩ := by
  change ((PairingOn.sigmaCongrRight fun C => (F C).pairing).transport
    (assemblyLegEquiv π F)).partner ((assemblyLegEquiv π F).symm ⟨B, p⟩) = _
  rw [PairingOn.transport_partner, Equiv.apply_symm_apply, PairingOn.sigmaCongrRight_partner]

/-- Reassembly of a diagram's own component restrictions recovers the diagram. -/
theorem reassemble_componentPartition (d : VertexDiagram Leg S) :
    reassemble d.vertexGraph.componentPartitionOn
      (fun B => d.restrictComponent B.2) = d := by
  let π := d.vertexGraph.componentPartitionOn
  let F : ∀ B : π.parts, VertexDiagram Leg (B : Finset α) :=
    fun B => d.restrictComponent B.2
  let e := assemblyLegEquiv π F
  have hlabel : (reassemble π F).vertexLabel = d.vertexLabel := by
    funext v
    rfl
  have hleg (B : π.parts) (p : Σ v : ↥(B : Finset α), Leg ((F B).vertexLabel v)) :
      labelLegEquiv hlabel (e.symm ⟨B, p⟩) =
        d.includeLeg (π.le B.2) p := by
    apply Sigma.ext
    · exact assemblyLegEquiv_symm_vertex π F B p
    · exact (labelLegEquiv_snd hlabel (e.symm ⟨B, p⟩)).trans
        (assemblyLegEquiv_symm_snd π F B p)
  apply eq_of_label_partner hlabel
  intro p
  obtain ⟨⟨B, q⟩, rfl⟩ := e.symm.surjective p
  rw [reassemble_partner, hleg, hleg]
  exact (d.restrictComponent_partner B.2 q).symm

/-- Restriction of a reassembled diagram to an input block recovers that block. -/
theorem restrictComponent_reassemble (π : Finpartition S)
    (F : ∀ B : π.parts, VertexDiagram Leg (B : Finset α))
    (B : π.parts)
    (hB : (B : Finset α) ∈ (reassemble π F).vertexGraph.componentPartitionOn.parts) :
    (reassemble π F).restrictComponent hB = F B := by
  let d := reassemble π F
  let h := d.vertexGraph.componentPartitionOn.le hB
  let R := d.restrictComponent hB
  let e := assemblyLegEquiv π F
  have hlabel : R.vertexLabel = (F B).vertexLabel := by
    funext v
    change (F (π.equivSigmaParts (π.equivSigmaParts.symm ⟨B, v⟩)).1).vertexLabel
      (π.equivSigmaParts (π.equivSigmaParts.symm ⟨B, v⟩)).2 = _
    rw [Equiv.apply_symm_apply]
  have hleg (p : Σ v : ↥(B : Finset α), Leg (R.vertexLabel v)) :
      d.includeLeg h p = e.symm ⟨B, labelLegEquiv hlabel p⟩ := by
    apply Sigma.ext
    · rw [assemblyLegEquiv_symm_vertex]
      rfl
    · exact ((assemblyLegEquiv_symm_snd π F B (labelLegEquiv hlabel p)).trans
        (labelLegEquiv_snd hlabel p)).symm
  apply eq_of_label_partner hlabel
  intro p
  have hp := d.restrictComponent_partner hB p
  change d.pairing.partner (d.includeLeg h p) =
    d.includeLeg h (R.pairing.partner p) at hp
  rw [hleg, hleg, reassemble_partner] at hp
  have hh := e.symm.injective hp
  exact (by
    simpa only [Sigma.mk.injEq, heq_eq_eq, true_and] using hh.symm)

/-- The connected components of a labelled vertex diagram determine it uniquely. -/
noncomputable def componentDecompositionEquiv :
    VertexDiagram Leg S ≃
      (Σ π : Finpartition S, ∀ B : π.parts,
        {d : VertexDiagram Leg (B : Finset α) // d.IsConnected}) where
  toFun d := ⟨d.vertexGraph.componentPartitionOn, fun B =>
    ⟨d.restrictComponent B.2, d.restrictComponent_isConnected B.2⟩⟩
  invFun x := reassemble x.1 (fun B => (x.2 B).1)
  left_inv := reassemble_componentPartition
  right_inv := by
    rintro ⟨π, F⟩
    let d := reassemble π (fun B => (F B).1)
    have hπ : d.vertexGraph.componentPartitionOn = π :=
      componentPartition_reassemble π _ (fun B => (F B).2)
    apply Sigma.ext hπ
    apply Finpartition.partFamily_heq_of_eq
      (T := fun B => {e : VertexDiagram Leg B // e.IsConnected}) _ _ hπ
    intro B hBd hBπ
    apply Subtype.ext
    exact restrictComponent_reassemble π _ ⟨B, hBπ⟩ hBd

/-- The existing connected-decomposition interface for arbitrary finite
labelled leg types. -/
noncomputable def connectedDecomposition (Leg : Label → Type*)
    [Fintype Label] [∀ a, Fintype (Leg a)] : ConnectedDecomposition α where
  Object S := VertexDiagram Leg S
  ConnectedObject S := {d : VertexDiagram Leg S // d.IsConnected}
  fintypeObject _ := inferInstance
  fintypeConnectedObject _ := Fintype.ofFinite _
  decompose _ := componentDecompositionEquiv

/-- A vertex-diagram weight that factors over connected components is multiplicative. -/
noncomputable def multiplicativeWeight [Fintype Label] [∀ a, Fintype (Leg a)]
    {R : Type*} [CommSemiring R]
    (weight : ∀ {S : Finset α}, VertexDiagram Leg S → R)
    (hfactor : ∀ {S : Finset α} (d : VertexDiagram Leg S),
      weight d = ∏ B : d.vertexGraph.componentPartitionOn.parts,
        weight (d.restrictComponent B.2)) :
    MultiplicativeWeight (connectedDecomposition (α := α) Leg) R where
  objectWeight d := weight d
  connectedWeight d := weight d.1
  weight_decompose d := hfactor d

end VertexDiagram
end Combinatorics
