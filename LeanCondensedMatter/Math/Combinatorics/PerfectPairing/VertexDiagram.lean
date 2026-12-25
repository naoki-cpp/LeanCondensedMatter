import LeanCondensedMatter.Math.Combinatorics.Shuffle.FamilySlotShuffle
import LeanCondensedMatter.Math.Combinatorics.PerfectPairing.VertexGraph
import LeanCondensedMatter.Math.Combinatorics.PerfectPairing.Restriction
import LeanCondensedMatter.Math.Combinatorics.Cumulant.ConnectedDecomposition
import LeanCondensedMatter.Math.Combinatorics.Shuffle.FinpartitionOrderShuffle
import LeanCondensedMatter.Math.Combinatorics.PerfectPairing.Core
import LeanCondensedMatter.Math.Combinatorics.PerfectPairing.CrossingParity
import LeanCondensedMatter.Math.Combinatorics.SetPartition.FinpartitionProduct
import Mathlib.Order.Sigma
import LeanCondensedMatter.Math.Combinatorics.FiniteIndex.Block

set_option linter.style.header false

/-!
# Labelled vertex diagrams with dependent leg types

A labelling determines the local leg types. For ordinary diagrams this
depends only on the label at the given vertex. Pairing, connectivity and
restriction use no arity, ordering, particle statistics or operator algebra
assumptions. In particular, vertices with zero legs remain vertices of the graph.
-/

namespace Combinatorics

/-- Recover the original incident vertex and its local leg from an ordered
dependent block. No pairing, finiteness or common arity is required. -/
def VertexDiagram.orderedLegEquiv {V I Label : Type*} {Leg : Label → Type*}
    (q : V → Label) (order : I ≃ V) :
    Lex (Σ i : I, Leg (q (order i))) ≃ (Σ v : V, Leg (q v)) :=
  ofLex.trans (order.sigmaCongrLeft (β := fun v => Leg (q v)))

/-- A diagram has a labelling and a single pairing of the legs over its vertices.
The labelling can be a function on all vertices, or separate functions on sectors
with different admissible labels. Incidence is always the first projection. -/
structure VertexDiagram.Data {V : Type*} (Labels : Type*) (Leg : Labels → V → Type*) where
  /-- A simultaneous choice of labels for the vertices. -/
  vertexLabel : Labels
  /-- Pairing of the actual legs, even if a vertex has none. -/
  pairing : PairingOn (Σ v, Leg vertexLabel v)

/-- A common label type on a finite vertex set, with label-dependent leg types. -/
abbrev VertexDiagram {α Label : Type*} (Leg : Label → Type*) (S : Finset α) :=
  VertexDiagram.Data (↥S → Label) (fun q v => Leg (q v))

namespace VertexDiagram

variable {α Label : Type*} {Leg : Label → Type*} {S : Finset α}

/-- Label functions and their dependent pairings are the entire diagram data. -/
def equivSigma {V Labels : Type*} {L : Labels → V → Type*} :
    VertexDiagram.Data Labels L ≃ (Σ q, PairingOn (Σ v, L q v)) where
  toFun d := ⟨d.vertexLabel, d.pairing⟩
  invFun d := ⟨d.1, d.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- For a label-independent leg family, coordinates separate the label
data from the pairing. -/
def fixedLegDataEquiv {V Labels K : Type*} {L : V → Type*}
    (e : K ≃ Σ v, L v) :
    VertexDiagram.Data Labels (fun _ => L) ≃ Labels × PairingOn K :=
  equivSigma.trans (Equiv.sigmaEquivProdOfEquiv fun _ =>
    PairingOn.transportEquiv e)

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

/-- Finite label and leg types give a finite family of diagrams. -/
noncomputable instance [Fintype Label] [∀ a, Fintype (Leg a)] :
    Fintype (VertexDiagram Leg S) := by
  classical
  exact Fintype.ofEquiv _ equivSigma.symm

/-- The incidence graph retains all vertices, independently of their arity. -/
noncomputable def Data.vertexGraph {V Labels : Type*} {L : Labels → V → Type*}
    (d : VertexDiagram.Data Labels L) : SimpleGraph V :=
  PairingOn.vertexGraph d.pairing Sigma.fst

/-- Reading a label-independent diagram in fixed coordinates preserves its
intrinsic incidence graph. -/
theorem fixedLegDataEquiv_vertexGraph {V Labels K : Type*} {L : V → Type*}
    (e : K ≃ Σ v, L v) (d : VertexDiagram.Data Labels (fun _ => L)) :
    (fixedLegDataEquiv e d).2.vertexGraph (Sigma.fst ∘ e) = d.vertexGraph := by
  ext u v
  exact (d.pairing.vertexGraphTransportIso e.symm Sigma.fst (Sigma.fst ∘ e)
    (Equiv.refl V) (fun p => by simp)).map_rel_iff'

/-- The legs incident to a grouped vertex are the dependent disjoint union
of the original vertex legs over its fiber, with lexicographic order when
the original vertices and local leg types are ordered. -/
abbrev groupedLeg {β : Type*} {T : Finset β} (d : VertexDiagram Leg S)
    (f : ↥S → ↥T) (b : ↥T) : Type _ :=
  Lex (Σ v : {v : ↥S // f v = b}, Leg (d.vertexLabel v.1))

/-- The number of legs of a composite vertex is the sum of its constituent arities. -/
theorem card_groupedLeg {β : Type*} [DecidableEq β] {T : Finset β}
    [∀ a, Fintype (Leg a)] (d : VertexDiagram Leg S)
    (f : ↥S → ↥T) (b : ↥T) :
    Fintype.card (d.groupedLeg f b) =
      ∑ v : {v : ↥S // f v = b}, Fintype.card (Leg (d.vertexLabel v.1)) := by
  change Fintype.card (Lex (Σ v : {v : ↥S // f v = b}, Leg (d.vertexLabel v.1))) = _
  rw [Fintype.card_lex, Fintype.card_sigma]

/-- Grouping vertices changes leg coordinates, not their pairing. -/
def groupedLegEquiv {β : Type*} {T : Finset β} (d : VertexDiagram Leg S)
    (f : ↥S → ↥T) :
    (Σ b : ↥T, d.groupedLeg f b) ≃ (Σ v : ↥S, Leg (d.vertexLabel v)) where
  toFun p := ⟨p.2.1.1, p.2.2⟩
  invFun p := ⟨f p.1, ⟨⟨p.1, rfl⟩, p.2⟩⟩
  left_inv := by
    rintro ⟨b, ⟨⟨v, hv⟩, p⟩⟩
    subst b
    rfl
  right_inv := by
    rintro ⟨v, p⟩
    rfl

/-- Regard a family of vertices as composite vertices. All original field
labels and pair partners are retained. The target support may include
zero-leg vertices. -/
def grouped {β : Type*} {T : Finset β} (d : VertexDiagram Leg S)
    (f : ↥S → ↥T) : VertexDiagram (d.groupedLeg f) T where
  vertexLabel := id
  pairing := d.pairing.transport (d.groupedLegEquiv f)

/-- The grouped graph is induced by the same pairing with the composed
incidence map; in particular no contraction is deleted when its endpoints
belong to the same composite vertex. -/
theorem grouped_vertexGraph {β : Type*} {T : Finset β} (d : VertexDiagram Leg S)
    (f : ↥S → ↥T) :
    (d.grouped f).vertexGraph = d.pairing.vertexGraph (f ∘ Sigma.fst) := by
  ext u v
  exact (d.pairing.vertexGraphTransportIso (d.groupedLegEquiv f).symm
    (f ∘ Sigma.fst) Sigma.fst (Equiv.refl _) (fun _ => rfl)).map_rel_iff'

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

/-- Include the legs above a subset of vertices into the ambient diagram. -/
def includeLeg (d : VertexDiagram Leg S) {B : Finset α} (h : B ⊆ S) :
    (Σ v : ↥B, Leg (d.vertexLabel ⟨v.1, h v.2⟩)) →
      (Σ v : ↥S, Leg (d.vertexLabel v)) :=
  fun p => ⟨⟨p.1.1, h p.1.2⟩, p.2⟩

omit [DecidableEq α] in
/-- Legs on a vertex subset are exactly the ambient legs incident to that subset. -/
def includeLegEquiv (d : VertexDiagram Leg S) {B : Finset α} (h : B ⊆ S) :
    (Σ v : ↥B, Leg (d.vertexLabel ⟨v.1, h v.2⟩)) ≃
      {p : Σ v : ↥S, Leg (d.vertexLabel v) // p.1.1 ∈ B} where
  toFun p := ⟨d.includeLeg h p, p.1.2⟩
  invFun p := ⟨⟨p.1.1.1, p.2⟩, p.1.2⟩
  left_inv := by rintro ⟨v, p⟩; rfl
  right_inv := by rintro ⟨⟨v, p⟩, hv⟩; rfl

private theorem componentLeg_mem_iff (d : VertexDiagram Leg S) {B : Finset α}
    (hB : B ∈ d.vertexGraph.componentPartitionOn.parts)
    (p : Σ v : ↥S, Leg (d.vertexLabel v)) :
    p.1.1 ∈ B ↔ (d.pairing.partner p).1.1 ∈ B := by
  rw [← d.vertexGraph.componentPartitionOn.part_eq_iff_mem hB,
    ← d.vertexGraph.componentPartitionOn.part_eq_iff_mem hB]
  exact congrArg (· = B) (d.pairing.vertexGraph_componentBlockOn_partner Sigma.fst p) |>.to_iff

/-- Restrict a diagram to a component of its vertex graph, using the invariant
subtype of intrinsic legs above the component vertices. -/
noncomputable def restrictComponent (d : VertexDiagram Leg S) {B : Finset α}
    (hB : B ∈ d.vertexGraph.componentPartitionOn.parts) : VertexDiagram Leg B where
  vertexLabel v := d.vertexLabel ⟨v.1, d.vertexGraph.componentPartitionOn.le hB v.2⟩
  pairing := d.pairing.restrictAlongEquiv _ (d.componentLeg_mem_iff hB)
    (d.includeLegEquiv (d.vertexGraph.componentPartitionOn.le hB)).symm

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
  (d.pairing.restrictAlongEquiv_partner_symm_val _ (d.componentLeg_mem_iff hB)
    (d.includeLegEquiv (d.vertexGraph.componentPartitionOn.le hB)).symm p).symm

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

private theorem componentOrderedLegEquiv_strictMono [∀ a, LinearOrder (Leg a)]
    (d : VertexDiagram Leg S)
    (orders : d.vertexGraph.componentPartitionOn.PartOrders)
    (shuffle : d.vertexGraph.componentPartitionOn.PartShuffle)
    (B : d.vertexGraph.componentPartitionOn.parts) :
    StrictMono (fun p : Lex (Σ i : Fin (B : Finset α).card,
      Leg ((d.restrictComponent B.2).vertexLabel (orders B i))) =>
        d.componentOrderedLegEquiv orders shuffle ⟨B, p⟩) := by
  apply shuffle.strictMono_legEquiv
  have hcast : ∀ {a b : Label} (h : a = b),
      StrictMono (Equiv.cast (congrArg Leg h)) := by
    intro a b h
    subst b
    exact fun _ _ h => h
  exact fun C i => hcast (d.restrictComponent_vertexLabel_assembleOrder orders shuffle C i)

/-- Local and global ordered pairing partners intertwine under the dependent
leg equivalence. -/
private theorem orderedDataEquiv_partner_componentOrderedLegEquiv (d : VertexDiagram Leg S)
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
  have hleg (q : Lex (Σ i : Fin (B : Finset α).card,
      Leg ((d.restrictComponent B.2).vertexLabel (orders B i)))) :
      eG (d.componentOrderedLegEquiv orders shuffle ⟨B, q⟩) =
        d.includeLeg (d.vertexGraph.componentPartitionOn.le B.2) (eB q) := by
    obtain ⟨i, l⟩ := q
    exact Sigma.ext (Finpartition.assembleOrder_apply_slot _ orders shuffle B i) (cast_heq _ _)
  change (d.pairing.transport eG).partner (d.componentOrderedLegEquiv orders shuffle ⟨B, p⟩) =
    d.componentOrderedLegEquiv orders shuffle ⟨B, ((d.restrictComponent B.2).pairing.transport eB).partner p⟩
  apply eG.injective
  simpa only [PairingOn.transport_partner, Equiv.apply_symm_apply, hleg] using
    d.restrictComponent_partner B.2 (eB p)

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
        d.componentOrderedLegEquiv orders shuffle ⟨B, pr.1.2⟩) := by
  apply PairingOn.normalizedPairSigmaEquiv_apply
  exact d.componentOrderedLegEquiv_strictMono orders shuffle B
    (((orderedDataEquiv (orders B)) (d.restrictComponent B.2)).2.pairs_normalized pr.2)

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
  have hlt (x : Lex (Σ i : Fin (C : Finset α).card,
      Leg ((d.restrictComponent C.2).vertexLabel (orders C i)))) :
      d.componentOrderedLegEquiv orders shuffle ⟨C, x⟩ <
          d.componentOrderedLegEquiv orders shuffle ⟨B, p⟩ ↔
        shuffle.slotEquiv ⟨C, (ofLex x).1⟩ < shuffle.slotEquiv ⟨B, (ofLex p).1⟩ := by
    rw [Sigma.Lex.lt_def]
    exact or_iff_left fun ⟨h, _⟩ => hBC (congrArg Sigma.fst (shuffle.slotEquiv.injective h.symm))
  rw [hlt q, hlt r, hqr]

private noncomputable def restrictComponentVertexGraphIso (d : VertexDiagram Leg S) {B : Finset α}
    (hB : B ∈ d.vertexGraph.componentPartitionOn.parts) :
    (d.restrictComponent hB).vertexGraph ≃g (d.vertexGraph.induce {u : ↥S | u.1 ∈ B}) := by
  let h : B ⊆ S := d.vertexGraph.componentPartitionOn.le hB
  let f : ↥B ≃ {u : ↥S // u.1 ∈ B} :=
    (Equiv.subtypeSubtypeEquivSubtype (fun hv => h hv)).symm
  exact d.pairing.vertexGraphRestrictAlongEquivIso
    (s := {u : ↥S | u.1 ∈ B}) Sigma.fst Sigma.fst
    (d.componentLeg_mem_iff hB) (d.includeLegEquiv h).symm f (fun _ => rfl)

/-- Restriction to a component preserves and reflects adjacency under
the inclusion of its vertices. -/
theorem restrictComponent_adj_iff (d : VertexDiagram Leg S) {B : Finset α}
    (hB : B ∈ d.vertexGraph.componentPartitionOn.parts) (u v : ↥B) :
    (d.restrictComponent hB).vertexGraph.Adj u v ↔
      d.vertexGraph.Adj
        ⟨u.1, d.vertexGraph.componentPartitionOn.le hB u.2⟩
        ⟨v.1, d.vertexGraph.componentPartitionOn.le hB v.2⟩ :=
  (d.restrictComponentVertexGraphIso hB).map_rel_iff.symm

/-- Restriction to a connected-component block is connected. This applies
also to an isolated zero-leg vertex. -/
theorem restrictComponent_isConnected (d : VertexDiagram Leg S) {B : Finset α}
    (hB : B ∈ d.vertexGraph.componentPartitionOn.parts) :
    (d.restrictComponent hB).IsConnected := by
  obtain ⟨v, hv, hpart⟩ := d.vertexGraph.componentPartitionOn.part_surjOn hB
  have hc := d.vertexGraph.connected_induce_componentBlockOn ⟨v, hv⟩
  change (d.vertexGraph.induce {u : ↥S | u.1 ∈ d.vertexGraph.componentPartitionOn.part v}).Connected at hc
  rw [hpart] at hc
  exact ⟨(d.restrictComponentVertexGraphIso hB).preconnected_iff.mpr hc.preconnected,
    d.vertexGraph.componentPartitionOn.nonempty_of_mem_parts hB⟩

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

/-- If every input block is connected, reassembly recovers precisely the
original vertex partition. -/
theorem componentPartition_reassemble (π : Finpartition S)
    (F : ∀ B : π.parts, VertexDiagram Leg (B : Finset α))
    (hF : ∀ B, (F B).IsConnected) :
    (reassemble π F).vertexGraph.componentPartitionOn = π := by
  apply SimpleGraph.componentPartitionOn_eq_of_reachable_iff_same_part
  exact PairingOn.vertexGraph_sigmaCongrRight_transport_reachable_iff
    (fun B => (F B).pairing) (assemblyLegEquiv π F) π.equivSigmaParts
    Sigma.fst (fun _ => Sigma.fst) (fun _ => rfl) (fun B => (hF B).1)

/-- Equality of label functions induces the canonical identification of legs. -/
private def labelLegEquiv {d e : VertexDiagram Leg S}
    (h : d.vertexLabel = e.vertexLabel) :
    (Σ v : ↥S, Leg (d.vertexLabel v)) ≃ (Σ v : ↥S, Leg (e.vertexLabel v)) :=
  Equiv.sigmaCongrRight fun v => Equiv.cast (congrArg Leg (congrFun h v))

omit [DecidableEq α] in
private theorem eq_of_label_partner {d e : VertexDiagram Leg S}
    (h : d.vertexLabel = e.vertexLabel)
    (hp : ∀ p, labelLegEquiv h (d.pairing.partner p) =
      e.pairing.partner (labelLegEquiv h p)) : d = e := by
  rcases d with ⟨q, P⟩
  rcases e with ⟨r, Q⟩
  change q = r at h
  subst r
  apply congrArg (VertexDiagram.Data.mk (Leg := fun (q : ↥S → Label) v => Leg (q v)) q)
  apply PairingOn.ext
  apply Equiv.ext
  intro p
  simpa [labelLegEquiv, Equiv.cast] using hp p

private theorem assemblyLegEquiv_symm_snd (π : Finpartition S)
    (F : ∀ B : π.parts, VertexDiagram Leg (B : Finset α))
    (B : π.parts) (p : Σ v : ↥(B : Finset α), Leg ((F B).vertexLabel v)) :
    HEq ((assemblyLegEquiv π F).symm ⟨B, p⟩).2 p.2 :=
  eqRec_heq (φ := fun x : Σ C : π.parts, ↥(C : Finset α) =>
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
  have hleg (B : π.parts) (p : Σ v : ↥(B : Finset α), Leg ((F B).vertexLabel v)) :
      e.symm ⟨B, p⟩ = d.includeLeg (π.le B.2) p :=
    Sigma.ext rfl (assemblyLegEquiv_symm_snd π F B p)
  have hp : (reassemble π F).pairing = d.pairing := by
    apply PairingOn.ext
    apply Equiv.ext
    intro p
    obtain ⟨⟨B, q⟩, rfl⟩ := e.symm.surjective p
    rw [reassemble_partner, hleg, hleg]
    exact (d.restrictComponent_partner B.2 q).symm
  apply equivSigma.injective
  exact congrArg (Sigma.mk d.vertexLabel) hp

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
    · rfl
    · exact ((assemblyLegEquiv_symm_snd π F B (labelLegEquiv hlabel p)).trans
        (cast_heq (congrArg Leg (congrFun hlabel p.1)) p.2)).symm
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
    apply Finpartition.partFamily_sigma_eq_of_eq
      (T := fun B => {e : VertexDiagram Leg B // e.IsConnected}) _ _ hπ
    intro B hBd hBπ
    apply Subtype.ext
    exact restrictComponent_reassemble π _ ⟨B, hBπ⟩ hBd

/-- Component decomposition restricts to any constraint on the vertex
label family. This handles fixed composite labels and sector-labelled diagrams
through the same equivalence. -/
noncomputable def componentDecompositionEquivWithLabels
    (P : (↥S → Label) → Prop) :
    {d : VertexDiagram Leg S // P d.vertexLabel} ≃
      {x : Σ π : Finpartition S, ∀ B : π.parts,
        {d : VertexDiagram Leg (B : Finset α) // d.IsConnected} //
        P (fun v => (x.2 (x.1.equivSigmaParts v).1).1.vertexLabel
          (x.1.equivSigmaParts v).2)} := by
  let e := componentDecompositionEquiv (Leg := Leg) (S := S)
  refine Equiv.subtypeEquiv e (fun d => ?_)
  change P d.vertexLabel ↔ P (e.symm (e d)).vertexLabel
  rw [e.symm_apply_apply]

/-- The same connected decomposition applies after grouping vertices,
with the original composite labels retained by the label constraint. -/
noncomputable def groupedComponentDecomposition {β : Type*} [DecidableEq β]
    {T : Finset β} (d : VertexDiagram Leg S) (f : ↥S → ↥T) :=
  componentDecompositionEquivWithLabels (Leg := d.groupedLeg f) (S := T)
    (fun q => q = id) ⟨d.grouped f, rfl⟩

/-- The existing connected-decomposition interface for arbitrary finite
labelled leg types. -/
noncomputable def connectedDecomposition (Leg : Label → Type*)
    [Fintype Label] [∀ a, Fintype (Leg a)] : ConnectedDecomposition α where
  Object S := VertexDiagram Leg S
  ConnectedObject S := {d : VertexDiagram Leg S // d.IsConnected}
  fintypeConnectedObject _ := Fintype.ofFinite _
  connectedObject_empty := ⟨fun d => by simpa using d.2.2⟩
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

/-- Compute the object moment using the native enumeration of labelled vertex diagrams. -/
theorem objectMoment_eq_sum [Fintype Label] [∀ a, Fintype (Leg a)]
    {R : Type*} [CommSemiring R]
    (W : MultiplicativeWeight (connectedDecomposition (α := α) Leg) R) (S : Finset α) :
    W.objectMoment S = ∑ d : VertexDiagram Leg S, W.objectWeight d := by
  unfold MultiplicativeWeight.objectMoment
  exact Finset.sum_congr (congrArg (@Finset.univ _) (Subsingleton.elim _ _)) fun _ _ => rfl

/-- Labelled diagrams with one leg on the left and `2 * r` on the right.
The two sectors need not share a label type. -/
abbrev EvenBlocks (r : ℕ) (ExternalLabel InternalLabel : Type*) (E N : ℕ)
    (S : Finset (Fin N)) :=
  VertexDiagram.Data ((Fin (2 * E) → ExternalLabel) × (↥S → InternalLabel))
    (fun _ (v : Fin (2 * E) ⊕ ↥S) => Fin (FiniteIndex.singletonBlockSize (2 * r) v))

namespace EvenBlocks

variable {ExternalLabel InternalLabel : Type*} {r E N : ℕ} {S : Finset (Fin N)}

/-- Canonical external-first coordinates on the intrinsic legs. -/
private noncomputable def blockLegEquiv (E : ℕ) (S : Finset (Fin N)) :
    Fin (2 * (r * S.card + E)) ≃
      (Σ v : Fin (2 * E) ⊕ ↥S, Fin (FiniteIndex.singletonBlockSize (2 * r) v)) :=
  (FiniteIndex.singletonBlockEquiv (r := r) E S).trans (FiniteIndex.singletonBlockSigmaEquiv (2 * r)).symm

/-- Ordered coordinates for evaluation and signs. The inverse uses the same
leg equivalence, so transporting the pairing back recovers the diagram. -/
noncomputable def equivData :
    EvenBlocks r ExternalLabel InternalLabel E N S ≃
      ((Fin (2 * E) → ExternalLabel) × (↥S → InternalLabel)) ×
        Pairing (r * S.card + E) :=
  VertexDiagram.fixedLegDataEquiv (blockLegEquiv (r := r) E S)

/-- Labels of the distinguished external vertices. -/
def externalLabel
    (d : EvenBlocks r ExternalLabel InternalLabel E N S) :
    Fin (2 * E) → ExternalLabel := d.1.1

/-- Labels of the interaction vertices. -/
def vertexLabel
    (d : EvenBlocks r ExternalLabel InternalLabel E N S) :
    ↥S → InternalLabel := d.1.2

/-- Ordered pairing view for signs and timed field evaluation. -/
noncomputable def pairing
    (d : EvenBlocks r ExternalLabel InternalLabel E N S) :
    Pairing (r * S.card + E) :=
  (equivData d).2

/-- Construct the intrinsic diagram from its canonical ordered coordinates. -/
noncomputable def ofData
    (a : Fin (2 * E) → ExternalLabel) (q : ↥S → InternalLabel)
    (P : Pairing (r * S.card + E)) :
    EvenBlocks r ExternalLabel InternalLabel E N S :=
  equivData.symm ((a, q), P)

@[simp]
theorem ofData_externalLabel
    (a : Fin (2 * E) → ExternalLabel) (q : ↥S → InternalLabel)
    (P : Pairing (r * S.card + E)) :
    (ofData a q P).externalLabel = a := rfl

@[simp]
theorem ofData_vertexLabel
    (a : Fin (2 * E) → ExternalLabel) (q : ↥S → InternalLabel)
    (P : Pairing (r * S.card + E)) :
    (ofData a q P).vertexLabel = q := rfl

@[simp]
theorem ofData_pairing
    (a : Fin (2 * E) → ExternalLabel) (q : ↥S → InternalLabel)
    (P : Pairing (r * S.card + E)) :
    (ofData a q P).pairing = P :=
  congrArg Prod.snd (equivData.apply_symm_apply ((a, q), P))

@[ext]
theorem ext
    {d₁ d₂ : EvenBlocks r ExternalLabel InternalLabel E N S}
    (he : d₁.externalLabel = d₂.externalLabel)
    (hv : d₁.vertexLabel = d₂.vertexLabel) (hp : d₁.pairing = d₂.pairing) : d₁ = d₂ :=
  equivData.injective (Prod.ext (Prod.ext he hv) hp)

noncomputable instance instDecidableEq [DecidableEq ExternalLabel]
    [DecidableEq InternalLabel] :
    DecidableEq (EvenBlocks r ExternalLabel InternalLabel E N S) :=
  equivData.decidableEq

noncomputable instance instFintype [Fintype ExternalLabel]
    [Fintype InternalLabel] :
    Fintype (EvenBlocks r ExternalLabel InternalLabel E N S) :=
  Fintype.ofEquiv _ equivData.symm

/-- Product of a commutative local weight over the right-hand vertices. External
insertions carry labels but no scalar interaction weight at this statistics-independent layer. -/
noncomputable def vertexWeight {M : Type*} [CommMonoid M]
    (d : EvenBlocks r ExternalLabel InternalLabel E N S)
    (w : InternalLabel → M) : M :=
  ∏ v : ↥S, w (d.vertexLabel v)

/-- The ordered pairing view induces exactly the intrinsic vertex graph,
including isolated vertices. -/
theorem vertexGraph_eq_ordered
    (d : EvenBlocks r ExternalLabel InternalLabel E N S) :
    d.vertexGraph = d.pairing.vertexGraph (FiniteIndex.singletonBlockVertex (r := r)) := by
  unfold pairing
  have h : (FiniteIndex.singletonBlockVertex (r := r) (E := E) (S := S)) =
      Sigma.fst ∘ blockLegEquiv (r := r) E S := by
    funext p
    cases p using FiniteIndex.singletonBlock_cases (r := r) (S := S) (E := E) <;>
      simp [blockLegEquiv, FiniteIndex.singletonIndex, FiniteIndex.blockIndex,
        FiniteIndex.singletonBlockVertex, FiniteIndex.singletonBlockSigmaEquiv]
  rw [h]
  exact (VertexDiagram.fixedLegDataEquiv_vertexGraph (blockLegEquiv (r := r) E S) d).symm

section SlotCongr

variable {M : ℕ} {T : Finset (Fin N)} {U : Finset (Fin M)}

/-- The transport is an equivalence of diagram types. -/
noncomputable def slotCongrEquiv (e : ↥T ≃ ↥U) :
    EvenBlocks r ExternalLabel InternalLabel E N T ≃
      EvenBlocks r ExternalLabel InternalLabel E M U :=
  equivData.trans
    ((Equiv.prodCongr
      (Equiv.prodCongr (Equiv.refl _) (Equiv.arrowCongr e (Equiv.refl InternalLabel)))
      (PairingOn.transportEquiv (FiniteIndex.singletonBlockCongr (r := r) (E := E) e).symm)).trans
        equivData.symm)

@[simp]
theorem slotCongrEquiv_externalLabel (e : ↥T ≃ ↥U)
    (d : EvenBlocks r ExternalLabel InternalLabel E N T) :
    (slotCongrEquiv (M := M) e d).externalLabel = d.externalLabel := rfl

/-- Relabelling slots transports the flattened pairing by the induced permutation. -/
@[simp] theorem slotCongrEquiv_pairing (e : ↥T ≃ ↥U) (d : EvenBlocks r ExternalLabel InternalLabel E N T) :
    (slotCongrEquiv e d).pairing = d.pairing.transport (FiniteIndex.singletonBlockCongr (r := r) (E := E) e).symm :=
  congrArg Prod.snd (equivData.apply_symm_apply _)

/-- Relabeling interaction slots preserves every commutative product of vertex weights.
The result does not depend on any fermionic or time-ordering conventions. -/
theorem slotCongrEquiv_vertexWeight
    {M : Type*} [CommMonoid M] (e : ↥T ≃ ↥U)
    (d : EvenBlocks r ExternalLabel InternalLabel E N T)
    (w : InternalLabel → M) :
    (slotCongrEquiv e d).vertexWeight w = d.vertexWeight w := by
  classical
  change (∏ v : ↥U, w (d.vertexLabel (e.symm v))) =
    ∏ v : ↥T, w (d.vertexLabel v)
  exact Equiv.prod_comp e.symm (fun v : ↥T => w (d.vertexLabel v))

/-- Interaction-slot relabeling induces an isomorphism of vertex graphs. -/
noncomputable def slotCongrVertexGraphIso (e : ↥T ≃ ↥U)
    (d : EvenBlocks r ExternalLabel InternalLabel E N T) :
    d.vertexGraph ≃g (slotCongrEquiv (M := M) e d).vertexGraph where
  toEquiv := Equiv.sumCongr (Equiv.refl (Fin (2 * E))) e
  map_rel_iff' := by
    intro u v
    simp only [vertexGraph_eq_ordered, slotCongrEquiv_pairing]
    exact (d.pairing.vertexGraphTransportIso (FiniteIndex.singletonBlockCongr (r := r) (E := E) e)
      (FiniteIndex.singletonBlockVertex (r := r) (E := E) (S := T))
      (FiniteIndex.singletonBlockVertex (r := r) (E := E) (S := U))
      (Equiv.sumCongr (Equiv.refl (Fin (2 * E))) e)
      (fun p => by
        cases p using FiniteIndex.singletonBlock_cases (r := r) (S := T) (E := E) <;> simp)).map_rel_iff'

end SlotCongr
end EvenBlocks

end VertexDiagram
end Combinatorics
