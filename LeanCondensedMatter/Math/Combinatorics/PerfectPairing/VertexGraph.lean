import Mathlib.Order.Preorder.Finite
import LeanCondensedMatter.Math.Combinatorics.PerfectPairing.Restriction
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Combinatorics.SimpleGraph.Sum
import Mathlib.Combinatorics.SimpleGraph.Operations
import LeanCondensedMatter.Math.Combinatorics.SetPartition.GraphComponents

set_option linter.style.header false

/-!
# Vertex graphs induced by perfect pairings

A fixed-point-free involution of half-edges, together with an incidence map to vertices,
is the standard half-edge presentation of an undirected multigraph (loops allowed).
For finite graphs this is the tail-free case of Kaufmann and Ward, *Feynman Categories*,
§A.1.1 and Remark A.3, https://arxiv.org/abs/1312.1269. The construction here is the underlying
simple graph.
Parallel edges and loops remain in the pairing data. Two distinct vertices are adjacent exactly when some paired
leg has one endpoint at each vertex.

This construction is independent of diagram labels, particle statistics, and second quantization.
-/

namespace Combinatorics

/-- The simple graph induced by a perfect pairing and a map assigning each paired position to its
incident vertex. -/
noncomputable def PairingOn.vertexGraph {Leg Vertex : Type*} (pairing : PairingOn Leg)
    (vertexOfLeg : Leg → Vertex) : SimpleGraph Vertex where
  Adj v w := v ≠ w ∧ ∃ leg : Leg,
    vertexOfLeg leg = v ∧ vertexOfLeg (pairing.val leg) = w
  symm := ⟨by
    rintro v w ⟨hvw, leg, hv, hw⟩
    refine ⟨hvw.symm, pairing.val leg, hw, ?_⟩
    rw [pairing.property.1 leg, hv]⟩
  loopless := ⟨by
    rintro v ⟨hvv, -⟩
    exact hvv rfl⟩


/-- A restriction of paired legs induces the graph on its retained vertices.
Every ambient leg incident to a retained vertex must have a local preimage. -/
theorem PairingOn.vertexGraph_adj_iff_of_leg_inclusion
    {L K V W : Type*} (P : PairingOn L) (Q : PairingOn K)
    (vertex : L → V) (localVertex : K → W)
    (f : W → V) (hf : Function.Injective f) (j : K → L)
    (hvertex : ∀ i, vertex (j i) = f (localVertex i))
    (hpartner : ∀ i, P.val (j i) = j (Q.val i))
    (hcover : ∀ p u, vertex p = f u → ∃ i, j i = p)
    (u v : W) :
    (Q.vertexGraph localVertex).Adj u v ↔ (P.vertexGraph vertex).Adj (f u) (f v) := by
  constructor
  · rintro ⟨hne, i, hi, hj⟩
    refine ⟨fun h => hne (hf h), j i, ?_, ?_⟩
    · rw [hvertex, hi]
    · rw [hpartner, hvertex, hj]
  · rintro ⟨hne, p, hp, hq⟩
    obtain ⟨i, rfl⟩ := hcover p u hp
    refine ⟨fun h => hne (congrArg f h), i, hf ((hvertex i).symm.trans hp), ?_⟩
    apply hf
    rw [← hvertex, ← hpartner]
    exact hq

/-- Restricting to all legs incident to a partner-closed vertex set recovers
the induced graph under any compatible reindexing. Vertices with no incident
legs remain vertices of the induced graph. -/
noncomputable def PairingOn.vertexGraphRestrictAlongEquivIso
    {L K V W : Type*} (P : PairingOn L) (vertex : L → V) (localVertex : K → W)
    {s : Set V} (hs : ∀ p, vertex p ∈ s ↔ vertex (P.val p) ∈ s)
    (e : {p // vertex p ∈ s} ≃ K) (f : W ≃ s)
    (hv : ∀ p, vertex (e.symm p).1 = (f (localVertex p)).1) :
    ((P.restrictAlongEquiv _ hs e).vertexGraph localVertex) ≃g (P.vertexGraph vertex).induce s where
  toEquiv := f
  map_rel_iff' := by
    intro u v
    exact (P.vertexGraph_adj_iff_of_leg_inclusion _ vertex localVertex _
      (Subtype.val_injective.comp f.injective) (fun p => (e.symm p).1) hv
      (fun p => (P.restrictAlongEquiv_partner_symm_val _ hs e p).symm)
      (fun p w hp => by
        let q : {q // vertex q ∈ s} := ⟨p, hp ▸ (f w).2⟩
        exact ⟨e q, congrArg Subtype.val (e.symm_apply_apply q)⟩)
      u v).symm

/-- Transporting the paired legs and their incident vertices along compatible equivalences
induces an isomorphism of the pairing vertex graphs. -/
noncomputable def PairingOn.vertexGraphTransportIso
    {L K V W : Type*}
    (P : PairingOn L) (e : L ≃ K)
    (vertex : L → V) (vertex' : K → W)
    (f : V ≃ W) (h : ∀ i, vertex' (e i) = f (vertex i)) :
    PairingOn.vertexGraph P vertex ≃g PairingOn.vertexGraph (P.transport e.symm) vertex' where
  toEquiv := f
  map_rel_iff' := by
    intro a b
    exact ((P.transport e.symm).vertexGraph_adj_iff_of_leg_inclusion P vertex' vertex
      f f.injective e h
      (fun i => by simp only [PairingOn.transport_partner, Equiv.symm_symm,
        Equiv.symm_apply_apply])
      (fun p _ _ => e.surjective p) a b).symm

/-- The vertex graph of the disjoint sum of two pairings is the disjoint graph sum
when incidence is given by the sum of the two incidence maps. -/
theorem PairingOn.vertexGraph_sumCongr {L K V W : Type*}
    (P : PairingOn L) (Q : PairingOn K) (leftVertex : L → V) (rightVertex : K → W) :
    (P.sumCongr Q).vertexGraph (Sum.map leftVertex rightVertex) =
      P.vertexGraph leftVertex ⊕g Q.vertexGraph rightVertex := by
  ext x y
  cases x <;> cases y <;> simp [PairingOn.vertexGraph, Sum.exists]

/-- Independent fiber pairings have no adjacency between different vertex fibers. -/
theorem PairingOn.vertexGraph_sigmaCongrRight_transport_adj_same_fiber
    {ι A U : Type*} {L V : ι → Type*}
    (P : ∀ b, PairingOn (L b)) (e : A ≃ Σ b, L b)
    (f : U ≃ Σ b, V b) (vertex : A → U) (localVertex : ∀ b, L b → V b)
    (hvertex : ∀ p, f (vertex p) = ⟨(e p).1, localVertex (e p).1 (e p).2⟩)
    {u v : U} (h : (((PairingOn.sigmaCongrRight P).transport e).vertexGraph vertex).Adj u v) :
    (f u).1 = (f v).1 := by
  obtain ⟨_, p, hp, hq⟩ := h
  have hsrc := congrArg Sigma.fst (hvertex p)
  have htar := congrArg Sigma.fst (hvertex (((PairingOn.sigmaCongrRight P).transport e).val p))
  rw [hp] at hsrc
  rw [hq] at htar
  exact hsrc.trans ((PairingOn.sigmaCongrRight_transport_partner_fst P e p).symm.trans htar.symm)

/-- Each local pairing graph embeds as an induced graph in the assembly of
independent fiber pairings. This needs only compatible incidence maps. -/
noncomputable def PairingOn.vertexGraphSigmaCongrRightTransportEmbedding
    {ι A U : Type*} {L V : ι → Type*}
    (P : ∀ b, PairingOn (L b)) (e : A ≃ Σ b, L b)
    (f : U ≃ Σ b, V b) (vertex : A → U) (localVertex : ∀ b, L b → V b)
    (hvertex : ∀ p, f (vertex p) = ⟨(e p).1, localVertex (e p).1 (e p).2⟩)
    (b : ι) :
    (P b).vertexGraph (localVertex b) ↪g
      ((PairingOn.sigmaCongrRight P).transport e).vertexGraph vertex where
  toFun u := f.symm ⟨b, u⟩
  inj' := by
    intro u v h
    exact eq_of_heq (Sigma.mk.inj_iff.mp (f.symm.injective h)).2
  map_rel_iff' := by
    intro u v
    have hv (c : ι) (p : L c) :
        vertex (e.symm ⟨c, p⟩) = f.symm ⟨c, localVertex c p⟩ := by
      apply f.injective
      rw [hvertex, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    exact (((PairingOn.sigmaCongrRight P).transport e).vertexGraph_adj_iff_of_leg_inclusion
      (P b) vertex (localVertex b) (fun w => f.symm ⟨b, w⟩)
      (fun _ _ h => eq_of_heq (Sigma.mk.inj_iff.mp (f.symm.injective h)).2)
      (fun p => e.symm ⟨b, p⟩) (hv b) (PairingOn.sigmaCongrRight_transport_partner P e b)
      (fun leg u h => by
        obtain ⟨⟨c, p⟩, rfl⟩ := e.symm.surjective leg
        rw [hv] at h
        have hcb : c = b := congrArg Sigma.fst (f.symm.injective h)
        subst c
        exact ⟨p, rfl⟩) u v).symm

/-- Local pairing graphs are preconnected exactly when the assembled graph
has reachability classes given by the prescribed vertex fibers. -/
theorem PairingOn.vertexGraph_sigmaCongrRight_transport_preconnected_iff
    {ι A U : Type*} {L V : ι → Type*}
    (P : ∀ b, PairingOn (L b)) (e : A ≃ Σ b, L b)
    (f : U ≃ Σ b, V b) (vertex : A → U) (localVertex : ∀ b, L b → V b)
    (h : ∀ p, f (vertex p) = ⟨(e p).1, localVertex (e p).1 (e p).2⟩) :
    (∀ b, ((P b).vertexGraph (localVertex b)).Preconnected) ↔
      ∀ u v, (((PairingOn.sigmaCongrRight P).transport e).vertexGraph vertex).Reachable u v ↔
        (f u).1 = (f v).1 := by
  let emb := PairingOn.vertexGraphSigmaCongrRightTransportEmbedding P e f vertex localVertex h
  have same (u v : U) := PairingOn.vertexGraph_sigmaCongrRight_transport_adj_same_fiber
    P e f vertex localVertex h (u := u) (v := v)
  constructor
  · exact fun hc => SimpleGraph.reachable_iff_same_fiber _ f same
      (fun b x y => (hc b x y).map (emb b).toHom)
  intro hr b u v
  apply SimpleGraph.reachable_of_closed_image (emb b) (emb b).injective
    (fun a c ha => (emb b).map_rel_iff.mp ha)
  · intro a z haz
    obtain ⟨⟨c, w⟩, rfl⟩ := f.symm.surjective z
    have hc := same _ _ haz
    change (f (f.symm ⟨b, a⟩)).1 = (f (f.symm ⟨c, w⟩)).1 at hc
    simp only [Equiv.apply_symm_apply] at hc
    subst c
    exact ⟨w, rfl⟩
  · exact (hr (f.symm ⟨b, u⟩) (f.symm ⟨b, v⟩)).2 (by simp only [Equiv.apply_symm_apply])

/-- The two incident vertices of a paired leg lie in the same connected component of the pairing
vertex graph. -/
theorem PairingOn.vertexGraph_reachable_partner {Leg Vertex : Type*}
    (pairing : PairingOn Leg) (vertexOfLeg : Leg → Vertex) (leg : Leg) :
    (PairingOn.vertexGraph pairing vertexOfLeg).Reachable
      (vertexOfLeg (pairing.val leg)) (vertexOfLeg leg) := by
  by_cases h : vertexOfLeg (pairing.val leg) = vertexOfLeg leg
  · rw [h]
  · exact SimpleGraph.Adj.reachable
      ⟨h, pairing.val leg, rfl, by rw [pairing.property.1]⟩

/-- Pairing a leg preserves the component of its incident vertex in any leg coordinates. -/
theorem PairingOn.componentPart_partner {L V : Type*} [Fintype V] [DecidableEq V]
    (P : PairingOn L) (f : L → V) {G : SimpleGraph V} (h : G = P.vertexGraph f) (p : L) :
    G.componentPartition.part (f (P.val p)) = G.componentPartition.part (f p) :=
  (G.componentPartition_part_eq_iff_reachable _ _).2 (h.symm ▸ P.vertexGraph_reachable_partner f p)

/-- A split that separates a union of vertex components from its complement
is respected by the pairs. No valence or finiteness condition is needed. -/
theorem PairingOn.isSplit_of_vertex_reachable_closed
    {A L R V : Type*} (P : PairingOn A) (vertex : A → V) (split : L ⊕ R ≃ A)
    (support : V → Prop)
    (hclosed : ∀ v w, support v → (P.vertexGraph vertex).Reachable v w → support w)
    (hleft : ∀ leg, (∃ i : L, split (Sum.inl i) = leg) ↔ support (vertex leg)) :
    P.IsSplit split := by
  intro i
  obtain ⟨j, hj⟩ := (hleft _).2 (hclosed _ _ ((hleft _).1 ⟨i, rfl⟩)
    (P.vertexGraph_reachable_partner vertex (split (Sum.inl i))).symm)
  exact ⟨j, hj.symm⟩

/-- The vertex graph after removing the unique pair containing `cut`.

Excluding both legs in the selected pair keeps any other pairs between the same
vertices intact, unlike deleting an edge from the simple `vertexGraph`. -/
noncomputable def PairingOn.vertexGraphWithoutPair
    {Leg Vertex : Type*} (pairing : PairingOn Leg) (vertexOfLeg : Leg → Vertex)
    (cut : Leg) : SimpleGraph Vertex where
  Adj v w := v ≠ w ∧
    ∃ leg : Leg,
      leg ≠ cut ∧ pairing.val leg ≠ cut ∧
        vertexOfLeg leg = v ∧
        vertexOfLeg (pairing.val leg) = w
  symm := ⟨by
    rintro v w ⟨hne, leg, hleg, hpartner, hv, hw⟩
    refine ⟨hne.symm, pairing.val leg, hpartner, ?_, hw, ?_⟩
    · rw [pairing.partner_partner]
      exact hleg
    · rw [pairing.partner_partner]
      exact hv⟩
  loopless := ⟨by
    rintro v ⟨hvv, -⟩
    exact hvv rfl⟩

/-- Cutting a single pair cannot introduce a new vertex adjacency. -/
theorem PairingOn.vertexGraphWithoutPair_le_vertexGraph
    {Leg Vertex : Type*} (pairing : PairingOn Leg) (vertexOfLeg : Leg → Vertex)
    (cut : Leg) :
    pairing.vertexGraphWithoutPair vertexOfLeg cut ≤ pairing.vertexGraph vertexOfLeg := by
  intro v w h
  rcases h with ⟨hne, leg, _, _, hv, hw⟩
  exact ⟨hne, leg, hv, hw⟩

/-- Removing a pair does not depend on which of its two legs represents it.
The statement is graph equality, so all subsequent connectivity tests inherit this invariance. -/
theorem PairingOn.vertexGraphWithoutPair_partner
    {Leg Vertex : Type*} (pairing : PairingOn Leg) (vertexOfLeg : Leg → Vertex)
    (cut : Leg) :
    pairing.vertexGraphWithoutPair vertexOfLeg (pairing.val cut) =
      pairing.vertexGraphWithoutPair vertexOfLeg cut := by
  have h (leg : Leg) : leg ≠ pairing.val cut ↔ pairing.val leg ≠ cut :=
    not_congr pairing.property.1.eq_iff.symm
  ext v w
  simp only [PairingOn.vertexGraphWithoutPair, h, pairing.partner_partner, and_left_comm]

/-- The original vertex graph is recovered by adjoining the edge underlying the removed
pair. This equality retains any parallel pairs in the cut graph and permits
reachability arguments via adjoining one simple edge. Deleting the projected
simple edge itself is not in general equivalent to deleting one partner orbit. -/
theorem PairingOn.vertexGraph_eq_withoutPair_sup_edge
    {Leg Vertex : Type*} (pairing : PairingOn Leg) (vertexOfLeg : Leg → Vertex)
    (cut : Leg) :
    pairing.vertexGraph vertexOfLeg =
      pairing.vertexGraphWithoutPair vertexOfLeg cut ⊔
        SimpleGraph.edge (vertexOfLeg cut)
          (vertexOfLeg (pairing.val cut)) := by
  refine le_antisymm ?_ (sup_le (pairing.vertexGraphWithoutPair_le_vertexGraph vertexOfLeg cut)
    ((SimpleGraph.edge_le_iff _).mpr ?_))
  · rintro v w ⟨hne, leg, rfl, rfl⟩
    rw [SimpleGraph.sup_adj, SimpleGraph.edge_adj]
    by_cases hleg : leg = cut
    · subst leg
      exact Or.inr ⟨Or.inl ⟨rfl, rfl⟩, hne⟩
    by_cases hp : pairing.val leg = cut
    · subst cut
      exact Or.inr ⟨Or.inr ⟨by rw [pairing.partner_partner], rfl⟩, hne⟩
    exact Or.inl ⟨hne, leg, hleg, hp, rfl, rfl⟩
  · by_cases h : vertexOfLeg cut = vertexOfLeg (pairing.val cut)
    · exact Or.inl h
    · exact Or.inr ⟨h, cut, rfl, rfl⟩

/-- In a preconnected half-edge graph, deleting one edge preserves preconnectedness
if and only if its endpoints remain reachable. This is the usual non-bridge
criterion (Diestel, *Graph Theory*, §1.4), applied to individual partner orbits,
not to edges of the projected simple graph. Loops and parallel edges are allowed. -/
theorem PairingOn.preconnected_withoutPair_iff_reachable_endpoints
    {Leg Vertex : Type*} (P : PairingOn Leg) (vertex : Leg → Vertex)
    (hconnected : (P.vertexGraph vertex).Preconnected) (cut : Leg) :
    (P.vertexGraphWithoutPair vertex cut).Preconnected ↔
      (P.vertexGraphWithoutPair vertex cut).Reachable
        (vertex cut) (vertex (P.val cut)) := by
  constructor
  · exact fun h => h _ _
  · intro hab u v
    rw [P.vertexGraph_eq_withoutPair_sup_edge vertex cut] at hconnected
    exact SimpleGraph.reachable_sup_edge_of_reachable
      (P.vertexGraphWithoutPair vertex cut) (vertex cut) (vertex (P.val cut)) hab
      (hconnected u v)

/-- The endpoints of any surviving pair remain connected after cutting another line. -/
theorem PairingOn.reachable_partner_withoutPair
    {Leg Vertex : Type*} (pairing : PairingOn Leg) (vertexOfLeg : Leg → Vertex)
    (cut leg : Leg)
    (hleg : leg ≠ cut) (hpartner : pairing.val leg ≠ cut) :
    (pairing.vertexGraphWithoutPair vertexOfLeg cut).Reachable
      (vertexOfLeg leg) (vertexOfLeg (pairing.val leg)) := by
  by_cases h : vertexOfLeg leg =
      vertexOfLeg (pairing.val leg)
  · rw [h]
  · exact SimpleGraph.Adj.reachable
      ⟨h, leg, hleg, hpartner, rfl, rfl⟩

/-- The full half-edge graph is preconnected and no edge whose two endpoints
satisfy `internal` is a bridge of the full graph. This is a restriction on the
edges eligible for deletion, not bridge-freeness of the induced subgraph on
internal vertices. Edges are individual partner orbits, so parallel edges are
not collapsed. For all vertices eligible, this is the preconnected analogue of
connected bridge-free (2-edge-connected) multigraphs, without nonemptiness. -/
def PairingOn.IsBridgeFreeOn {Leg Vertex : Type*} (P : PairingOn Leg)
    (vertex : Leg → Vertex) (internal : Vertex → Prop) : Prop :=
  (P.vertexGraph vertex).Preconnected ∧
    ∀ cut : Leg, (internal (vertex cut) ∧ internal (vertex (P.val cut))) →
      (P.vertexGraphWithoutPair vertex cut).Preconnected

open Classical in
/-- A component incident to precisely one end of a removed pair contains an odd
number of original legs. No restriction on the local vertex arities is needed. -/
theorem PairingOn.odd_card_legs_componentBlock_withoutPair
    {Leg Vertex : Type*} [Fintype Leg] [Fintype Vertex]
    (P : PairingOn Leg) (vertex : Leg → Vertex) (cut : Leg) (root : Vertex)
    (hends :
      let B := (P.vertexGraphWithoutPair vertex cut).componentPartition.part root
      (vertex cut ∈ B ∧ vertex (P.val cut) ∉ B) ∨
        (vertex (P.val cut) ∈ B ∧ vertex cut ∉ B)) :
    Odd (Fintype.card {leg : Leg //
      vertex leg ∈ (P.vertexGraphWithoutPair vertex cut).componentPartition.part root}) := by
  classical
  let G := P.vertexGraphWithoutPair vertex cut
  let B := G.componentPartition.part root
  let p : Leg → Prop := fun leg => vertex leg ∈ B
  letI : Unique {leg // p leg ∧ ¬ p (P.val leg)} := {
    default := ⟨P.facingLeg p cut, P.facingLeg_mem_and_partner_not_mem p cut hends⟩
    uniq := by
      intro i
      refine Subtype.ext (P.eq_facingLeg_of_mem p cut i.1 hends ?_ i.2.1)
      by_contra! h
      exact i.2.2 ((G.mem_componentPartition_part_iff_of_reachable root
        (P.reachable_partner_withoutPair vertex cut i.1 h.1
          (mt P.property.1.eq_iff.mp h.2))).mp i.2.1) }
  have hcard := P.card_mod_two_eq_card_boundary p
  simp only [← Nat.card_eq_fintype_card] at hcard ⊢
  exact Nat.odd_iff.mpr (hcard.trans (by rw [Nat.card_unique]))

open Classical in
/-- If every unmarked vertex has an even number of incident legs, a component
incident to one end of a removed pair must contain a marked vertex. -/
theorem PairingOn.exists_marked_mem_componentBlock_withoutPair
    {Leg Vertex : Type*} [Fintype Leg] [Fintype Vertex]
    (P : PairingOn Leg) (vertex : Leg → Vertex) (marked : Vertex → Prop)
    (heven : ∀ v, ¬ marked v → Even (Fintype.card {leg : Leg // vertex leg = v}))
    (cut : Leg) (root : Vertex)
    (hends :
      let B := (P.vertexGraphWithoutPair vertex cut).componentPartition.part root
      (vertex cut ∈ B ∧ vertex (P.val cut) ∉ B) ∨
        (vertex (P.val cut) ∈ B ∧ vertex cut ∉ B)) :
    ∃ v ∈ (P.vertexGraphWithoutPair vertex cut).componentPartition.part root, marked v := by
  classical
  let B := (P.vertexGraphWithoutPair vertex cut).componentPartition.part root
  have hodd := P.odd_card_legs_componentBlock_withoutPair vertex cut root hends
  change Odd (Fintype.card {leg : Leg // vertex leg ∈ B}) at hodd
  by_contra h
  apply Nat.not_even_iff_odd.mpr hodd
  rw [Fintype.card_subtype, ← Finset.sum_card_fiberwise_eq_card_filter Finset.univ B vertex]
  apply Finset.even_sum
  intro v hv
  rw [← Fintype.card_subtype]
  exact heven v (fun hmv => h ⟨v, hv, hmv⟩)

open Classical in
/-- In a preconnected pairing graph whose unmarked vertices have even leg
counts, a single-pair cut preserves preconnectedness exactly when all marked
vertices remain mutually reachable. Marking the external vertices recovers
the external-connectivity criterion for arbitrary even internal arities.
The finite leg set already covers every vertex by preconnectedness and the given cut. -/
theorem PairingOn.preconnected_withoutPair_iff_marked_connected
    {Leg Vertex : Type*} [Fintype Leg]
    (P : PairingOn Leg) (vertex : Leg → Vertex) (marked : Vertex → Prop)
    (heven : ∀ v, ¬ marked v → Even (Fintype.card {leg : Leg // vertex leg = v}))
    (hconnected : (P.vertexGraph vertex).Preconnected) (cut : Leg) :
    (P.vertexGraphWithoutPair vertex cut).Preconnected ↔
      ∀ u v, marked u → marked v → (P.vertexGraphWithoutPair vertex cut).Reachable u v := by
  classical
  have : Finite Vertex := by
    refine Finite.of_surjective vertex fun v => ?_
    by_cases h : v = vertex cut
    · exact ⟨cut, h.symm⟩
    obtain ⟨w⟩ := hconnected v (vertex cut)
    obtain ⟨-, l, hl, -⟩ := w.adj_snd (w.not_nil_of_ne h)
    exact ⟨l, hl⟩
  letI := Fintype.ofFinite Vertex
  constructor
  · intro h u v _ _
    exact h u v
  · intro h
    apply (P.preconnected_withoutPair_iff_reachable_endpoints vertex hconnected cut).2
    by_contra hsep
    let G := P.vertexGraphWithoutPair vertex cut
    let a := vertex cut
    let b := vertex (P.val cut)
    obtain ⟨u, hu, hmu⟩ := P.exists_marked_mem_componentBlock_withoutPair vertex marked heven cut a
      (Or.inl ⟨G.componentPartition.mem_part (Finset.mem_univ a),
        fun hm => hsep ((G.mem_componentPartition_part a b).1 hm).symm⟩)
    obtain ⟨v, hv, hmv⟩ := P.exists_marked_mem_componentBlock_withoutPair vertex marked heven cut b
      (Or.inr ⟨G.componentPartition.mem_part (Finset.mem_univ b),
        fun hm => hsep ((G.mem_componentPartition_part b a).1 hm)⟩)
    exact hsep (((G.mem_componentPartition_part a u).1 hu).symm.trans
      ((h u v hmu hmv).trans ((G.mem_componentPartition_part b v).1 hv)))

open Classical in
/-- In a connected two-terminal diagram with even arities elsewhere, a pair is
a bridge exactly when its removal separates the terminals. -/
theorem PairingOn.preconnected_withoutPair_iff_two_terminals
    {L V : Type*} [Fintype L] (P : PairingOn L) (vertex : L → V) (s t : V)
    (heven : ∀ v, v ≠ s → v ≠ t → Even (Fintype.card {l : L // vertex l = v}))
    (hc : (P.vertexGraph vertex).Preconnected) (cut : L) :
    (P.vertexGraphWithoutPair vertex cut).Preconnected ↔
      (P.vertexGraphWithoutPair vertex cut).Reachable s t := by
  refine ⟨fun h => h s t, fun h => ?_⟩
  apply (P.preconnected_withoutPair_iff_marked_connected vertex (fun v => v = s ∨ v = t)
    (fun v hv => heven v (fun hs => hv (.inl hs)) (fun ht => hv (.inr ht))) hc cut).2
  rintro _ _ (rfl | rfl) (rfl | rfl)
  · exact .refl _
  · exact h
  · exact h.symm
  · exact .refl _

open Classical in
/-- The first internal bridge splits a reducible two-terminal diagram into the
source block and a connected remainder. The source block is canonical: it consists
of exactly the vertices reachable from the source after every single internal cut.
Even after the first bridge is removed these paths can stay inside the block.
The cut is a partner orbit, so either representative leg gives the same split. -/
theorem PairingOn.exists_first_internal_bridge
    {L V : Type*} [Fintype L] (P : PairingOn L) (vertex : L → V)
    (internal : V → Prop) (s t : V)
    (heven : ∀ v, v ≠ s → v ≠ t → Even (Fintype.card {l : L // vertex l = v}))
    (hc : (P.vertexGraph vertex).Preconnected) (hred : ¬ P.IsBridgeFreeOn vertex internal) :
    ∃ cut : L, internal (vertex cut) ∧ internal (vertex (P.val cut)) ∧
      let H := P.vertexGraphWithoutPair vertex cut
      ¬ H.Reachable s t ∧
      (∀ l, ¬ H.Reachable (vertex l) (vertex (P.val l)) ↔ l = cut ∨ P.val l = cut) ∧
      (∀ v, ¬ H.Reachable s v ↔ H.Reachable t v) ∧
      (∀ v, H.Reachable s v ↔ ∀ l : L, internal (vertex l) → internal (vertex (P.val l)) →
        (P.vertexGraphWithoutPair vertex l).Reachable s v) ∧
      ∀ l : L, internal (vertex l) → internal (vertex (P.val l)) →
        ∀ v, H.Reachable s v → (H ⊓ P.vertexGraphWithoutPair vertex l).Reachable s v := by
  classical
  let G := P.vertexGraphWithoutPair vertex
  let cuts := Finset.univ.filter fun l : L =>
    internal (vertex l) ∧ internal (vertex (P.val l)) ∧ ¬ (G l).Reachable s t
  have mem (l : L) : l ∈ cuts ↔
      internal (vertex l) ∧ internal (vertex (P.val l)) ∧ ¬ (G l).Reachable s t := by
    simp [cuts]
  have nonempty : cuts.Nonempty := by
    by_contra h
    refine hred ⟨hc, fun l hl => (P.preconnected_withoutPair_iff_two_terminals
      vertex s t heven hc l).2 ?_⟩
    exact Classical.byContradiction fun hn => h ⟨l, (mem l).2 ⟨hl.1, hl.2, hn⟩⟩
  let side := fun l : L => {v | (G l).Reachable s v}
  obtain ⟨c, hcut, hmin⟩ := Finset.exists_minimalFor side cuts nonempty
  obtain ⟨hi, hj, hsep⟩ := (mem c).1 hcut
  have least (l : L) (hl : internal (vertex l)) (hr : internal (vertex (P.val l))) :
      ∀ v, (G c).Reachable s v → (G l).Reachable s v := by
    by_cases h : (G l).Reachable s t
    · exact fun v _ => (P.preconnected_withoutPair_iff_two_terminals vertex s t heven hc l).2 h s v
    have hn := SimpleGraph.separating_edge_sides_nested hc
      (P.vertexGraph_eq_withoutPair_sup_edge vertex c)
      (P.vertexGraph_eq_withoutPair_sup_edge vertex l) hsep h
    rcases hn with hsub | hsub
    · exact fun _ hv => hsub hv
    exact fun _ hv => hmin ((mem l).2 ⟨hl, hr, h⟩) hsub hv
  have hbridge : ¬ (G c).Reachable (vertex c) (vertex (P.val c)) :=
    fun h => hsep ((P.preconnected_withoutPair_iff_reachable_endpoints vertex hc c).2 h s t)
  refine ⟨c, hi, hj, hsep, ?_, ?_, ?_, ?_⟩
  · intro l
    constructor
    · intro hn
      exact or_iff_not_imp_left.mpr fun h => Classical.byContradiction fun h' =>
        hn (P.reachable_partner_withoutPair vertex c l h h')
    · rintro (rfl | h)
      · exact hbridge
      · rw [h]
        intro hr
        apply hbridge
        have partner : P.val c = l := by rw [← h, P.partner_partner]
        rw [partner]
        exact hr.symm
  · intro v
    have cover := SimpleGraph.reachable_or_reachable_of_sup_edge (a := vertex c) (b := vertex (P.val c))
      ((P.vertexGraph_eq_withoutPair_sup_edge vertex c) ▸ hc) hsep v
    exact ⟨cover.resolve_left, fun ht hs => hsep (hs.trans ht.symm)⟩
  · exact fun v => ⟨fun hv l hl hr => least l hl hr v hv, fun h => h c hi hj⟩
  · intro l hl hr v hv
    exact SimpleGraph.reachable_inf_of_sup_edge (P.vertexGraph_eq_withoutPair_sup_edge vertex c)
      (P.vertexGraphWithoutPair_le_vertexGraph vertex l) hbridge hv (least l hl hr v hv)

end Combinatorics
