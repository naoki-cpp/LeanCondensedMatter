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
See M. Polyak, *Feynman diagrams for pedestrians and mathematicians*, §2.4,
https://arxiv.org/abs/math/0406251. The construction here is its underlying simple graph.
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
    vertexOfLeg leg = v ∧ vertexOfLeg (pairing.partner leg) = w
  symm := ⟨by
    rintro v w ⟨hvw, leg, hv, hw⟩
    refine ⟨hvw.symm, pairing.partner leg, hw, ?_⟩
    rw [pairing.partner_involutive leg, hv]⟩
  loopless := ⟨by
    rintro v ⟨hvv, -⟩
    exact hvv rfl⟩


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
    have hpartner (i : L) :
        (P.transport e.symm).partner (e i) = e (P.partner i) := by
      simp only [PairingOn.transport_partner, Equiv.symm_symm,
        Equiv.symm_apply_apply]
    constructor
    · rintro ⟨hne, leg, hleg, hpair⟩
      obtain ⟨i, rfl⟩ := e.surjective leg
      rw [h i] at hleg
      rw [hpartner i, h (P.partner i)] at hpair
      exact ⟨fun hab => hne (congrArg f hab), i,
        f.injective hleg, f.injective hpair⟩
    · rintro ⟨hne, i, hi, hj⟩
      refine ⟨fun hab => hne (f.injective hab), e i, ?_, ?_⟩
      · rw [h i, hi]
      · rw [hpartner i, h (P.partner i), hj]

/-- Splitting the legs of a pairing induces a disjoint sum of vertex graphs when the
incidence maps identify the two vertex sectors with disjoint summands. -/
noncomputable def PairingOn.vertexGraphOfSplitIso
    {L K J V W U : Type*}
    (e : L ⊕ K ≃ J) (P : PairingOn L) (Q : PairingOn K)
    (leftVertex : L → V) (rightVertex : K → W)
    (vertexEquiv : V ⊕ W ≃ U) (vertexOfLeg : J → U)
    (hleft : ∀ i, vertexOfLeg (e (Sum.inl i)) =
      vertexEquiv (Sum.inl (leftVertex i)))
    (hright : ∀ i, vertexOfLeg (e (Sum.inr i)) =
      vertexEquiv (Sum.inr (rightVertex i))) :
    (PairingOn.vertexGraph P leftVertex ⊕g PairingOn.vertexGraph Q rightVertex) ≃g
      PairingOn.vertexGraph (PairingOn.ofSplit e P Q) vertexOfLeg where
  toEquiv := vertexEquiv
  map_rel_iff' := by
    intro x y
    constructor
    · rintro ⟨hne, leg, hx, hy⟩
      obtain ⟨z, rfl⟩ := e.surjective leg
      cases z with
      | inl i =>
          rw [hleft] at hx
          rw [PairingOn.ofSplit_partner_inl, hleft] at hy
          have hx' : x = Sum.inl (leftVertex i) :=
            (vertexEquiv.injective hx).symm
          have hy' : y = Sum.inl (leftVertex (P.partner i)) :=
            (vertexEquiv.injective hy).symm
          subst x
          subst y
          change (PairingOn.vertexGraph P leftVertex).Adj _ _
          refine ⟨?_, i, rfl, rfl⟩
          intro hxy
          exact hne (congrArg vertexEquiv (congrArg Sum.inl hxy))
      | inr i =>
          rw [hright] at hx
          rw [PairingOn.ofSplit_partner_inr, hright] at hy
          have hx' : x = Sum.inr (rightVertex i) :=
            (vertexEquiv.injective hx).symm
          have hy' : y = Sum.inr (rightVertex (Q.partner i)) :=
            (vertexEquiv.injective hy).symm
          subst x
          subst y
          change (PairingOn.vertexGraph Q rightVertex).Adj _ _
          refine ⟨?_, i, rfl, rfl⟩
          intro hxy
          exact hne (congrArg vertexEquiv (congrArg Sum.inr hxy))
    · cases x with
      | inl x =>
          cases y with
          | inl y =>
              intro hadj
              obtain ⟨hne, i, hi, hj⟩ := hadj
              refine ⟨?_, e (Sum.inl i), ?_, ?_⟩
              · intro heq
                exact hne (Sum.inl.inj (vertexEquiv.injective heq))
              · rw [hleft, hi]
              · rw [PairingOn.ofSplit_partner_inl, hleft, hj]
          | inr y =>
              intro hadj
              cases hadj
      | inr x =>
          cases y with
          | inl y =>
              intro hadj
              cases hadj
          | inr y =>
              intro hadj
              obtain ⟨hne, i, hi, hj⟩ := hadj
              refine ⟨?_, e (Sum.inr i), ?_, ?_⟩
              · intro heq
                exact hne (Sum.inr.inj (vertexEquiv.injective heq))
              · rw [hright, hi]
              · rw [PairingOn.ofSplit_partner_inr, hright, hj]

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
  have htar := congrArg Sigma.fst (hvertex (((PairingOn.sigmaCongrRight P).transport e).partner p))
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
    have hp (c : ι) (p : L c) :
        ((PairingOn.sigmaCongrRight P).transport e).partner (e.symm ⟨c, p⟩) =
          e.symm ⟨c, (P c).partner p⟩ := by
      rw [PairingOn.transport_partner, Equiv.apply_symm_apply,
        PairingOn.sigmaCongrRight_partner]
    constructor
    · rintro ⟨hne, leg, hsrc, htar⟩
      obtain ⟨⟨c, p⟩, rfl⟩ := e.symm.surjective leg
      rw [hv] at hsrc
      have hs := f.symm.injective hsrc
      have hcb : c = b := congrArg Sigma.fst hs
      subst c
      rw [hp, hv] at htar
      exact ⟨fun h => hne (congrArg (fun w => f.symm ⟨b, w⟩) h), p,
        eq_of_heq (Sigma.mk.inj_iff.mp hs).2,
        eq_of_heq (Sigma.mk.inj_iff.mp (f.symm.injective htar)).2⟩
    · rintro ⟨hne, p, hsrc, htar⟩
      refine ⟨fun h => hne (eq_of_heq (Sigma.mk.inj_iff.mp (f.symm.injective h)).2),
        e.symm ⟨b, p⟩, ?_, ?_⟩
      · rw [hv, hsrc]
        rfl
      · rw [hp, hv, htar]
        rfl

/-- The two incident vertices of a paired leg lie in the same connected component of the pairing
vertex graph. -/
theorem PairingOn.vertexGraph_reachable_partner {Leg Vertex : Type*}
    (pairing : PairingOn Leg) (vertexOfLeg : Leg → Vertex) (leg : Leg) :
    (PairingOn.vertexGraph pairing vertexOfLeg).Reachable
      (vertexOfLeg (pairing.partner leg)) (vertexOfLeg leg) := by
  by_cases h : vertexOfLeg (pairing.partner leg) = vertexOfLeg leg
  · rw [h]
  · exact SimpleGraph.Adj.reachable
      ⟨h, pairing.partner leg, rfl, by rw [pairing.partner_involutive]⟩


/-- Paired legs determine the same connected-component block in the induced vertex graph. -/
theorem PairingOn.vertexGraph_componentBlock_partner {Leg Vertex : Type*}
    [DecidableEq Vertex] [Fintype Vertex]
    (pairing : PairingOn Leg) (vertexOfLeg : Leg → Vertex) (leg : Leg) :
    (PairingOn.vertexGraph pairing vertexOfLeg).componentBlock (vertexOfLeg leg) =
      (PairingOn.vertexGraph pairing vertexOfLeg).componentBlock
        (vertexOfLeg (pairing.partner leg)) :=
  (PairingOn.vertexGraph pairing vertexOfLeg).componentBlock_eq_of_reachable
    (PairingOn.vertexGraph_reachable_partner pairing vertexOfLeg leg).symm

/-- Paired legs determine the same ambient component block when the induced graph is on a finite
subtype. -/
theorem PairingOn.vertexGraph_componentBlockOn_partner
    {Leg α : Type*} [DecidableEq α] {s : Finset α}
    (pairing : PairingOn Leg) (vertexOfLeg : Leg → ↥s) (leg : Leg) :
    (PairingOn.vertexGraph pairing vertexOfLeg).componentBlockOn (vertexOfLeg leg) =
      (PairingOn.vertexGraph pairing vertexOfLeg).componentBlockOn
        (vertexOfLeg (pairing.partner leg)) :=
  (PairingOn.vertexGraph pairing vertexOfLeg).componentBlockOn_eq_of_reachable
    (PairingOn.vertexGraph_reachable_partner pairing vertexOfLeg leg).symm

/-- The vertex graph after removing the unique pair containing `cut`.

Excluding both legs in the selected pair keeps any other pairs between the same
vertices intact, unlike deleting an edge from the simple `vertexGraph`. -/
noncomputable def PairingOn.vertexGraphWithoutPair
    {Leg Vertex : Type*} (pairing : PairingOn Leg) (vertexOfLeg : Leg → Vertex)
    (cut : Leg) : SimpleGraph Vertex where
  Adj v w := v ≠ w ∧
    ∃ leg : Leg,
      leg ≠ cut ∧ pairing.partner leg ≠ cut ∧
        vertexOfLeg leg = v ∧
        vertexOfLeg (pairing.partner leg) = w
  symm := ⟨by
    rintro v w ⟨hne, leg, hleg, hpartner, hv, hw⟩
    refine ⟨hne.symm, pairing.partner leg, hpartner, ?_, hw, ?_⟩
    · rw [pairing.partner_involutive leg]
      exact hleg
    · rw [pairing.partner_involutive leg]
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
    pairing.vertexGraphWithoutPair vertexOfLeg (pairing.partner cut) =
      pairing.vertexGraphWithoutPair vertexOfLeg cut := by
  apply SimpleGraph.ext
  funext v w
  apply propext
  have h (leg : Leg) : leg ≠ pairing.partner cut ↔ pairing.partner leg ≠ cut := by
    constructor
    · intro hn he
      exact hn (pairing.partner.injective (he.trans (pairing.partner_partner cut).symm))
    · intro hn he
      exact hn (by rw [he, pairing.partner_partner])
  constructor
  · rintro ⟨hne, leg, hl, hp, hv, hw⟩
    exact ⟨hne, leg, fun he => hp (congrArg pairing.partner he), (h leg).mp hl, hv, hw⟩
  · rintro ⟨hne, leg, hl, hp, hv, hw⟩
    exact ⟨hne, leg, (h leg).mpr hp, fun he => hl (pairing.partner.injective he), hv, hw⟩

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
          (vertexOfLeg (pairing.partner cut)) := by
  apply SimpleGraph.ext
  funext v w
  apply propext
  simp only [SimpleGraph.sup_adj]
  constructor
  · rintro ⟨hne, leg, hv, hw⟩
    by_cases hleg : leg = cut
    · right
      subst leg
      exact (SimpleGraph.edge_adj _ _ _ _).2
        ⟨Or.inl ⟨hv.symm, hw.symm⟩, hne⟩
    · by_cases hpartner : pairing.partner leg = cut
      · right
        have hlegEq : leg = pairing.partner cut := by
          calc
            leg = pairing.partner (pairing.partner leg) :=
              (pairing.partner_involutive leg).symm
            _ = pairing.partner cut := congrArg pairing.partner hpartner
        exact (SimpleGraph.edge_adj _ _ _ _).2
          ⟨Or.inr ⟨hv.symm.trans (congrArg vertexOfLeg hlegEq),
            hw.symm.trans (congrArg vertexOfLeg hpartner)⟩, hne⟩
      · left
        exact ⟨hne, leg, hleg, hpartner, hv, hw⟩
  · rintro (hremaining | hedge)
    · exact pairing.vertexGraphWithoutPair_le_vertexGraph vertexOfLeg cut hremaining
    · obtain ⟨hh, hne⟩ := (SimpleGraph.edge_adj _ _ _ _).1 hedge
      rcases hh with ⟨hv, hw⟩ | ⟨hv, hw⟩
      · exact ⟨hne, cut, hv.symm, hw.symm⟩
      · refine ⟨hne, pairing.partner cut, hv.symm, ?_⟩
        rw [pairing.partner_involutive cut]
        exact hw.symm

/-- In a preconnected half-edge graph, deleting one edge preserves preconnectedness
if and only if its endpoints remain reachable. This is the usual non-bridge
criterion (Diestel, *Graph Theory*, §1.4), applied to individual partner orbits,
not to edges of the projected simple graph. Loops and parallel edges are allowed. -/
theorem PairingOn.preconnected_withoutPair_iff_reachable_endpoints
    {Leg Vertex : Type*} (P : PairingOn Leg) (vertex : Leg → Vertex)
    (hconnected : (P.vertexGraph vertex).Preconnected) (cut : Leg) :
    (P.vertexGraphWithoutPair vertex cut).Preconnected ↔
      (P.vertexGraphWithoutPair vertex cut).Reachable
        (vertex cut) (vertex (P.partner cut)) := by
  constructor
  · exact fun h => h _ _
  · intro hab u v
    apply SimpleGraph.reachable_sup_edge_of_reachable
      (P.vertexGraphWithoutPair vertex cut) (vertex cut) (vertex (P.partner cut)) hab
    have huv := hconnected u v
    rw [P.vertexGraph_eq_withoutPair_sup_edge vertex cut] at huv
    exact huv

/-- The endpoints of any surviving pair remain connected after cutting another line. -/
theorem PairingOn.reachable_partner_withoutPair
    {Leg Vertex : Type*} (pairing : PairingOn Leg) (vertexOfLeg : Leg → Vertex)
    (cut leg : Leg)
    (hleg : leg ≠ cut) (hpartner : pairing.partner leg ≠ cut) :
    (pairing.vertexGraphWithoutPair vertexOfLeg cut).Reachable
      (vertexOfLeg leg) (vertexOfLeg (pairing.partner leg)) := by
  by_cases h : vertexOfLeg leg =
      vertexOfLeg (pairing.partner leg)
  · rw [h]
  · exact SimpleGraph.Adj.reachable
      ⟨h, leg, hleg, hpartner, rfl, rfl⟩

/-- Cutting a pair that crosses a vertex domain does not change the graph induced
on that domain. Parallel pairs and loops are allowed in the incidence data. -/
theorem PairingOn.vertexGraphWithoutPair_adj_iff_of_boundary
    {Leg Vertex : Type*} (P : PairingOn Leg) (vertexOfLeg : Leg → Vertex)
    (p : Vertex → Prop) (cut : Leg)
    (hcut : (p (vertexOfLeg cut) ∧ ¬ p (vertexOfLeg (P.partner cut))) ∨
      (p (vertexOfLeg (P.partner cut)) ∧ ¬ p (vertexOfLeg cut)))
    {u v : Vertex} (hu : p u) (hv : p v) :
    (P.vertexGraphWithoutPair vertexOfLeg cut).Adj u v ↔
      (P.vertexGraph vertexOfLeg).Adj u v := by
  constructor
  · intro h
    exact P.vertexGraphWithoutPair_le_vertexGraph vertexOfLeg cut h
  · rintro ⟨hne, leg, hl, hp⟩
    obtain ⟨he, hpe⟩ := P.ne_pair_of_mem_of_boundary
      (fun i => p (vertexOfLeg i)) cut leg hcut
      (hl.symm ▸ hu) (hp.symm ▸ hv)
    exact ⟨hne, leg, he, hpe, hl, hp⟩

/-- A lift of the legs incident to a vertex domain induces a graph homomorphism
when it preserves incidence and the partner of every pair internal to that domain.
Boundary legs may be paired differently in the target. -/
noncomputable def PairingOn.vertexGraphInduceHom
    {L K V W : Type*} (P : PairingOn L) (Q : PairingOn K)
    (vertex : L → V) (vertex' : K → W) (s : Set V)
    (f : s → W) (hf : Function.Injective f)
    (lift : {i : L // vertex i ∈ s} → K)
    (hvertex : ∀ i, vertex' (lift i) = f ⟨vertex i.1, i.2⟩)
    (hpartner : ∀ (i : {i : L // vertex i ∈ s}) (hp : vertex (P.partner i.1) ∈ s),
      Q.partner (lift i) = lift ⟨P.partner i.1, hp⟩) :
    SimpleGraph.induce s (P.vertexGraph vertex) →g Q.vertexGraph vertex' where
  toFun := f
  map_rel' := by
    intro u v h
    change (P.vertexGraph vertex).Adj u.1 v.1 at h
    obtain ⟨hne, i, hi, hj⟩ := h
    have hi' : vertex i ∈ s := hi.symm ▸ u.2
    have hj' : vertex (P.partner i) ∈ s := hj.symm ▸ v.2
    refine ⟨fun he => hne (congrArg Subtype.val (hf he)), lift ⟨i, hi'⟩, ?_, ?_⟩
    · exact (hvertex ⟨i, hi'⟩).trans (congrArg f (Subtype.ext hi))
    · rw [hpartner ⟨i, hi'⟩ hj']
      exact (hvertex ⟨P.partner i, hj'⟩).trans (congrArg f (Subtype.ext hj))

/-- The full half-edge graph is preconnected and no edge whose two endpoints
satisfy `internal` is a bridge of the full graph. This is a restriction on the
edges eligible for deletion, not bridge-freeness of the induced subgraph on
internal vertices. Edges are individual partner orbits, so parallel edges are
not collapsed. For all vertices eligible, this is the preconnected analogue of
connected bridge-free (2-edge-connected) multigraphs, without nonemptiness. -/
def PairingOn.IsBridgeFreeOn {Leg Vertex : Type*} (P : PairingOn Leg)
    (vertex : Leg → Vertex) (internal : Vertex → Prop) : Prop :=
  (P.vertexGraph vertex).Preconnected ∧
    ∀ cut : Leg, (internal (vertex cut) ∧ internal (vertex (P.partner cut))) →
      (P.vertexGraphWithoutPair vertex cut).Preconnected

open Classical in
/-- A component incident to precisely one end of a removed pair contains an odd
number of original legs. No restriction on the local vertex arities is needed. -/
theorem PairingOn.odd_card_legs_componentBlock_withoutPair
    {Leg Vertex : Type*} [Fintype Leg] [Fintype Vertex]
    (P : PairingOn Leg) (vertex : Leg → Vertex) (cut : Leg) (root : Vertex)
    (hends :
      let B := (P.vertexGraphWithoutPair vertex cut).componentBlock root
      (vertex cut ∈ B ∧ vertex (P.partner cut) ∉ B) ∨
        (vertex (P.partner cut) ∈ B ∧ vertex cut ∉ B)) :
    Odd (Fintype.card {leg : Leg //
      vertex leg ∈ (P.vertexGraphWithoutPair vertex cut).componentBlock root}) := by
  classical
  let G := P.vertexGraphWithoutPair vertex cut
  let B := G.componentBlock root
  let p : Leg → Prop := fun leg => vertex leg ∈ B
  have hm (leg : Leg) (hl : leg ≠ cut) (hp : P.partner leg ≠ cut) :
      p leg ↔ p (P.partner leg) := by
    have hr := P.reachable_partner_withoutPair vertex cut leg hl hp
    simp only [p, B, G.mem_componentBlock]
    exact ⟨fun h => hr.symm.trans h, fun h => hr.trans h⟩
  let x : {leg // p leg ∧ ¬ p (P.partner leg)} :=
    ⟨P.facingLeg p cut, P.facingLeg_mem_and_partner_not_mem p cut hends⟩
  have hx (i : {leg // p leg ∧ ¬ p (P.partner leg)}) : i = x := by
    apply Subtype.ext
    apply P.eq_facingLeg_of_mem p cut i.1 hends _ i.2.1
    by_cases hi : i.1 = cut
    · exact Or.inl hi
    · right
      by_contra hj
      have hp : P.partner i.1 ≠ cut := by
        intro he
        exact hj (by rw [← he, P.partner_partner])
      exact i.2.2 ((hm i.1 hi hp).1 i.2.1)
  letI : Unique {leg // p leg ∧ ¬ p (P.partner leg)} :=
    { default := x, uniq := hx }
  have hboundary : Fintype.card {i : Leg // p i ∧ ¬ p (P.partner i)} = 1 :=
    Fintype.card_unique
  have hcard := P.card_mod_two_eq_card_boundary p
  -- Use intrinsic cardinalities, independent of the decidable predicates
  -- chosen by the two subtype enumerations.
  simp only [← Nat.card_eq_fintype_card] at hboundary hcard ⊢
  change Odd (Nat.card {i : Leg // p i})
  exact ⟨Nat.card {i : Leg // p i} / 2, by omega⟩

open Classical in
/-- If every unmarked vertex has an even number of incident legs, a component
incident to one end of a removed pair must contain a marked vertex. -/
theorem PairingOn.exists_marked_vertex_of_cut
    {Leg Vertex : Type*} [Fintype Leg] [Fintype Vertex]
    (P : PairingOn Leg) (vertex : Leg → Vertex) (marked : Vertex → Prop)
    (heven : ∀ v, ¬ marked v → Even (Fintype.card {leg : Leg // vertex leg = v}))
    (cut : Leg) (root : Vertex)
    (hends :
      let B := (P.vertexGraphWithoutPair vertex cut).componentBlock root
      (vertex cut ∈ B ∧ vertex (P.partner cut) ∉ B) ∨
        (vertex (P.partner cut) ∈ B ∧ vertex cut ∉ B)) :
    ∃ v ∈ (P.vertexGraphWithoutPair vertex cut).componentBlock root, marked v := by
  classical
  let B := (P.vertexGraphWithoutPair vertex cut).componentBlock root
  have hodd := P.odd_card_legs_componentBlock_withoutPair vertex cut root hends
  change Odd (Fintype.card {leg : Leg // vertex leg ∈ B}) at hodd
  by_contra h
  have hnot (v : ↥B) : ¬ marked v.1 := fun hv => h ⟨v.1, v.2, hv⟩
  let S : Finset Leg := Finset.univ.filter (fun leg => vertex leg ∈ B)
  have hcard := Finset.card_eq_sum_card_fiberwise (f := vertex) (s := S) (t := B)
    (by intro leg hleg; exact (Finset.mem_filter.mp hleg).2)
  have hdvd : 2 ∣ S.card := by
    rw [hcard]
    apply Finset.dvd_sum
    intro v hv
    have hfiber : S.filter (fun leg => vertex leg = v) =
        Finset.univ.filter (fun leg => vertex leg = v) := by
      ext leg
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · exact And.right
      · intro h
        exact ⟨h.symm ▸ hv, h⟩
    rw [hfiber, ← Fintype.card_subtype]
    exact even_iff_two_dvd.mp (heven v (hnot ⟨v, hv⟩))
  have hs : Fintype.card {leg : Leg // vertex leg ∈ B} = S.card :=
    Fintype.card_subtype _
  rw [← hs, ← even_iff_two_dvd] at hdvd
  exact (Nat.not_even_iff_odd.mpr hodd) hdvd

open Classical in
/-- In a preconnected pairing graph whose unmarked vertices have even leg
counts, a single-pair cut preserves preconnectedness exactly when all marked
vertices remain mutually reachable. Marking the external vertices recovers
the external-connectivity criterion for arbitrary even internal arities. -/
theorem PairingOn.preconnected_withoutPair_iff_marked_connected
    {Leg Vertex : Type*} [Fintype Leg] [Finite Vertex]
    (P : PairingOn Leg) (vertex : Leg → Vertex) (marked : Vertex → Prop)
    (heven : ∀ v, ¬ marked v → Even (Fintype.card {leg : Leg // vertex leg = v}))
    (hconnected : (P.vertexGraph vertex).Preconnected) (cut : Leg) :
    (P.vertexGraphWithoutPair vertex cut).Preconnected ↔
      ∀ u v, marked u → marked v → (P.vertexGraphWithoutPair vertex cut).Reachable u v := by
  classical
  letI := Fintype.ofFinite Vertex
  constructor
  · intro h u v _ _
    exact h u v
  · intro h
    by_contra hn
    let G := P.vertexGraphWithoutPair vertex cut
    let a := vertex cut
    let b := vertex (P.partner cut)
    have hsep : ¬ G.Reachable a b :=
      fun hab => hn ((P.preconnected_withoutPair_iff_reachable_endpoints vertex hconnected cut).2 hab)
    obtain ⟨u, hu, hmu⟩ := P.exists_marked_vertex_of_cut vertex marked heven cut a
      (Or.inl ⟨G.self_mem_componentBlock a,
        fun hm => hsep ((G.mem_componentBlock a b).1 hm).symm⟩)
    obtain ⟨v, hv, hmv⟩ := P.exists_marked_vertex_of_cut vertex marked heven cut b
      (Or.inr ⟨G.self_mem_componentBlock b,
        fun hm => hsep ((G.mem_componentBlock b a).1 hm)⟩)
    exact hsep (((G.mem_componentBlock a u).1 hu).symm.trans
      ((h u v hmu hmv).trans ((G.mem_componentBlock b v).1 hv)))

end Combinatorics
