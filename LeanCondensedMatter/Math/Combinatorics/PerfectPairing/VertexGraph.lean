import LeanCondensedMatter.Math.Combinatorics.PerfectPairing.Split
import LeanCondensedMatter.Math.Combinatorics.PerfectPairing.Core
import Mathlib.Combinatorics.SimpleGraph.Sum
import Mathlib.Combinatorics.SimpleGraph.Operations
import LeanCondensedMatter.Math.Combinatorics.SetPartition.GraphComponents

set_option linter.style.header false

/-!
# Vertex graphs induced by perfect pairings

A perfect pairing of arbitrarily indexed legs induces a simple graph on any chosen vertex type once every
leg is assigned to its incident vertex. Two distinct vertices are adjacent exactly when some paired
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
noncomputable def PairingOn.vertexGraph_sigmaCongrRight_transportEmbedding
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
  constructor
  · rintro ⟨hvw, leg, hleg, hpartner, hv, hw⟩
    refine ⟨hvw, leg, ?_, ?_, hv, hw⟩
    · intro heq
      exact hpartner (congrArg pairing.partner heq)
    · intro heq
      apply hleg
      calc
        leg = pairing.partner (pairing.partner leg) :=
          (pairing.partner_involutive leg).symm
        _ = pairing.partner cut := by rw [heq]
  · rintro ⟨hvw, leg, hleg, hpartner, hv, hw⟩
    refine ⟨hvw, leg, ?_, ?_, hv, hw⟩
    · intro heq
      apply hpartner
      rw [heq, pairing.partner_involutive cut]
    · intro heq
      exact hleg (pairing.partner.injective heq)

/-- The original vertex graph is recovered by adjoining the edge underlying the removed
pair. This equality retains any parallel pairs in the cut graph and lets
standard `SimpleGraph` edge-deletion and bridge theory be used downstream. -/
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
    · rcases hremaining with ⟨hne, leg, _, _, hv, hw⟩
      exact ⟨hne, leg, hv, hw⟩
    · obtain ⟨hh, hne⟩ := (SimpleGraph.edge_adj _ _ _ _).1 hedge
      rcases hh with ⟨hv, hw⟩ | ⟨hv, hw⟩
      · exact ⟨hne, cut, hv.symm, hw.symm⟩
      · refine ⟨hne, pairing.partner cut, hv.symm, ?_⟩
        rw [pairing.partner_involutive cut]
        exact hw.symm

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

end Combinatorics
