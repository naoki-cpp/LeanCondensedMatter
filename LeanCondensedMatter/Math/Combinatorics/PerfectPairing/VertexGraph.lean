import LeanCondensedMatter.Math.Combinatorics.PerfectPairing.Split
import LeanCondensedMatter.Math.Combinatorics.PerfectPairing.Core
import Mathlib.Combinatorics.SimpleGraph.Sum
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

end Combinatorics
