import LeanCondensedMatter.SecondQuantization.Common.Diagrammatics.TwoPoint.Core.IntervalPairing

set_option linter.style.header false

/-!
# Connectivity of cut-interval blocks

The two replacement external vertices of an interval block are each
attached to an interaction vertex. The full external connectivity and
1PI statements require further graph-level arguments.
-/

namespace SecondQuantization
namespace Common

variable {ExternalLabel InternalLabel : Type*} {N : ℕ} {S : Finset (Fin N)}

/-- Each replacement external vertex is adjacent to an interaction vertex
in the standalone interval block, not to the other external vertex. -/
theorem ExternalInsertionDiagram.intervalBlock_external_adjacent_interaction
    (d : ExternalInsertionDiagram ExternalLabel InternalLabel 1 N S)
    (boundaryLabels : Fin 2 → ExternalLabel)
    (earlier later : Fin (2 * (2 * S.card + 1)))
    (hsepLater : ¬ (d.vertexGraphWithoutPropagator later).Reachable
      (Sum.inl (0 : Fin 2)) (Sum.inl (1 : Fin 2)))
    (hEarlier : d.HasIntervalBoundaryEndpoint earlier later earlier)
    (hLater : d.HasIntervalBoundaryEndpoint earlier later later)
    (hne : earlier ≠ later)
    (hpne : d.pairing.partner earlier ≠ later)
    (i : Fin 2) :
    ∃ v : ↥(interactionSector (d.verticesBetweenCuts earlier later)),
      (d.intervalBlock boundaryLabels earlier later hsepLater
        hEarlier hLater hne hpne).vertexGraph.Adj (Sum.inl i) (Sum.inr v) := by
  let T := interactionSector (d.verticesBetweenCuts earlier later)
  let b := d.intervalBlock boundaryLabels earlier later hsepLater hEarlier hLater hne hpne
  let p : Fin (2 * (2 * T.card + 1)) :=
    b.pairing.partner (externalInsertionExternalLeg 1 T i)
  have hp :
      (d.intervalBlockLegEquiv earlier later hsepLater) p =
        Sum.inr ((d.intervalBoundaryInteriorLegEquiv earlier later
          hEarlier hLater hne hpne) (Sum.inl i)) :=
    d.intervalBlock_partner_external boundaryLabels earlier later
      hsepLater hEarlier hLater hne hpne i
  cases hz : externalInsertionLegEquiv 1 T p with
  | inl j =>
      have hj :
          (d.intervalBlockLegEquiv earlier later hsepLater) p = Sum.inl j := by
        simp [ExternalInsertionDiagram.intervalBlockLegEquiv, T, hz]
      rw [hj] at hp
      cases hp
  | inr vl =>
      refine ⟨vl.1, ?_⟩
      change (b.pairing.vertexGraph (externalInsertionVertexOfLeg (E := 1))).Adj
        (Sum.inl i) (Sum.inr vl.1)
      refine ⟨by simp, externalInsertionExternalLeg 1 T i, ?_, ?_⟩
      · exact externalInsertionVertexOfLeg_externalLeg 1 T i
      · change (externalInsertionVertexOfLeg (E := 1)) p = Sum.inr vl.1
        simp [externalInsertionVertexOfLeg, hz]


/-- The vertices in an interval are precisely its interaction slots, in ambient coordinates. -/
private noncomputable def intervalInteractionVertexEquiv
    (d : ExternalInsertionDiagram ExternalLabel InternalLabel 1 N S)
    (earlier later : Fin (2 * (2 * S.card + 1)))
    (hsep : ¬ (d.vertexGraphWithoutPropagator later).Reachable
      (Sum.inl (0 : Fin 2)) (Sum.inl (1 : Fin 2))) :
    ↥(interactionSector (d.verticesBetweenCuts earlier later)) ≃
      ↥(d.verticesBetweenCuts earlier later) := by
  let f : ↥(interactionSector (d.verticesBetweenCuts earlier later)) →
      ↥(d.verticesBetweenCuts earlier later) := fun v =>
    ⟨Sum.inr ⟨v.1, interactionSector_subset _ v.2⟩,
      (mem_interactionSector_subtype _ _).1 v.2⟩
  let g : ↥(d.verticesBetweenCuts earlier later) →
      ↥(interactionSector (d.verticesBetweenCuts earlier later)) := fun x => by
    obtain ⟨v, hv⟩ := x
    cases v with
    | inl e =>
      exfalso
      fin_cases e
      · exact d.externalZero_not_mem_verticesBetweenCuts earlier later hv
      · exact d.externalOne_not_mem_verticesBetweenCuts earlier later hsep hv
    | inr v =>
      exact ⟨v.1, (mem_interactionSector_subtype _ v).2 hv⟩
  refine ⟨f, g, ?_, ?_⟩
  · intro v
    apply Subtype.ext
    rfl
  · rintro ⟨v, hv⟩
    cases v with
    | inl e =>
      fin_cases e
      · exact False.elim (d.externalZero_not_mem_verticesBetweenCuts earlier later hv)
      · exact False.elim (d.externalOne_not_mem_verticesBetweenCuts earlier later hsep hv)
    | inr v =>
      apply Subtype.ext
      rfl

/-- The ambient graph induced on an interval maps into its reconstructed block.
Only internal partners need to be preserved: boundary pairs are replaced by ports. -/
noncomputable def ExternalInsertionDiagram.intervalBlockInteractionHom
    (d : ExternalInsertionDiagram ExternalLabel InternalLabel 1 N S)
    (boundaryLabels : Fin 2 → ExternalLabel)
    (earlier later : Fin (2 * (2 * S.card + 1)))
    (hsepLater : ¬ (d.vertexGraphWithoutPropagator later).Reachable
      (Sum.inl (0 : Fin 2)) (Sum.inl (1 : Fin 2)))
    (hEarlier : d.HasIntervalBoundaryEndpoint earlier later earlier)
    (hLater : d.HasIntervalBoundaryEndpoint earlier later later)
    (hne : earlier ≠ later)
    (hpne : d.pairing.partner earlier ≠ later) :
    SimpleGraph.induce (↑(d.verticesBetweenCuts earlier later) : Set (ExternalInsertionVertex 1 S))
      d.vertexGraph →g
      (d.intervalBlock boundaryLabels earlier later hsepLater
        hEarlier hLater hne hpne).vertexGraph := by
  let B := d.verticesBetweenCuts earlier later
  let T := interactionSector B
  let b := d.intervalBlock boundaryLabels earlier later hsepLater hEarlier hLater hne hpne
  let E := d.intervalBlockLegEquiv earlier later hsepLater
  let I := d.intervalInteractionLegEquiv earlier later hsepLater
  let J := intervalInteractionVertexEquiv d earlier later hsepLater
  change SimpleGraph.induce (↑B : Set (ExternalInsertionVertex 1 S))
    (d.pairing.vertexGraph (externalInsertionVertexOfLeg (E := 1))) →g b.pairing.vertexGraph (externalInsertionVertexOfLeg (E := 1))
  refine d.pairing.vertexGraphInduceHom b.pairing (externalInsertionVertexOfLeg (E := 1)) (externalInsertionVertexOfLeg (E := 1))
    (↑B : Set (ExternalInsertionVertex 1 S)) (fun v => Sum.inr (J.symm v))
    (fun _ _ h => J.symm.injective (Sum.inr.inj h))
    (fun i => E.symm (Sum.inr i)) ?_ ?_
  · intro i
    let p : ↥T × Fin 4 := I.symm i
    have hp : I p = i := I.apply_symm_apply i
    have hE : E (externalInsertionInteractionLeg (E := 1) p.1 p.2) = Sum.inr i := by
      rw [d.intervalBlockLegEquiv_interaction earlier later hsepLater, hp]
    have hflat : E.symm (Sum.inr i) = externalInsertionInteractionLeg (E := 1) p.1 p.2 :=
      E.injective (by simpa only [Equiv.apply_symm_apply] using hE.symm)
    have hJ : J p.1 = (⟨(externalInsertionVertexOfLeg (E := 1)) i.1, i.2⟩ : ↥B) := by
      apply Subtype.ext
      have hval : (I p).1 = i.1 := congrArg Subtype.val hp
      change (Sum.inr (⟨p.1.1, interactionSector_subset _ p.1.2⟩ : ↥S) :
        ExternalInsertionVertex 1 S) = (externalInsertionVertexOfLeg (E := 1)) i.1
      rw [← hval]
      change _ = (externalInsertionVertexOfLeg (E := 1)) (externalInsertionInteractionLeg (E := 1) _ _)
      exact (externalInsertionVertexOfLeg_interactionLeg _ _).symm
    change (externalInsertionVertexOfLeg (E := 1)) (E.symm (Sum.inr i)) =
      Sum.inr (J.symm ⟨(externalInsertionVertexOfLeg (E := 1)) i.1, i.2⟩)
    rw [hflat, externalInsertionVertexOfLeg_interactionLeg, ← hJ, Equiv.symm_apply_apply]
  · intro i hp
    obtain ⟨he, hpe⟩ := d.pairing.ne_pair_of_mem_of_boundary
      (fun leg => (externalInsertionVertexOfLeg (E := 1)) leg ∈ B) earlier i.1 hEarlier i.2 hp
    obtain ⟨hl, hpl⟩ := d.pairing.ne_pair_of_mem_of_boundary
      (fun leg => (externalInsertionVertexOfLeg (E := 1)) leg ∈ B) later i.1 hLater i.2 hp
    let j : {leg // d.IsInteriorLeg earlier later leg} :=
      ⟨i.1, i.2, he, hpe, hl, hpl⟩
    change b.pairing.partner (E.symm (Sum.inr i)) =
      E.symm (Sum.inr ⟨d.pairing.partner i.1, hp⟩)
    apply E.injective
    rw [Equiv.apply_symm_apply]
    exact d.intervalBlock_partner_interior_ambient boundaryLabels earlier later
      hsepLater hEarlier hLater hne hpne j

/-- On vertices of a cut interval, deleting either (or both) boundary
propagators does not change adjacency. Each boundary propagator has
exactly one endpoint in the interval, so neither can join two vertices
of the interval. -/
theorem ExternalInsertionDiagram.intervalVertices_doubleCut_adj_iff
    (d : ExternalInsertionDiagram ExternalLabel InternalLabel 1 N S)
    (earlier later : Fin (2 * (2 * S.card + 1)))
    (hEarlier : d.HasIntervalBoundaryEndpoint earlier later earlier)
    (hLater : d.HasIntervalBoundaryEndpoint earlier later later)
    (u v : ExternalInsertionVertex 1 S)
    (hu : u ∈ d.verticesBetweenCuts earlier later)
    (hv : v ∈ d.verticesBetweenCuts earlier later) :
    (d.vertexGraphWithoutPropagator earlier ⊓
      d.vertexGraphWithoutPropagator later).Adj u v ↔
        d.vertexGraph.Adj u v := by
  change (d.vertexGraphWithoutPropagator earlier).Adj u v ∧
    (d.vertexGraphWithoutPropagator later).Adj u v ↔ d.vertexGraph.Adj u v
  have he := d.pairing.vertexGraphWithoutPair_adj_iff_of_boundary (externalInsertionVertexOfLeg (E := 1))
    (fun v => v ∈ d.verticesBetweenCuts earlier later) earlier hEarlier hu hv
  have hl := d.pairing.vertexGraphWithoutPair_adj_iff_of_boundary (externalInsertionVertexOfLeg (E := 1))
    (fun v => v ∈ d.verticesBetweenCuts earlier later) later hLater hu hv
  exact ⟨fun h => he.mp h.1, fun h => ⟨he.mpr h, hl.mpr h⟩⟩

/-- As graphs on the interval's own vertex subtype, removing both
boundary propagators changes nothing: the induced double-cut graph
equals the graph induced from the original diagram. In particular,
any interval-confined path can be used unchanged after both cuts. -/
theorem ExternalInsertionDiagram.intervalVertices_induce_doubleCut_eq
    (d : ExternalInsertionDiagram ExternalLabel InternalLabel 1 N S)
    (earlier later : Fin (2 * (2 * S.card + 1)))
    (hEarlier : d.HasIntervalBoundaryEndpoint earlier later earlier)
    (hLater : d.HasIntervalBoundaryEndpoint earlier later later) :
    SimpleGraph.induce
        (↑(d.verticesBetweenCuts earlier later) : Set (ExternalInsertionVertex 1 S))
        (d.vertexGraphWithoutPropagator earlier ⊓
          d.vertexGraphWithoutPropagator later) =
      SimpleGraph.induce
        (↑(d.verticesBetweenCuts earlier later) : Set (ExternalInsertionVertex 1 S))
        d.vertexGraph := by
  apply SimpleGraph.ext
  funext u v
  apply propext
  simpa only [SimpleGraph.induce_adj] using
    (d.intervalVertices_doubleCut_adj_iff earlier later hEarlier hLater
      u.1 v.1 u.2 v.2)

/-- The ambient graph induced on a strictly nested cut interval is
connected. The interval is one component after the two cuts are removed,
and Mathlib's induced graph on a connected component is connected. -/
theorem ExternalInsertionDiagram.intervalVertices_induced_connected
    (d : ExternalInsertionDiagram ExternalLabel InternalLabel 1 N S)
    (hconnected : d.vertexGraph.Preconnected)
    (earlier later : Fin (2 * (2 * S.card + 1)))
    (hstrict :
      (d.vertexGraphWithoutPropagator earlier).componentBlock (Sum.inl (0 : Fin 2)) ⊂
        (d.vertexGraphWithoutPropagator later).componentBlock (Sum.inl (0 : Fin 2)))
    (hsepEarlier : ¬ (d.vertexGraphWithoutPropagator earlier).Reachable
      (Sum.inl (0 : Fin 2)) (Sum.inl (1 : Fin 2)))
    (hsepLater : ¬ (d.vertexGraphWithoutPropagator later).Reachable
      (Sum.inl (0 : Fin 2)) (Sum.inl (1 : Fin 2)))
    (hEarlier : d.HasIntervalBoundaryEndpoint earlier later earlier)
    (hLater : d.HasIntervalBoundaryEndpoint earlier later later) :
    (SimpleGraph.induce
      (↑(d.verticesBetweenCuts earlier later) : Set (ExternalInsertionVertex 1 S))
      d.vertexGraph).Connected := by
  classical
  obtain ⟨u, hu⟩ : (d.verticesBetweenCuts earlier later).Nonempty :=
    Finset.nonempty_iff_ne_empty.mpr
      (d.verticesBetweenCuts_ne_empty_of_ssubset earlier later hstrict)
  let G := d.vertexGraphWithoutPropagator earlier ⊓
    d.vertexGraphWithoutPropagator later
  have hc := G.connected_induce_componentBlock u
  change (SimpleGraph.induce (↑(G.componentBlock u) : Set (ExternalInsertionVertex 1 S)) G).Connected at hc
  rw [d.doubleCut_componentBlock_eq_verticesBetweenCuts
    hconnected earlier later hsepEarlier hsepLater u hu] at hc
  rw [← d.intervalVertices_induce_doubleCut_eq earlier later hEarlier hLater]
  exact hc

end Common
end SecondQuantization
