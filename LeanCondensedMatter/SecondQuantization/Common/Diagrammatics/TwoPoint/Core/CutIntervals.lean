import LeanCondensedMatter.SecondQuantization.Common.Diagrammatics.TwoPoint.Core.CutSides
import LeanCondensedMatter.SecondQuantization.Common.Diagrammatics.TwoPoint.Core.SeparatingPaths

set_option linter.style.header false

/-!
# Vertex intervals between separating propagators

For two ordered external-separating cuts, the difference of their source-side
component blocks is the finite region between those cuts. It is a nonempty
region whenever the source-side inclusion is strict.

All propagators other than the two boundary cuts preserve membership in this region.
This closure supports restriction of the ambient pairing with the boundary cuts as
external legs; the relabeling and the 1PI property require separate results.
-/

namespace SecondQuantization
namespace Common

variable {ExternalLabel InternalLabel : Type*} {N : ℕ} {S : Finset (Fin N)}

/-- Vertices between two cuts: the source component of the later cut minus
the source component of the earlier cut. When the cuts are not ordered this
difference still makes sense, but it need not be a nonempty interval. -/
noncomputable def TwoPointDiagram.verticesBetweenCuts
    (d : TwoPointDiagram ExternalLabel InternalLabel N S)
    (earlier later : Fin (2 * (2 * S.card + 1))) :
    Finset (TwoPointVertex S) := by
  classical
  exact (d.vertexGraphWithoutPropagator later).componentBlock (Sum.inl (0 : Fin 2)) \
    (d.vertexGraphWithoutPropagator earlier).componentBlock (Sum.inl (0 : Fin 2))

/-- Membership in the intermediate region is characterized by the two
canonical source-side component blocks. -/
theorem TwoPointDiagram.mem_verticesBetweenCuts_iff
    (d : TwoPointDiagram ExternalLabel InternalLabel N S)
    (earlier later : Fin (2 * (2 * S.card + 1)))
    (v : TwoPointVertex S) :
    v ∈ d.verticesBetweenCuts earlier later ↔
      v ∈ (d.vertexGraphWithoutPropagator later).componentBlock (Sum.inl (0 : Fin 2)) ∧
      v ∉ (d.vertexGraphWithoutPropagator earlier).componentBlock (Sum.inl (0 : Fin 2)) := by
  classical
  simp [verticesBetweenCuts]

/-- The intermediate interval is exactly the overlap of the later cut's source
component and the earlier cut's target component. The latter equality uses
external connectivity: after deleting a separating propagator, there are
only the two external components. -/
theorem TwoPointDiagram.verticesBetweenCuts_eq_source_inter_target
    (d : TwoPointDiagram ExternalLabel InternalLabel N S)
    (hconnected : d.IsExternallyConnected)
    (earlier later : Fin (2 * (2 * S.card + 1)))
    (hsepEarlier : ¬ (d.vertexGraphWithoutPropagator earlier).Reachable
      (Sum.inl (0 : Fin 2)) (Sum.inl (1 : Fin 2))) :
    d.verticesBetweenCuts earlier later =
      (d.vertexGraphWithoutPropagator later).componentBlock (Sum.inl (0 : Fin 2)) ∩
        (d.vertexGraphWithoutPropagator earlier).componentBlock (Sum.inl (1 : Fin 2)) := by
  classical
  ext v
  rw [d.mem_verticesBetweenCuts_iff earlier later v, Finset.mem_inter]
  constructor
  · rintro ⟨hlater, hnotEarlier⟩
    refine ⟨hlater, ?_⟩
    rcases d.reachable_external_side_withoutPropagator hconnected earlier
        hsepEarlier v with hsource | htarget
    · exact False.elim (hnotEarlier
        (((d.vertexGraphWithoutPropagator earlier).mem_componentBlock
          (Sum.inl (0 : Fin 2)) v).2 hsource.symm))
    · exact ((d.vertexGraphWithoutPropagator earlier).mem_componentBlock
        (Sum.inl (1 : Fin 2)) v).2 htarget.symm
  · rintro ⟨hlater, htarget⟩
    refine ⟨hlater, ?_⟩
    intro hearlier
    have hsource := ((d.vertexGraphWithoutPropagator earlier).mem_componentBlock
      (Sum.inl (0 : Fin 2)) v).1 hearlier
    have hend := ((d.vertexGraphWithoutPropagator earlier).mem_componentBlock
      (Sum.inl (1 : Fin 2)) v).1 htarget
    exact hsepEarlier (hsource.symm.trans hend)

/-- Two vertices within a cut interval are connected when either
boundary propagator is individually removed. The stronger claim of a
single path that avoids *both* boundary cuts is separate. -/
theorem TwoPointDiagram.verticesBetweenCuts_reachable_without_each_cut
    (d : TwoPointDiagram ExternalLabel InternalLabel N S)
    (hconnected : d.IsExternallyConnected)
    (earlier later : Fin (2 * (2 * S.card + 1)))
    (hsepEarlier : ¬ (d.vertexGraphWithoutPropagator earlier).Reachable
      (Sum.inl (0 : Fin 2)) (Sum.inl (1 : Fin 2)))
    (u v : TwoPointVertex S)
    (hu : u ∈ d.verticesBetweenCuts earlier later)
    (hv : v ∈ d.verticesBetweenCuts earlier later) :
    (d.vertexGraphWithoutPropagator earlier).Reachable u v ∧
      (d.vertexGraphWithoutPropagator later).Reachable u v := by
  rw [d.verticesBetweenCuts_eq_source_inter_target
    hconnected earlier later hsepEarlier] at hu hv
  obtain ⟨huLater, huEarlier⟩ := Finset.mem_inter.mp hu
  obtain ⟨hvLater, hvEarlier⟩ := Finset.mem_inter.mp hv
  constructor
  · exact
      (((d.vertexGraphWithoutPropagator earlier).mem_componentBlock
        (Sum.inl (1 : Fin 2)) u).1 huEarlier).trans
      (((d.vertexGraphWithoutPropagator earlier).mem_componentBlock
        (Sum.inl (1 : Fin 2)) v).1 hvEarlier).symm
  · exact
      (((d.vertexGraphWithoutPropagator later).mem_componentBlock
        (Sum.inl (0 : Fin 2)) u).1 huLater).trans
      (((d.vertexGraphWithoutPropagator later).mem_componentBlock
        (Sum.inl (0 : Fin 2)) v).1 hvLater).symm

/-- Reachability after deleting both boundary propagators preserves interval
membership. Thus a walk in the double-cut graph cannot leave the interval
once it starts there. No ordering or separation hypothesis is needed:
the statement follows from the two source-side component tests. -/
theorem TwoPointDiagram.mem_verticesBetweenCuts_iff_of_doubleCut_reachable
    (d : TwoPointDiagram ExternalLabel InternalLabel N S)
    (earlier later : Fin (2 * (2 * S.card + 1)))
    (u v : TwoPointVertex S)
    (h : (d.vertexGraphWithoutPropagator earlier ⊓
      d.vertexGraphWithoutPropagator later).Reachable u v) :
    u ∈ d.verticesBetweenCuts earlier later ↔
      v ∈ d.verticesBetweenCuts earlier later := by
  have hEarlier : (d.vertexGraphWithoutPropagator earlier).Reachable u v :=
    SimpleGraph.Reachable.mono inf_le_left h
  have hLater : (d.vertexGraphWithoutPropagator later).Reachable u v :=
    SimpleGraph.Reachable.mono inf_le_right h
  rw [d.mem_verticesBetweenCuts_iff earlier later u,
    d.mem_verticesBetweenCuts_iff earlier later v,
    (d.vertexGraphWithoutPropagator earlier).mem_componentBlock_iff_of_reachable _ hEarlier,
    (d.vertexGraphWithoutPropagator later).mem_componentBlock_iff_of_reachable _ hLater]


/-- Vertices in the interval remain connected after *both* boundary
propagators are deleted. A simple path avoiding the earlier cut cannot
cross the later separating bridge: both endpoints lie on its source side.
Mathlib's trail lemma eliminates that second boundary edge. -/
theorem TwoPointDiagram.verticesBetweenCuts_reachable_without_both_cuts
    (d : TwoPointDiagram ExternalLabel InternalLabel N S)
    (hconnected : d.IsExternallyConnected)
    (earlier later : Fin (2 * (2 * S.card + 1)))
    (hsepEarlier : ¬ (d.vertexGraphWithoutPropagator earlier).Reachable
      (Sum.inl (0 : Fin 2)) (Sum.inl (1 : Fin 2)))
    (hsepLater : ¬ (d.vertexGraphWithoutPropagator later).Reachable
      (Sum.inl (0 : Fin 2)) (Sum.inl (1 : Fin 2)))
    (u v : TwoPointVertex S)
    (hu : u ∈ d.verticesBetweenCuts earlier later)
    (hv : v ∈ d.verticesBetweenCuts earlier later) :
    (d.vertexGraphWithoutPropagator earlier ⊓
      d.vertexGraphWithoutPropagator later).Reachable u v := by
  let H := d.vertexGraphWithoutPropagator later
  let a := twoPointVertexOfLeg later
  let b := twoPointVertexOfLeg (d.pairing.partner later)
  have hdel : d.vertexGraph.deleteEdges {s(a, b)} = H :=
    d.deleteEdges_eq_vertexGraphWithoutPropagator_of_separatingCut
      hconnected later hsepLater
  have hle : d.vertexGraphWithoutPropagator earlier ≤ d.vertexGraph :=
    d.pairing.vertexGraphWithoutPair_le_vertexGraph twoPointVertexOfLeg earlier
  have hr := (d.verticesBetweenCuts_reachable_without_each_cut
    hconnected earlier later hsepEarlier u v hu hv).1
  have hsrc (z : TwoPointVertex S) (hz : z ∈ d.verticesBetweenCuts earlier later) :
      H.Reachable (Sum.inl (0 : Fin 2)) z :=
    ((H.mem_componentBlock _ z).1
      ((d.mem_verticesBetweenCuts_iff earlier later z).1 hz).1).symm
  have hnot (z w : TwoPointVertex S) (hz : z ∈ d.verticesBetweenCuts earlier later)
      (hw : H.Reachable (Sum.inl (1 : Fin 2)) w) :
      ¬ H.Reachable z w :=
    fun h => hsepLater ((hsrc z hz).trans (h.trans hw.symm))
  change (d.vertexGraphWithoutPropagator earlier ⊓ H).Reachable u v
  rw [← hdel]
  rcases d.separatingCut_endpoints_opposite_sides hconnected later hsepLater with
    ⟨_, hb⟩ | ⟨_, ha⟩
  · exact d.vertexGraph.reachable_inf_deleteEdge_of_not_reachable _ hle a b u v hr
      (by rw [hdel]; exact hnot u b hu hb)
      (by rw [hdel]; exact hnot v b hv hb)
  · have hswap : s(b, a) = s(a, b) := Sym2.eq_swap
    rw [← hswap]
    exact d.vertexGraph.reachable_inf_deleteEdge_of_not_reachable _ hle b a u v hr
      (by rw [hswap, hdel]; exact hnot u a hu ha)
      (by rw [hswap, hdel]; exact hnot v a hv ha)

/-- Every vertex of a cut interval identifies that entire interval as its
component after deleting both boundary propagators. This combines the
interval's double-cut reachability with invariance of interval membership
under double-cut paths. -/
theorem TwoPointDiagram.doubleCut_componentBlock_eq_verticesBetweenCuts
    (d : TwoPointDiagram ExternalLabel InternalLabel N S)
    (hconnected : d.IsExternallyConnected)
    (earlier later : Fin (2 * (2 * S.card + 1)))
    (hsepEarlier : ¬ (d.vertexGraphWithoutPropagator earlier).Reachable
      (Sum.inl (0 : Fin 2)) (Sum.inl (1 : Fin 2)))
    (hsepLater : ¬ (d.vertexGraphWithoutPropagator later).Reachable
      (Sum.inl (0 : Fin 2)) (Sum.inl (1 : Fin 2)))
    (u : TwoPointVertex S)
    (hu : u ∈ d.verticesBetweenCuts earlier later) :
    (d.vertexGraphWithoutPropagator earlier ⊓
      d.vertexGraphWithoutPropagator later).componentBlock u =
        d.verticesBetweenCuts earlier later := by
  classical
  ext v
  constructor
  · intro hv
    have h : (d.vertexGraphWithoutPropagator earlier ⊓
        d.vertexGraphWithoutPropagator later).Reachable u v :=
      (((d.vertexGraphWithoutPropagator earlier ⊓
        d.vertexGraphWithoutPropagator later).mem_componentBlock u v).1 hv).symm
    exact (d.mem_verticesBetweenCuts_iff_of_doubleCut_reachable earlier later u v h).mp hu
  · intro hv
    have h := d.verticesBetweenCuts_reachable_without_both_cuts
      hconnected earlier later hsepEarlier hsepLater u v hu hv
    exact ((d.vertexGraphWithoutPropagator earlier ⊓
      d.vertexGraphWithoutPropagator later).mem_componentBlock u v).2 h.symm

/-- A strictly ordered pair of separating cuts leaves at least one vertex
between them. No arbitrary external path is involved. -/
theorem TwoPointDiagram.verticesBetweenCuts_ne_empty_of_ssubset
    (d : TwoPointDiagram ExternalLabel InternalLabel N S)
    (earlier later : Fin (2 * (2 * S.card + 1)))
    (hstrict :
      (d.vertexGraphWithoutPropagator earlier).componentBlock (Sum.inl (0 : Fin 2)) ⊂
        (d.vertexGraphWithoutPropagator later).componentBlock (Sum.inl (0 : Fin 2))) :
    d.verticesBetweenCuts earlier later ≠ ∅ := by
  classical
  intro hempty
  have hreverse :
      (d.vertexGraphWithoutPropagator later).componentBlock (Sum.inl (0 : Fin 2)) ⊆
        (d.vertexGraphWithoutPropagator earlier).componentBlock (Sum.inl (0 : Fin 2)) := by
    intro v hv
    by_contra hnot
    have hmem : v ∈ d.verticesBetweenCuts earlier later :=
      (d.mem_verticesBetweenCuts_iff earlier later v).2 ⟨hv, hnot⟩
    rw [hempty] at hmem
    simp at hmem
  exact (not_le_of_gt hstrict) hreverse

/-- A paired propagator surviving a cut preserves source-side membership.
This is local proof infrastructure, rather than a second public component API. -/
private theorem sourceSide_mem_partner_iff
    (d : TwoPointDiagram ExternalLabel InternalLabel N S)
    (cut leg : Fin (2 * (2 * S.card + 1)))
    (hleg : leg ≠ cut) (hpartner : d.pairing.partner leg ≠ cut) :
    twoPointVertexOfLeg leg ∈
        (d.vertexGraphWithoutPropagator cut).componentBlock (Sum.inl (0 : Fin 2)) ↔
      twoPointVertexOfLeg (d.pairing.partner leg) ∈
        (d.vertexGraphWithoutPropagator cut).componentBlock (Sum.inl (0 : Fin 2)) := by
  exact (d.vertexGraphWithoutPropagator cut).mem_componentBlock_iff_of_reachable _
    (d.pairing.reachable_partner_withoutPair twoPointVertexOfLeg cut leg hleg hpartner)

/-- Except for either boundary propagator, both endpoints of a paired line
lie in the intermediate region together or outside it together.

This is the pairing-closure statement required for extracting a two-point
block from the interval: no uncut pairing crosses its vertex boundary. -/
theorem TwoPointDiagram.verticesBetweenCuts_partner_iff
    (d : TwoPointDiagram ExternalLabel InternalLabel N S)
    (earlier later leg : Fin (2 * (2 * S.card + 1)))
    (hEarlier : leg ≠ earlier)
    (hpEarlier : d.pairing.partner leg ≠ earlier)
    (hLater : leg ≠ later)
    (hpLater : d.pairing.partner leg ≠ later) :
    twoPointVertexOfLeg leg ∈ d.verticesBetweenCuts earlier later ↔
      twoPointVertexOfLeg (d.pairing.partner leg) ∈
        d.verticesBetweenCuts earlier later := by
  classical
  have hearlier := sourceSide_mem_partner_iff d earlier leg hEarlier hpEarlier
  have hlater := sourceSide_mem_partner_iff d later leg hLater hpLater
  simp only [d.mem_verticesBetweenCuts_iff, hlater, hearlier]


/-- The source external vertex lies outside every intermediate region. -/
theorem TwoPointDiagram.externalZero_not_mem_verticesBetweenCuts
    (d : TwoPointDiagram ExternalLabel InternalLabel N S)
    (earlier later : Fin (2 * (2 * S.card + 1))) :
    (Sum.inl (0 : Fin 2) : TwoPointVertex S) ∉
      d.verticesBetweenCuts earlier later := by
  intro h
  exact ((d.mem_verticesBetweenCuts_iff earlier later _).1 h).2
    ((d.vertexGraphWithoutPropagator earlier).self_mem_componentBlock _)

/-- If the later cut separates the external vertices, the target external
vertex is outside the intermediate region as well. -/
theorem TwoPointDiagram.externalOne_not_mem_verticesBetweenCuts
    (d : TwoPointDiagram ExternalLabel InternalLabel N S)
    (earlier later : Fin (2 * (2 * S.card + 1)))
    (hsep : ¬ (d.vertexGraphWithoutPropagator later).Reachable
      (Sum.inl (0 : Fin 2)) (Sum.inl (1 : Fin 2))) :
    (Sum.inl (1 : Fin 2) : TwoPointVertex S) ∉
      d.verticesBetweenCuts earlier later := by
  intro h
  have hmem := ((d.mem_verticesBetweenCuts_iff earlier later _).1 h).1
  exact hsep (((d.vertexGraphWithoutPropagator later).mem_componentBlock
    (Sum.inl (0 : Fin 2)) (Sum.inl (1 : Fin 2))).1 hmem).symm

/-- Between two strictly nested external-separating cuts there is at least
one interaction vertex. This is the nontriviality requirement for an eventual
proper 1PI two-point block. -/
theorem TwoPointDiagram.interactionSector_verticesBetweenCuts_nonempty
    (d : TwoPointDiagram ExternalLabel InternalLabel N S)
    (earlier later : Fin (2 * (2 * S.card + 1)))
    (hstrict :
      (d.vertexGraphWithoutPropagator earlier).componentBlock (Sum.inl (0 : Fin 2)) ⊂
        (d.vertexGraphWithoutPropagator later).componentBlock (Sum.inl (0 : Fin 2)))
    (hsep : ¬ (d.vertexGraphWithoutPropagator later).Reachable
      (Sum.inl (0 : Fin 2)) (Sum.inl (1 : Fin 2))) :
    (interactionSector (d.verticesBetweenCuts earlier later)).Nonempty := by
  classical
  have hne := d.verticesBetweenCuts_ne_empty_of_ssubset earlier later hstrict
  obtain ⟨v, hv⟩ := Finset.nonempty_iff_ne_empty.mpr hne
  cases v with
  | inl e =>
      fin_cases e
      · exact False.elim (d.externalZero_not_mem_verticesBetweenCuts earlier later hv)
      · exact False.elim
          (d.externalOne_not_mem_verticesBetweenCuts earlier later hsep hv)
  | inr v =>
      exact ⟨v.1, (mem_interactionSector_subtype (d.verticesBetweenCuts earlier later) v).2 hv⟩

/-- A leg strictly inside the interval, excluding both paired boundary
propagators. Each excluded cut is removed together with its partner, not
merely its chosen representative leg. -/
def TwoPointDiagram.IsInteriorLeg
    (d : TwoPointDiagram ExternalLabel InternalLabel N S)
    (earlier later leg : Fin (2 * (2 * S.card + 1))) : Prop :=
  twoPointVertexOfLeg leg ∈ d.verticesBetweenCuts earlier later ∧
    leg ≠ earlier ∧ d.pairing.partner leg ≠ earlier ∧
    leg ≠ later ∧ d.pairing.partner leg ≠ later

/-- The uncut interior legs form a partner-invariant subtype. -/
theorem TwoPointDiagram.isInteriorLeg_partner_iff
    (d : TwoPointDiagram ExternalLabel InternalLabel N S)
    (earlier later leg : Fin (2 * (2 * S.card + 1))) :
    d.IsInteriorLeg earlier later leg ↔
      d.IsInteriorLeg earlier later (d.pairing.partner leg) := by
  simp only [IsInteriorLeg, d.pairing.partner_partner]
  constructor
  · rintro ⟨hmem, he, hpe, hl, hpl⟩
    exact ⟨(d.verticesBetweenCuts_partner_iff earlier later leg he hpe hl hpl).1 hmem,
      hpe, he, hpl, hl⟩
  · rintro ⟨hmem, hpe, he, hpl, hl⟩
    exact ⟨(d.verticesBetweenCuts_partner_iff earlier later leg he hpe hl hpl).2 hmem,
      he, hpe, hl, hpl⟩

/-- The ambient perfect pairing, restricted to uncut legs of the interval.

The two boundary lines are deliberately excluded. Their interior endpoints
will be paired with newly inserted external legs when a standalone two-point
block is constructed. -/
noncomputable def TwoPointDiagram.interiorPairing
    (d : TwoPointDiagram ExternalLabel InternalLabel N S)
    (earlier later : Fin (2 * (2 * S.card + 1))) :
    Combinatorics.PairingOn
      {leg : Fin (2 * (2 * S.card + 1)) // d.IsInteriorLeg earlier later leg} :=
  d.pairing.restrict (d.IsInteriorLeg earlier later)
    (d.isInteriorLeg_partner_iff earlier later)

/-- For the later of two nested cuts, exactly one paired endpoint lies inside
the interval: the endpoint on its source-external side. The cut is represented
by either of its paired legs, with no choice of an external walk. -/
theorem TwoPointDiagram.laterCut_endpoints_opposite_interval_sides
    (d : TwoPointDiagram ExternalLabel InternalLabel N S)
    (hconnected : d.IsExternallyConnected)
    (earlier later : Fin (2 * (2 * S.card + 1)))
    (hnested :
      (d.vertexGraphWithoutPropagator earlier).componentBlock (Sum.inl (0 : Fin 2)) ⊆
        (d.vertexGraphWithoutPropagator later).componentBlock (Sum.inl (0 : Fin 2)))
    (hsep : ¬ (d.vertexGraphWithoutPropagator later).Reachable
      (Sum.inl (0 : Fin 2)) (Sum.inl (1 : Fin 2)))
    (hne : later ≠ earlier)
    (hpne : d.pairing.partner later ≠ earlier) :
    (twoPointVertexOfLeg later ∈ d.verticesBetweenCuts earlier later ∧
        twoPointVertexOfLeg (d.pairing.partner later) ∉
          d.verticesBetweenCuts earlier later) ∨
      (twoPointVertexOfLeg (d.pairing.partner later) ∈
          d.verticesBetweenCuts earlier later ∧
        twoPointVertexOfLeg later ∉ d.verticesBetweenCuts earlier later) := by
  let H := d.vertexGraphWithoutPropagator later
  let s₀ : TwoPointVertex S := Sum.inl (0 : Fin 2)
  let t₁ : TwoPointVertex S := Sum.inl (1 : Fin 2)
  let a := twoPointVertexOfLeg later
  let b := twoPointVertexOfLeg (d.pairing.partner later)
  have hinvariant := sourceSide_mem_partner_iff d earlier later hne hpne
  have hnotTarget {v : TwoPointVertex S}
      (hv : H.Reachable t₁ v) :
      v ∉ H.componentBlock s₀ := by
    intro hmem
    have hsource : H.Reachable s₀ v :=
      ((H.mem_componentBlock s₀ v).1 hmem).symm
    exact hsep (hsource.trans hv.symm)
  rcases d.separatingCut_endpoints_opposite_sides hconnected later hsep with
    ⟨ha, hb⟩ | ⟨hb, ha⟩
  · left
    have hasource : a ∈ H.componentBlock s₀ :=
      (H.mem_componentBlock s₀ a).2 ha.symm
    have hnotb : b ∉ H.componentBlock s₀ := hnotTarget hb
    have hnota : a ∉
        (d.vertexGraphWithoutPropagator earlier).componentBlock s₀ := by
      intro hmem
      exact hnotb (hnested (hinvariant.mp hmem))
    exact ⟨(d.mem_verticesBetweenCuts_iff earlier later a).2
      ⟨hasource, hnota⟩,
      fun h => hnotb ((d.mem_verticesBetweenCuts_iff earlier later b).1 h).1⟩
  · right
    have hbsource : b ∈ H.componentBlock s₀ :=
      (H.mem_componentBlock s₀ b).2 hb.symm
    have hnota : a ∉ H.componentBlock s₀ := hnotTarget ha
    have hnotb : b ∉
        (d.vertexGraphWithoutPropagator earlier).componentBlock s₀ := by
      intro hmem
      exact hnota (hnested (hinvariant.mpr hmem))
    exact ⟨(d.mem_verticesBetweenCuts_iff earlier later b).2
      ⟨hbsource, hnotb⟩,
      fun h => hnota ((d.mem_verticesBetweenCuts_iff earlier later a).1 h).1⟩

/-- The earlier separating cut also has exactly one endpoint in the interval:
the endpoint on the target-external side of that cut.

The nesting condition makes the earlier propagator survive the later cut and
therefore keeps its two endpoints on the same later source side. -/
theorem TwoPointDiagram.earlierCut_endpoints_opposite_interval_sides
    (d : TwoPointDiagram ExternalLabel InternalLabel N S)
    (hconnected : d.IsExternallyConnected)
    (earlier later : Fin (2 * (2 * S.card + 1)))
    (hnested :
      (d.vertexGraphWithoutPropagator earlier).componentBlock (Sum.inl (0 : Fin 2)) ⊆
        (d.vertexGraphWithoutPropagator later).componentBlock (Sum.inl (0 : Fin 2)))
    (hsep : ¬ (d.vertexGraphWithoutPropagator earlier).Reachable
      (Sum.inl (0 : Fin 2)) (Sum.inl (1 : Fin 2)))
    (hne : earlier ≠ later)
    (hpne : d.pairing.partner earlier ≠ later) :
    (twoPointVertexOfLeg earlier ∈ d.verticesBetweenCuts earlier later ∧
        twoPointVertexOfLeg (d.pairing.partner earlier) ∉
          d.verticesBetweenCuts earlier later) ∨
      (twoPointVertexOfLeg (d.pairing.partner earlier) ∈
          d.verticesBetweenCuts earlier later ∧
        twoPointVertexOfLeg earlier ∉ d.verticesBetweenCuts earlier later) := by
  let H := d.vertexGraphWithoutPropagator earlier
  let K := d.vertexGraphWithoutPropagator later
  let s₀ : TwoPointVertex S := Sum.inl (0 : Fin 2)
  let t₁ : TwoPointVertex S := Sum.inl (1 : Fin 2)
  let a := twoPointVertexOfLeg earlier
  let b := twoPointVertexOfLeg (d.pairing.partner earlier)
  have hinvariant := sourceSide_mem_partner_iff d later earlier hne hpne
  have hnotTarget {v : TwoPointVertex S}
      (hv : H.Reachable t₁ v) :
      v ∉ H.componentBlock s₀ := by
    intro hmem
    have hsource : H.Reachable s₀ v :=
      ((H.mem_componentBlock s₀ v).1 hmem).symm
    exact hsep (hsource.trans hv.symm)
  rcases d.separatingCut_endpoints_opposite_sides hconnected earlier hsep with
    ⟨ha, hb⟩ | ⟨hb, ha⟩
  · right
    have hasource : a ∈ H.componentBlock s₀ :=
      (H.mem_componentBlock s₀ a).2 ha.symm
    have hbsource : b ∈ K.componentBlock s₀ :=
      hinvariant.mp (hnested hasource)
    have hnotb : b ∉ H.componentBlock s₀ := hnotTarget hb
    exact ⟨(d.mem_verticesBetweenCuts_iff earlier later b).2
      ⟨hbsource, hnotb⟩,
      fun h => ((d.mem_verticesBetweenCuts_iff earlier later a).1 h).2 hasource⟩
  · left
    have hbsource : b ∈ H.componentBlock s₀ :=
      (H.mem_componentBlock s₀ b).2 hb.symm
    have hasource : a ∈ K.componentBlock s₀ :=
      hinvariant.mpr (hnested hbsource)
    have hnota : a ∉ H.componentBlock s₀ := hnotTarget ha
    exact ⟨(d.mem_verticesBetweenCuts_iff earlier later a).2
      ⟨hasource, hnota⟩,
      fun h => ((d.mem_verticesBetweenCuts_iff earlier later b).1 h).2 hbsource⟩

/-- Choose the interval-facing leg of a paired cut by membership in the
canonical intermediate vertex region, rather than by a path orientation.
For a boundary cut, the interval-facing leg is unique. -/
noncomputable abbrev TwoPointDiagram.intervalFacingLeg
    (d : TwoPointDiagram ExternalLabel InternalLabel N S)
    (earlier later cut : Fin (2 * (2 * S.card + 1))) :
    Fin (2 * (2 * S.card + 1)) :=
  d.pairing.facingLeg (fun leg => twoPointVertexOfLeg leg ∈ d.verticesBetweenCuts earlier later) cut

/-- Exactly one of the two endpoints of a cut lies in the interval if and only
if the selected interval-facing leg is inside and its partner is outside. -/
theorem TwoPointDiagram.intervalFacingLeg_mem_and_partner_not_mem
    (d : TwoPointDiagram ExternalLabel InternalLabel N S)
    (earlier later cut : Fin (2 * (2 * S.card + 1)))
    (hends :
      (twoPointVertexOfLeg cut ∈ d.verticesBetweenCuts earlier later ∧
          twoPointVertexOfLeg (d.pairing.partner cut) ∉
            d.verticesBetweenCuts earlier later) ∨
        (twoPointVertexOfLeg (d.pairing.partner cut) ∈
            d.verticesBetweenCuts earlier later ∧
          twoPointVertexOfLeg cut ∉ d.verticesBetweenCuts earlier later)) :
    twoPointVertexOfLeg (d.intervalFacingLeg earlier later cut) ∈
        d.verticesBetweenCuts earlier later ∧
      twoPointVertexOfLeg (d.pairing.partner (d.intervalFacingLeg earlier later cut)) ∉
        d.verticesBetweenCuts earlier later :=
  d.pairing.facingLeg_mem_and_partner_not_mem (fun leg => twoPointVertexOfLeg leg ∈ d.verticesBetweenCuts earlier later) cut hends

/-- Every leg incident to the interval is either paired to another interior
leg or is one of the two uniquely identified, interval-facing boundary legs.
This is an exhaustive partition at the level of ambient flattened legs,
before replacing the boundary propagators with new external legs. -/
theorem TwoPointDiagram.mem_verticesBetweenCuts_iff_interior_or_boundary
    (d : TwoPointDiagram ExternalLabel InternalLabel N S)
    (earlier later leg : Fin (2 * (2 * S.card + 1)))
    (hEarlier :
      (twoPointVertexOfLeg earlier ∈ d.verticesBetweenCuts earlier later ∧
          twoPointVertexOfLeg (d.pairing.partner earlier) ∉
            d.verticesBetweenCuts earlier later) ∨
        (twoPointVertexOfLeg (d.pairing.partner earlier) ∈
            d.verticesBetweenCuts earlier later ∧
          twoPointVertexOfLeg earlier ∉ d.verticesBetweenCuts earlier later))
    (hLater :
      (twoPointVertexOfLeg later ∈ d.verticesBetweenCuts earlier later ∧
          twoPointVertexOfLeg (d.pairing.partner later) ∉
            d.verticesBetweenCuts earlier later) ∨
        (twoPointVertexOfLeg (d.pairing.partner later) ∈
            d.verticesBetweenCuts earlier later ∧
          twoPointVertexOfLeg later ∉ d.verticesBetweenCuts earlier later)) :
    twoPointVertexOfLeg leg ∈ d.verticesBetweenCuts earlier later ↔
      d.IsInteriorLeg earlier later leg ∨
        leg = d.intervalFacingLeg earlier later earlier ∨
        leg = d.intervalFacingLeg earlier later later := by
  classical
  constructor
  · intro hmem
    by_cases he : leg = earlier
    · exact Or.inr (Or.inl
        (d.pairing.eq_facingLeg_of_mem (fun leg => twoPointVertexOfLeg leg ∈ d.verticesBetweenCuts earlier later) earlier leg hEarlier
          (Or.inl he) hmem))
    by_cases hpe : d.pairing.partner leg = earlier
    · have hleg : leg = d.pairing.partner earlier := by
        calc
          leg = d.pairing.partner (d.pairing.partner leg) :=
            (d.pairing.partner_involutive leg).symm
          _ = d.pairing.partner earlier := congrArg d.pairing.partner hpe
      exact Or.inr (Or.inl
        (d.pairing.eq_facingLeg_of_mem (fun leg => twoPointVertexOfLeg leg ∈ d.verticesBetweenCuts earlier later) earlier leg hEarlier
          (Or.inr hleg) hmem))
    by_cases hl : leg = later
    · exact Or.inr (Or.inr
        (d.pairing.eq_facingLeg_of_mem (fun leg => twoPointVertexOfLeg leg ∈ d.verticesBetweenCuts earlier later) later leg hLater
          (Or.inl hl) hmem))
    by_cases hpl : d.pairing.partner leg = later
    · have hleg : leg = d.pairing.partner later := by
        calc
          leg = d.pairing.partner (d.pairing.partner leg) :=
            (d.pairing.partner_involutive leg).symm
          _ = d.pairing.partner later := congrArg d.pairing.partner hpl
      exact Or.inr (Or.inr
        (d.pairing.eq_facingLeg_of_mem (fun leg => twoPointVertexOfLeg leg ∈ d.verticesBetweenCuts earlier later) later leg hLater
          (Or.inr hleg) hmem))
    exact Or.inl ⟨hmem, he, hpe, hl, hpl⟩
  · rintro (hinterior | hleft | hright)
    · exact hinterior.1
    · rw [hleft]
      exact (d.intervalFacingLeg_mem_and_partner_not_mem earlier later earlier hEarlier).1
    · rw [hright]
      exact (d.intervalFacingLeg_mem_and_partner_not_mem earlier later later hLater).1

/-- Facing legs for different paired boundary propagators are different.
Unlike comparing raw cut legs, this also covers either representative of
each cut. -/
theorem TwoPointDiagram.intervalFacingLeg_ne_of_pair_ne
    (d : TwoPointDiagram ExternalLabel InternalLabel N S)
    (earlier later : Fin (2 * (2 * S.card + 1)))
    (hne : earlier ≠ later)
    (hpne : d.pairing.partner earlier ≠ later) :
    d.intervalFacingLeg earlier later earlier ≠
      d.intervalFacingLeg earlier later later :=
  d.pairing.facingLeg_ne_of_pair_ne (fun leg => twoPointVertexOfLeg leg ∈ d.verticesBetweenCuts earlier later) earlier later hne hpne

/-- Interior legs cannot coincide with either boundary-facing representative.
This is the disjointness complement to the exhaustive interval-leg classification. -/
theorem TwoPointDiagram.isInteriorLeg_ne_intervalFacingLeg
    (d : TwoPointDiagram ExternalLabel InternalLabel N S)
    (earlier later cut leg : Fin (2 * (2 * S.card + 1)))
    (hcut : cut = earlier ∨ cut = later)
    (hinterior : d.IsInteriorLeg earlier later leg) :
    leg ≠ d.intervalFacingLeg earlier later cut := by
  rcases hinterior with ⟨_, he, hpe, hl, hpl⟩
  rcases hcut with hcut | hcut
  · subst cut
    exact d.pairing.ne_facingLeg_of_ne_pair
      (fun leg => twoPointVertexOfLeg leg ∈ d.verticesBetweenCuts earlier later)
      earlier leg he hpe
  · subst cut
    exact d.pairing.ne_facingLeg_of_ne_pair
      (fun leg => twoPointVertexOfLeg leg ∈ d.verticesBetweenCuts earlier later)
      later leg hl hpl

end Common
end SecondQuantization
