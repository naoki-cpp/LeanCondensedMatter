import LeanCondensedMatter.SecondQuantization.Common.Diagrammatics.TwoPoint.Core.CutIntervals
import LeanCondensedMatter.Math.Combinatorics.PerfectPairing.Core

set_option linter.style.header false

/-!
# Attaching two new external legs to a cut interval

An intermediate region has two distinguished, interval-facing ends of
separating propagators. Every other incident leg belongs to the invariant
interior pairing. This module installs two new external legs, pairs each
with the corresponding boundary end, and retains the original pairing
on all interior propagators.

The construction is for a pair of separating cuts. A proof that a resulting
block is 1PI requires that the cuts be consecutive; a general interval may
contain additional separating propagators. The ambient interaction-leg incidence
equivalence is kept with the pairing construction that consumes it.
-/

namespace SecondQuantization
namespace Common

open Combinatorics

variable {ExternalLabel InternalLabel : Type*} {N : ℕ} {S : Finset (Fin N)}

/-- The flattened interaction-leg map is injective: distinct interaction
slots or local legs are never identified by flattening. -/
private theorem twoPointInteractionLeg_injective (S : Finset (Fin N)) :
    Function.Injective
      (fun p : ↥S × Fin 4 => twoPointInteractionLeg p.1 p.2) := by
  intro p q hpq
  have h := congrArg (twoPointLegEquiv S) hpq
  simpa [twoPointInteractionLeg] using h

/-- The interaction legs of the finite vertex interval, in their original
ambient flattened coordinates.

The only inputs are the two cuts and the fact that the later cut separates
the external vertices. The source external vertex is never in the interval;
the separation hypothesis excludes the target external vertex. -/
noncomputable def TwoPointDiagram.intervalInteractionLegEquiv
    (d : TwoPointDiagram ExternalLabel InternalLabel N S)
    (earlier later : Fin (2 * (2 * S.card + 1)))
    (hsep : ¬ (d.vertexGraphWithoutPropagator later).Reachable
      (Sum.inl (0 : Fin 2)) (Sum.inl (1 : Fin 2))) :
    (↥(interactionSector (d.verticesBetweenCuts earlier later)) × Fin 4) ≃
      {leg : Fin (2 * (2 * S.card + 1)) //
        twoPointVertexOfLeg leg ∈ d.verticesBetweenCuts earlier later} := by
  classical
  let f :
      ↥(interactionSector (d.verticesBetweenCuts earlier later)) × Fin 4 →
        {leg : Fin (2 * (2 * S.card + 1)) //
          twoPointVertexOfLeg leg ∈ d.verticesBetweenCuts earlier later} := fun p => by
    let v : ↥S :=
      ⟨p.1.1, interactionSector_subset (d.verticesBetweenCuts earlier later) p.1.2⟩
    refine ⟨twoPointInteractionLeg v p.2, ?_⟩
    simpa only [twoPointVertexOfLeg_interactionLeg] using
      (mem_interactionSector_subtype (d.verticesBetweenCuts earlier later) v).1 p.1.2
  refine Equiv.ofBijective f ?_
  constructor
  · intro p q hpq
    have hflat : (f p).1 = (f q).1 := congrArg Subtype.val hpq
    have hpair :
        ((⟨p.1.1, interactionSector_subset
          (d.verticesBetweenCuts earlier later) p.1.2⟩ : ↥S), p.2) =
        ((⟨q.1.1, interactionSector_subset
          (d.verticesBetweenCuts earlier later) q.1.2⟩ : ↥S), q.2) :=
      twoPointInteractionLeg_injective S (by simpa [f] using hflat)
    apply Prod.ext
    · apply Subtype.ext
      exact congrArg (fun x => (x.1 : ↥S).1) hpair
    · exact congrArg (fun x : ↥S × Fin 4 => x.2) hpair
  · rintro ⟨leg, hleg⟩
    cases h : twoPointLegEquiv S leg with
    | inl e =>
        have hv : twoPointVertexOfLeg leg = (Sum.inl e : TwoPointVertex S) := by
          simp [externalInsertionVertexOfLeg, h]
        fin_cases e
        · exact False.elim
            (d.externalZero_not_mem_verticesBetweenCuts earlier later (hv ▸ hleg))
        · exact False.elim
            (d.externalOne_not_mem_verticesBetweenCuts earlier later hsep (hv ▸ hleg))
    | inr p =>
        obtain ⟨v, l⟩ := p
        have hv : twoPointVertexOfLeg leg = (Sum.inr v : TwoPointVertex S) := by
          simp [externalInsertionVertexOfLeg, h]
        have hmem : (v : Fin N) ∈
            interactionSector (d.verticesBetweenCuts earlier later) :=
          (mem_interactionSector_subtype (d.verticesBetweenCuts earlier later) v).2
            (hv ▸ hleg)
        refine ⟨(⟨(v : Fin N), hmem⟩, l), ?_⟩
        apply Subtype.ext
        apply (twoPointLegEquiv S).injective
        simp [f, twoPointInteractionLeg, h]

/-- A cut has exactly one endpoint incident to the given interval. -/
def TwoPointDiagram.HasIntervalBoundaryEndpoint
    (d : TwoPointDiagram ExternalLabel InternalLabel N S)
    (earlier later cut : Fin (2 * (2 * S.card + 1))) : Prop :=
  (twoPointVertexOfLeg cut ∈ d.verticesBetweenCuts earlier later ∧
      twoPointVertexOfLeg (d.pairing.partner cut) ∉ d.verticesBetweenCuts earlier later) ∨
    (twoPointVertexOfLeg (d.pairing.partner cut) ∈ d.verticesBetweenCuts earlier later ∧
      twoPointVertexOfLeg cut ∉ d.verticesBetweenCuts earlier later)

/-- Distinguish the two interval-facing boundary legs by the new external
vertex to which they will be paired. -/
noncomputable def TwoPointDiagram.intervalBoundaryFacingLeg
    (d : TwoPointDiagram ExternalLabel InternalLabel N S)
    (earlier later : Fin (2 * (2 * S.card + 1)))
    (e : Fin 2) : Fin (2 * (2 * S.card + 1)) :=
  d.intervalFacingLeg earlier later (if e = 0 then earlier else later)

@[simp]
theorem TwoPointDiagram.intervalBoundaryFacingLeg_zero
    (d : TwoPointDiagram ExternalLabel InternalLabel N S)
    (earlier later : Fin (2 * (2 * S.card + 1))) :
    d.intervalBoundaryFacingLeg earlier later 0 =
      d.intervalFacingLeg earlier later earlier := by
  simp [intervalBoundaryFacingLeg]

@[simp]
theorem TwoPointDiagram.intervalBoundaryFacingLeg_one
    (d : TwoPointDiagram ExternalLabel InternalLabel N S)
    (earlier later : Fin (2 * (2 * S.card + 1))) :
    d.intervalBoundaryFacingLeg earlier later 1 =
      d.intervalFacingLeg earlier later later := by
  simp [intervalBoundaryFacingLeg]

/-- Different boundary propagators give an injective choice of the two
incident boundary legs. -/
theorem TwoPointDiagram.intervalBoundaryFacingLeg_injective
    (d : TwoPointDiagram ExternalLabel InternalLabel N S)
    (earlier later : Fin (2 * (2 * S.card + 1)))
    (hne : earlier ≠ later)
    (hpne : d.pairing.partner earlier ≠ later) :
    Function.Injective (d.intervalBoundaryFacingLeg earlier later) := by
  intro i j hij
  have hdistinct := d.intervalFacingLeg_ne_of_pair_ne earlier later hne hpne
  fin_cases i <;> fin_cases j
  · rfl
  · exact False.elim (hdistinct (by simpa using hij))
  · exact False.elim (hdistinct (by simpa using hij.symm))
  · rfl

/-- The interaction legs of an interval consist of two boundary ends and
the partner-invariant subtype of interior legs. The two boundary ends
are distinguished but retain their original ambient identities. -/
noncomputable def TwoPointDiagram.intervalBoundaryInteriorLegEquiv
    (d : TwoPointDiagram ExternalLabel InternalLabel N S)
    (earlier later : Fin (2 * (2 * S.card + 1)))
    (hEarlier : d.HasIntervalBoundaryEndpoint earlier later earlier)
    (hLater : d.HasIntervalBoundaryEndpoint earlier later later)
    (hne : earlier ≠ later)
    (hpne : d.pairing.partner earlier ≠ later) :
    (Fin 2 ⊕ {leg : Fin (2 * (2 * S.card + 1)) //
      d.IsInteriorLeg earlier later leg}) ≃
      {leg : Fin (2 * (2 * S.card + 1)) //
        twoPointVertexOfLeg leg ∈ d.verticesBetweenCuts earlier later} := by
  classical
  let cut : Fin 2 → Fin (2 * (2 * S.card + 1)) :=
    fun e => if e = 0 then earlier else later
  apply d.pairing.boundaryInteriorEquiv
    (fun leg => twoPointVertexOfLeg leg ∈ d.verticesBetweenCuts earlier later)
    (d.IsInteriorLeg earlier later) cut
  · intro leg
    constructor
    · rintro ⟨hm, he, hpe, hl, hpl⟩
      refine ⟨hm, ?_⟩
      intro e
      fin_cases e
      · simpa [cut] using And.intro he hpe
      · simpa [cut] using And.intro hl hpl
    · rintro ⟨hm, h⟩
      have h₀ := h 0
      have h₁ := h 1
      change leg ≠ earlier ∧ d.pairing.partner leg ≠ earlier at h₀
      change leg ≠ later ∧ d.pairing.partner leg ≠ later at h₁
      exact ⟨hm, h₀.1, h₀.2, h₁.1, h₁.2⟩
  · intro e
    fin_cases e
    · simpa [cut, HasIntervalBoundaryEndpoint] using hEarlier
    · simpa [cut, HasIntervalBoundaryEndpoint] using hLater
  · exact d.intervalBoundaryFacingLeg_injective earlier later hne hpne

/-- Reindex the two new external ports, the two boundary ends and the
unchanged interior legs into the augmented two-point leg domain. This
equivalence also specifies the conjugation used by the pairing. -/
private noncomputable def intervalAugmentedLegEquiv
    (d : TwoPointDiagram ExternalLabel InternalLabel N S)
    (earlier later : Fin (2 * (2 * S.card + 1)))
    (hEarlier : d.HasIntervalBoundaryEndpoint earlier later earlier)
    (hLater : d.HasIntervalBoundaryEndpoint earlier later later)
    (hne : earlier ≠ later)
    (hpne : d.pairing.partner earlier ≠ later) :
    ((Fin 2 ⊕ Fin 2) ⊕ {leg : Fin (2 * (2 * S.card + 1)) // d.IsInteriorLeg earlier later leg}) ≃
      (Fin 2 ⊕ {leg : Fin (2 * (2 * S.card + 1)) //
        twoPointVertexOfLeg leg ∈ d.verticesBetweenCuts earlier later}) :=
  (Equiv.sumAssoc (Fin 2) (Fin 2) {leg : Fin (2 * (2 * S.card + 1)) // d.IsInteriorLeg earlier later leg}).trans
    (Equiv.sumCongr (Equiv.refl (Fin 2))
      (d.intervalBoundaryInteriorLegEquiv earlier later hEarlier hLater hne hpne))

/-- The interval pairing before flattening its legs: the new external
ends are paired to the old boundary ends and the remaining edges retain
their exact ambient pairing. -/
noncomputable def TwoPointDiagram.intervalAugmentedPairing
    (d : TwoPointDiagram ExternalLabel InternalLabel N S)
    (earlier later : Fin (2 * (2 * S.card + 1)))
    (hEarlier : d.HasIntervalBoundaryEndpoint earlier later earlier)
    (hLater : d.HasIntervalBoundaryEndpoint earlier later later)
    (hne : earlier ≠ later)
    (hpne : d.pairing.partner earlier ≠ later) :
    PairingOn (Fin 2 ⊕
      {leg : Fin (2 * (2 * S.card + 1)) //
        twoPointVertexOfLeg leg ∈ d.verticesBetweenCuts earlier later}) :=
  PairingOn.ofSplit (intervalAugmentedLegEquiv d earlier later hEarlier hLater hne hpne)
    (PairingOn.sumSwap (Fin 2)) (d.interiorPairing earlier later)

/-- The standard flattened block-leg space is identified with a new pair
of external legs together with all ambient legs incident to the interval. -/
noncomputable def TwoPointDiagram.intervalBlockLegEquiv
    (d : TwoPointDiagram ExternalLabel InternalLabel N S)
    (earlier later : Fin (2 * (2 * S.card + 1)))
    (hsepLater : ¬ (d.vertexGraphWithoutPropagator later).Reachable
      (Sum.inl (0 : Fin 2)) (Sum.inl (1 : Fin 2))) :
    Fin (2 * (2 * (interactionSector (d.verticesBetweenCuts earlier later)).card + 1)) ≃
      (Fin 2 ⊕ {leg : Fin (2 * (2 * S.card + 1)) //
        twoPointVertexOfLeg leg ∈ d.verticesBetweenCuts earlier later}) :=
  (twoPointLegEquiv (interactionSector (d.verticesBetweenCuts earlier later))).trans
    (Equiv.sumCongr (Equiv.refl (Fin 2))
      (d.intervalInteractionLegEquiv earlier later hsepLater))

/-- Under interval-block reindexing, an artificial external leg remains
the corresponding external port. -/
@[simp]
theorem TwoPointDiagram.intervalBlockLegEquiv_external
    (d : TwoPointDiagram ExternalLabel InternalLabel N S)
    (earlier later : Fin (2 * (2 * S.card + 1)))
    (hsepLater : ¬ (d.vertexGraphWithoutPropagator later).Reachable
      (Sum.inl (0 : Fin 2)) (Sum.inl (1 : Fin 2)))
    (i : Fin 2) :
    (d.intervalBlockLegEquiv earlier later hsepLater)
      (twoPointExternalLeg (interactionSector (d.verticesBetweenCuts earlier later)) i) =
        Sum.inl i := by
  simp [TwoPointDiagram.intervalBlockLegEquiv, twoPointExternalLeg]

/-- Under interval-block reindexing, an interaction leg becomes exactly
its incident original ambient leg, without changing the interaction slot.
This is the incidence correspondence used when transporting internal paths. -/
theorem TwoPointDiagram.intervalBlockLegEquiv_interaction
    (d : TwoPointDiagram ExternalLabel InternalLabel N S)
    (earlier later : Fin (2 * (2 * S.card + 1)))
    (hsepLater : ¬ (d.vertexGraphWithoutPropagator later).Reachable
      (Sum.inl (0 : Fin 2)) (Sum.inl (1 : Fin 2)))
    (v : ↥(interactionSector (d.verticesBetweenCuts earlier later)))
    (l : Fin 4) :
    (d.intervalBlockLegEquiv earlier later hsepLater)
      (twoPointInteractionLeg v l) =
        Sum.inr ((d.intervalInteractionLegEquiv earlier later hsepLater) (v, l)) := by
  simp [TwoPointDiagram.intervalBlockLegEquiv, twoPointInteractionLeg]

/-- Make a standalone two-point pairing diagram on an interval, replacing
the two cut propagators by external legs. The caller supplies labels for
these artificial boundary ports: they are not inherited from the original
physical external vertices. This applies even when the two cuts are not
consecutive (such a block need not be 1PI). -/
noncomputable def TwoPointDiagram.intervalBlock
    (d : TwoPointDiagram ExternalLabel InternalLabel N S)
    (boundaryLabels : Fin 2 → ExternalLabel)
    (earlier later : Fin (2 * (2 * S.card + 1)))
    (hsepLater : ¬ (d.vertexGraphWithoutPropagator later).Reachable
      (Sum.inl (0 : Fin 2)) (Sum.inl (1 : Fin 2)))
    (hEarlier : d.HasIntervalBoundaryEndpoint earlier later earlier)
    (hLater : d.HasIntervalBoundaryEndpoint earlier later later)
    (hne : earlier ≠ later)
    (hpne : d.pairing.partner earlier ≠ later) :
    TwoPointDiagram ExternalLabel InternalLabel N
      (interactionSector (d.verticesBetweenCuts earlier later)) where
  externalLabel := boundaryLabels
  vertexLabel v := d.vertexLabel
    ⟨v.1, interactionSector_subset (d.verticesBetweenCuts earlier later) v.2⟩
  pairing :=
    (d.intervalAugmentedPairing earlier later hEarlier hLater hne hpne).transport
      (d.intervalBlockLegEquiv earlier later hsepLater)

@[simp]
theorem TwoPointDiagram.intervalBlock_externalLabel
    (d : TwoPointDiagram ExternalLabel InternalLabel N S)
    (boundaryLabels : Fin 2 → ExternalLabel)
    (earlier later : Fin (2 * (2 * S.card + 1)))
    (hsepLater : ¬ (d.vertexGraphWithoutPropagator later).Reachable
      (Sum.inl (0 : Fin 2)) (Sum.inl (1 : Fin 2)))
    (hEarlier : d.HasIntervalBoundaryEndpoint earlier later earlier)
    (hLater : d.HasIntervalBoundaryEndpoint earlier later later)
    (hne : earlier ≠ later)
    (hpne : d.pairing.partner earlier ≠ later) :
    (d.intervalBlock boundaryLabels earlier later hsepLater hEarlier hLater hne hpne).externalLabel =
      boundaryLabels := rfl

section PartnerCorrespondence

variable (d : TwoPointDiagram ExternalLabel InternalLabel N S)
    (boundaryLabels : Fin 2 → ExternalLabel)
    (earlier later : Fin (2 * (2 * S.card + 1)))
    (hsepLater : ¬ (d.vertexGraphWithoutPropagator later).Reachable
      (Sum.inl (0 : Fin 2)) (Sum.inl (1 : Fin 2)))
    (hEarlier : d.HasIntervalBoundaryEndpoint earlier later earlier)
    (hLater : d.HasIntervalBoundaryEndpoint earlier later later)
    (hne : earlier ≠ later)
    (hpne : d.pairing.partner earlier ≠ later)

/-- Each new external port is paired with its interval-facing cut endpoint. -/
theorem TwoPointDiagram.intervalAugmentedPairing_partner_external (i : Fin 2) :
    (d.intervalAugmentedPairing earlier later hEarlier hLater hne hpne).partner
      (Sum.inl i) =
        Sum.inr ((d.intervalBoundaryInteriorLegEquiv earlier later
          hEarlier hLater hne hpne) (Sum.inl i)) := by
  exact PairingOn.ofSplit_partner_inl
    (intervalAugmentedLegEquiv d earlier later hEarlier hLater hne hpne)
    (PairingOn.sumSwap (Fin 2)) (d.interiorPairing earlier later) (Sum.inl i)

/-- The augmented pairing preserves the restricted interior partner. -/
theorem TwoPointDiagram.intervalAugmentedPairing_partner_interior
    (i : {leg : Fin (2 * (2 * S.card + 1)) // d.IsInteriorLeg earlier later leg}) :
    (d.intervalAugmentedPairing earlier later hEarlier hLater hne hpne).partner
      (Sum.inr ((d.intervalBoundaryInteriorLegEquiv earlier later
        hEarlier hLater hne hpne) (Sum.inr i))) =
        Sum.inr ((d.intervalBoundaryInteriorLegEquiv earlier later
          hEarlier hLater hne hpne)
          (Sum.inr ((d.interiorPairing earlier later).partner i))) := by
  exact PairingOn.ofSplit_partner_inr
    (intervalAugmentedLegEquiv d earlier later hEarlier hLater hne hpne)
    (PairingOn.sumSwap (Fin 2)) (d.interiorPairing earlier later) i

/-- The flattened block's partner is conjugate to the augmented pairing. -/
theorem TwoPointDiagram.intervalBlock_partner_equiv
    (p : Fin (2 * (2 * (interactionSector
      (d.verticesBetweenCuts earlier later)).card + 1))) :
    (d.intervalBlockLegEquiv earlier later hsepLater)
      ((d.intervalBlock boundaryLabels earlier later hsepLater
        hEarlier hLater hne hpne).pairing.partner p) =
      (d.intervalAugmentedPairing earlier later hEarlier hLater hne hpne).partner
        ((d.intervalBlockLegEquiv earlier later hsepLater) p) := by
  simp only [TwoPointDiagram.intervalBlock, PairingOn.transport_partner,
    Equiv.apply_symm_apply]

/-- The standalone block's new external leg connects to its boundary endpoint. -/
theorem TwoPointDiagram.intervalBlock_partner_external (i : Fin 2) :
    (d.intervalBlockLegEquiv earlier later hsepLater)
      ((d.intervalBlock boundaryLabels earlier later hsepLater
        hEarlier hLater hne hpne).pairing.partner
          (twoPointExternalLeg (interactionSector
            (d.verticesBetweenCuts earlier later)) i)) =
      Sum.inr ((d.intervalBoundaryInteriorLegEquiv earlier later
        hEarlier hLater hne hpne) (Sum.inl i)) := by
  rw [d.intervalBlock_partner_equiv boundaryLabels earlier later
    hsepLater hEarlier hLater hne hpne]
  rw [d.intervalBlockLegEquiv_external earlier later hsepLater i,
    d.intervalAugmentedPairing_partner_external earlier later
      hEarlier hLater hne hpne]

/-- Under interval-block reindexing, the partner of an interior leg
agrees with its ambient pairing partner. This concrete incidence
equation subsumes the intermediate restricted-pairing representation. -/
theorem TwoPointDiagram.intervalBlock_partner_interior_ambient
    (i : {leg : Fin (2 * (2 * S.card + 1)) // d.IsInteriorLeg earlier later leg}) :
    (d.intervalBlockLegEquiv earlier later hsepLater)
      ((d.intervalBlock boundaryLabels earlier later hsepLater
        hEarlier hLater hne hpne).pairing.partner
        ((d.intervalBlockLegEquiv earlier later hsepLater).symm
          (Sum.inr (⟨i.1, i.2.1⟩ : {leg : Fin (2 * (2 * S.card + 1)) //
            twoPointVertexOfLeg leg ∈ d.verticesBetweenCuts earlier later})))) =
      Sum.inr (⟨d.pairing.partner i.1,
        ((d.isInteriorLeg_partner_iff earlier later i.1).mp i.2).1⟩ :
        {leg : Fin (2 * (2 * S.card + 1)) //
          twoPointVertexOfLeg leg ∈ d.verticesBetweenCuts earlier later}) := by
  have h :
      (d.intervalBlockLegEquiv earlier later hsepLater)
        ((d.intervalBlock boundaryLabels earlier later hsepLater
          hEarlier hLater hne hpne).pairing.partner
            ((d.intervalBlockLegEquiv earlier later hsepLater).symm
              (Sum.inr ((d.intervalBoundaryInteriorLegEquiv earlier later
                hEarlier hLater hne hpne) (Sum.inr i))))) =
        Sum.inr ((d.intervalBoundaryInteriorLegEquiv earlier later
          hEarlier hLater hne hpne)
          (Sum.inr ((d.interiorPairing earlier later).partner i))) := by
    rw [d.intervalBlock_partner_equiv boundaryLabels earlier later
      hsepLater hEarlier hLater hne hpne,
      Equiv.apply_symm_apply,
      d.intervalAugmentedPairing_partner_interior earlier later
        hEarlier hLater hne hpne]
  change
    (d.intervalBlockLegEquiv earlier later hsepLater)
      ((d.intervalBlock boundaryLabels earlier later hsepLater
        hEarlier hLater hne hpne).pairing.partner
        ((d.intervalBlockLegEquiv earlier later hsepLater).symm
          (Sum.inr (⟨i.1, i.2.1⟩ : {leg : Fin (2 * (2 * S.card + 1)) //
            twoPointVertexOfLeg leg ∈ d.verticesBetweenCuts earlier later})))) =
      Sum.inr (⟨((d.interiorPairing earlier later).partner i).1,
        ((d.interiorPairing earlier later).partner i).2.1⟩ :
        {leg : Fin (2 * (2 * S.card + 1)) //
          twoPointVertexOfLeg leg ∈ d.verticesBetweenCuts earlier later}) at h
  simpa only [TwoPointDiagram.interiorPairing, Combinatorics.PairingOn.restrict_partner_val] using h

end PartnerCorrespondence

/-- Strictly nested, external-separating cuts have two distinct interval-facing
endpoints. This packages exactly the boundary data needed by `intervalBlock`
without assuming either endpoint orientation. -/
theorem TwoPointDiagram.strictCuts_boundaryData
    (d : TwoPointDiagram ExternalLabel InternalLabel N S)
    (hconnected : d.IsExternallyConnected)
    (earlier later : Fin (2 * (2 * S.card + 1)))
    (hstrict :
      (d.vertexGraphWithoutPropagator earlier).componentBlock (Sum.inl (0 : Fin 2)) ⊂
        (d.vertexGraphWithoutPropagator later).componentBlock (Sum.inl (0 : Fin 2)))
    (hsepEarlier : ¬ (d.vertexGraphWithoutPropagator earlier).Reachable
      (Sum.inl (0 : Fin 2)) (Sum.inl (1 : Fin 2)))
    (hsepLater : ¬ (d.vertexGraphWithoutPropagator later).Reachable
      (Sum.inl (0 : Fin 2)) (Sum.inl (1 : Fin 2))) :
    earlier ≠ later ∧ d.pairing.partner earlier ≠ later ∧
      d.HasIntervalBoundaryEndpoint earlier later earlier ∧
      d.HasIntervalBoundaryEndpoint earlier later later := by
  have hne : earlier ≠ later := by
    intro heq
    subst later
    exact (lt_irrefl _) hstrict
  have hpne : d.pairing.partner earlier ≠ later := by
    intro heq
    subst later
    have hcut : d.vertexGraphWithoutPropagator (d.pairing.partner earlier) =
        d.vertexGraphWithoutPropagator earlier :=
      d.pairing.vertexGraphWithoutPair_partner twoPointVertexOfLeg earlier
    rw [hcut] at hstrict
    exact (lt_irrefl _) hstrict
  have hpne' : d.pairing.partner later ≠ earlier := by
    intro heq
    apply hpne
    have h := congrArg d.pairing.partner heq
    rw [d.pairing.partner_involutive later] at h
    exact h.symm
  exact ⟨hne, hpne,
    d.earlierCut_endpoints_opposite_interval_sides
      hconnected earlier later hstrict.le hsepEarlier hne hpne,
    d.laterCut_endpoints_opposite_interval_sides
      hconnected earlier later hstrict.le hsepLater hne.symm hpne'⟩

end Common
end SecondQuantization
