import LeanCondensedMatter.Math.Combinatorics.PerfectPairing.Core
import LeanCondensedMatter.Math.Combinatorics.Shuffle.FamilySlotShuffle
import LeanCondensedMatter.SecondQuantization.Common.Diagrammatics.ExternalInsertion.TimeOrder
import LeanCondensedMatter.SecondQuantization.Common.Diagrammatics.ExternalInsertion.Core.SlotCongr
import LeanCondensedMatter.SecondQuantization.Common.Diagrammatics.ExternalInsertion.Components.ComponentRestriction
import LeanCondensedMatter.SecondQuantization.Common.Diagrammatics.ExternalInsertion.Pairing.MixedOrder

set_option linter.style.header false

/-!
# Component-local mixed-order external-insertion data

A restricted external-insertion component retains its interaction vertices as a subset of the
ambient slots. Increasing reindexing assigns consecutive `Fin m` slots and pulls back the times.
The mixed-position shuffle combines inverse local time orders, the fixed component leg shuffle,
and the ambient time order. The normalized-pair equivalence belongs to
`Pairing.ComponentMixedPairEquiv`; timed-field and thermal-kernel locality belong to Fermionic
consumers.
-/

namespace SecondQuantization
namespace Common

variable {ExternalLabel InternalLabel : Type*}

/-- Reindex one connected component by consecutive interaction slots while preserving the canonical
component external order and restricted pairing. -/
noncomputable def ExternalInsertionDiagram.componentOrderedDiagram {E n : ℕ}
    (d : ExternalInsertionDiagram ExternalLabel InternalLabel E n
      (Finset.univ : Finset (Fin n)))
    (B : d.vertexGraph.componentPartition.parts) :
    ExternalInsertionDiagram ExternalLabel InternalLabel (d.externalPairCount B)
      (interactionSector B.1).card Finset.univ :=
  (d.restrictComponent B).slotCongr
    (Combinatorics.standardSlotEquiv (interactionSector B.1))

/-- Vertex weights factor over the standardized connected components in any commutative monoid. -/
theorem ExternalInsertionDiagram.vertexWeight_eq_prod_componentOrderedDiagram
    {E n : ℕ} {M : Type*} [CommMonoid M]
    (d : ExternalInsertionDiagram ExternalLabel InternalLabel E n
      (Finset.univ : Finset (Fin n))) (w : InternalLabel → M) :
    d.vertexWeight w = ∏ B : d.vertexGraph.componentPartition.parts,
      (d.componentOrderedDiagram B).vertexWeight w := by
  classical
  calc
    _ = ∏ B : d.vertexGraph.componentPartition.parts, (d.restrictComponent B).vertexWeight w := by
      simpa only [ExternalInsertionDiagram.vertexWeight, ExternalInsertionDiagram.restrictComponent,
        ExternalInsertionDiagram.ofData_vertexLabel] using
        (prod_eq_prod_interactionSectors d.vertexGraph (fun v => w (d.vertexLabel v)))
    _ = _ := by
      apply Finset.prod_congr rfl
      intro B _
      rw [ExternalInsertionDiagram.componentOrderedDiagram, ExternalInsertionDiagram.slotCongr_vertexWeight]

/-- External times of one component in its canonical increasing external-slot order. -/
noncomputable def ExternalInsertionDiagram.componentExternalTime {E n : ℕ}
    (d : ExternalInsertionDiagram ExternalLabel InternalLabel E n
      (Finset.univ : Finset (Fin n)))
    (externalTime : Fin (2 * E) → ℝ)
    (B : d.vertexGraph.componentPartition.parts) :
    Fin (2 * d.externalPairCount B) → ℝ :=
  fun e => externalTime (d.externalSectorOrderIso B e).1

/-- Interaction times of one component in canonical increasing local interaction-slot order. -/
noncomputable def ExternalInsertionDiagram.componentInteractionTime {E n : ℕ}
    (d : ExternalInsertionDiagram ExternalLabel InternalLabel E n
      (Finset.univ : Finset (Fin n))) (σ : Fin n → ℝ)
    (B : d.vertexGraph.componentPartition.parts) :
    Fin (interactionSector B.1).card → ℝ :=
  fun v => σ ((interactionSector B.1).orderIsoOfFin rfl v).1

/-- Embed a component-local canonical atomic leg into the ambient canonical atomic-leg order. -/
noncomputable def ExternalInsertionDiagram.componentOrderedLeg {E n : ℕ}
    (d : ExternalInsertionDiagram ExternalLabel InternalLabel E n
      (Finset.univ : Finset (Fin n)))
    (B : d.vertexGraph.componentPartition.parts) :
    Fin (2 * d.externalPairCount B) ⊕ (Fin (interactionSector B.1).card × Fin 4) →
      Fin (2 * E) ⊕ (Fin n × Fin 4) :=
  Sum.map (fun e => (d.externalSectorOrderIso B e).1)
    (Prod.map (fun v => ((interactionSector B.1).orderIsoOfFin rfl v).1) id)

/-- Embed a component-local mixed-time atomic position into the ambient mixed-time atomic order by
preserving the represented canonical leg. -/
noncomputable def ExternalInsertionDiagram.componentMixedPosition {E n : ℕ}
    (d : ExternalInsertionDiagram ExternalLabel InternalLabel E n
      (Finset.univ : Finset (Fin n)))
    (externalTime : Fin (2 * E) → ℝ) (σ : Fin n → ℝ)
    (B : d.vertexGraph.componentPartition.parts) :
    Fin (2 * (2 * (interactionSector B.1).card + d.externalPairCount B)) →
      Fin (2 * (2 * n + E)) :=
  fun p =>
    externalInsertionMixedTimeOrderedAtomicLegPosition externalTime σ
      (d.componentOrderedLeg B
        (externalInsertionMixedTimeOrderedAtomicLegEquiv
          (d.componentExternalTime externalTime B)
          (d.componentInteractionTime σ B) p))

/-- The canonical embedding of one component's mixed positions preserves their mixed-time order. -/
theorem ExternalInsertionDiagram.componentMixedPosition_strictMono {E n : ℕ}
    (d : ExternalInsertionDiagram ExternalLabel InternalLabel E n
      (Finset.univ : Finset (Fin n)))
    (externalTime : Fin (2 * E) → ℝ) (σ : Fin n → ℝ)
    (B : d.vertexGraph.componentPartition.parts) :
    StrictMono (d.componentMixedPosition externalTime σ B) := by
  let T := interactionSector B.1
  exact externalInsertionMixedTimeOrderedAtomicLegPosition_map_strictMono
    (fExternal := fun e => (d.externalSectorOrderIso B e).1)
    (fInteraction := fun v : Fin T.card => (T.orderIsoOfFin rfl v).1)
    (fun _ _ hab => (d.externalSectorOrderIso B).strictMono hab)
    (fun _ _ hab => (T.orderIsoOfFin rfl).strictMono hab)
    externalTime σ

/-- Undo the local ordering, embed the fixed leg, then apply the ambient ordering.
Increasing slot standardization leaves the fixed position unchanged. -/
private theorem ExternalInsertionDiagram.componentLegShuffle_mixedPosition
    {E n : ℕ}
    (d : ExternalInsertionDiagram ExternalLabel InternalLabel E n
      (Finset.univ : Finset (Fin n)))
    (externalTime : Fin (2 * E) → ℝ) (σ : Fin n → ℝ)
    (B : d.vertexGraph.componentPartition.parts)
    (p : Fin (2 * (2 * (interactionSector B.1).card + d.externalPairCount B))) :
    (externalInsertionMixedTimeAmbientPositionEquiv externalTime σ).symm
      (d.componentLegShuffle.slotEquiv ⟨B,
        (externalInsertionStandardToMixedAtomicPositionEquiv
          (d.componentExternalTime externalTime B)
          (d.componentInteractionTime σ B)).symm p⟩) =
      d.componentMixedPosition externalTime σ B p := by
  let T := interactionSector B.1
  have hfixed (leg : Fin (2 * d.externalPairCount B) ⊕ (Fin T.card × Fin 4)) :
      (externalInsertionFullSlotLegEquiv E n).symm
          (d.componentOrderedLeg B leg) =
        d.componentDiagramLeg B
          ((externalInsertionLegCongr (E := d.externalPairCount B)
            (Combinatorics.standardSlotEquiv T)).symm
            ((externalInsertionFullSlotLegEquiv (d.externalPairCount B) T.card).symm leg)) := by
    cases leg with
    | inl e =>
        change _ = d.componentDiagramLeg B
          (externalInsertionLegCongr (Combinatorics.standardSlotEquiv T).symm
            (externalInsertionExternalLeg (d.externalPairCount B) _ e))
        rw [externalInsertionLegCongr_externalLeg, d.componentDiagramLeg_external B]
        rfl
    | inr vl =>
        rcases vl with ⟨v, l⟩
        change _ = d.componentDiagramLeg B
          (externalInsertionLegCongr (E := d.externalPairCount B)
            (Combinatorics.standardSlotEquiv T).symm
            (externalInsertionInteractionLeg ⟨v, Finset.mem_univ _⟩ l))
        rw [externalInsertionLegCongr_interactionLeg, d.componentDiagramLeg_interaction B]
        rfl
  apply (externalInsertionMixedTimeAmbientPositionEquiv externalTime σ).injective
  unfold ExternalInsertionDiagram.componentMixedPosition
  rw [Equiv.apply_symm_apply, d.componentLegShuffle_slotEquiv_apply,
    externalInsertionMixedTimeAmbientPositionEquiv_legPosition,
    hfixed, ← externalInsertionFullSlotLegEquiv_mixedTimeAmbientPositionEquiv,
    Equiv.symm_apply_apply, externalInsertionLegCongr_standardize]
  rfl

/-- The ambient mixed-order pairing partner of an embedded component position is the embedding of
the component mixed-order pairing partner. -/
theorem ExternalInsertionDiagram.pairingInMixedOrder_partner_componentMixedPosition
    {E n : ℕ}
    (d : ExternalInsertionDiagram ExternalLabel InternalLabel E n
      (Finset.univ : Finset (Fin n)))
    (externalTime : Fin (2 * E) → ℝ) (σ : Fin n → ℝ)
    (B : d.vertexGraph.componentPartition.parts)
    (p : Fin (2 * (2 * (interactionSector B.1).card + d.externalPairCount B))) :
    (d.pairingInMixedOrder externalTime σ).partner
        (d.componentMixedPosition externalTime σ B p) =
      d.componentMixedPosition externalTime σ B
        (((d.componentOrderedDiagram B).pairingInMixedOrder
          (d.componentExternalTime externalTime B)
          (d.componentInteractionTime σ B)).partner p) := by
  have hlocal :
      (d.componentOrderedDiagram B).pairingInMixedOrder
          (d.componentExternalTime externalTime B) (d.componentInteractionTime σ B) =
        (d.restrictComponent B).pairing.transport
          (externalInsertionStandardToMixedAtomicPositionEquiv
            (d.componentExternalTime externalTime B) (d.componentInteractionTime σ B)).symm :=
    ExternalInsertionDiagram.supportSlotCongr_pairingInMixedOrder _
      (d.restrictComponent B) (d.componentExternalTime externalTime B) σ
  rw [← d.componentLegShuffle_mixedPosition, ← d.componentLegShuffle_mixedPosition, hlocal]
  simp only [ExternalInsertionDiagram.pairingInMixedOrder, Combinatorics.PairingOn.transport_partner,
    Equiv.symm_symm, Equiv.apply_symm_apply, Equiv.symm_apply_apply,
    d.componentLegShuffle_slotEquiv_apply, d.componentDiagramLeg_restrictComponent_pairing_partner]

/-- The canonical family shuffle from component-local mixed atomic positions to the ambient
mixed-time atomic positions. -/
noncomputable def ExternalInsertionDiagram.componentMixedPositionShuffle
    {E n : ℕ}
    (d : ExternalInsertionDiagram ExternalLabel InternalLabel E n
      (Finset.univ : Finset (Fin n)))
    (externalTime : Fin (2 * E) → ℝ) (σ : Fin n → ℝ) :
    Combinatorics.FamilySlotShuffleTo
      (fun B : d.vertexGraph.componentPartition.parts =>
        2 * (2 * (interactionSector B.1).card + d.externalPairCount B))
      (2 * (2 * n + E)) where
  slotEquiv := (Equiv.sigmaCongrRight fun B : d.vertexGraph.componentPartition.parts =>
    (externalInsertionStandardToMixedAtomicPositionEquiv
      (d.componentExternalTime externalTime B) (d.componentInteractionTime σ B)).symm).trans
    (d.componentLegShuffle.slotEquiv.trans
      (externalInsertionMixedTimeAmbientPositionEquiv externalTime σ).symm)
  strictMono := fun B a b hab => by
    have h := d.componentMixedPosition_strictMono externalTime σ B hab
    rw [← d.componentLegShuffle_mixedPosition, ← d.componentLegShuffle_mixedPosition] at h
    exact h

@[simp]
theorem ExternalInsertionDiagram.componentMixedPositionShuffle_slotEquiv_apply
    {E n : ℕ}
    (d : ExternalInsertionDiagram ExternalLabel InternalLabel E n
      (Finset.univ : Finset (Fin n)))
    (externalTime : Fin (2 * E) → ℝ) (σ : Fin n → ℝ)
    (B : d.vertexGraph.componentPartition.parts)
    (p : Fin (2 * (2 * (interactionSector B.1).card + d.externalPairCount B))) :
    (d.componentMixedPositionShuffle externalTime σ).slotEquiv ⟨B, p⟩ =
      d.componentMixedPosition externalTime σ B p := by
  simp only [ExternalInsertionDiagram.componentMixedPositionShuffle, Equiv.trans_apply,
    Equiv.sigmaCongrRight_apply, d.componentLegShuffle_mixedPosition]

end Common
end SecondQuantization
