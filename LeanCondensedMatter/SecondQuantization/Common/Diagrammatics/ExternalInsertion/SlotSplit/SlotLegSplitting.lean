import LeanCondensedMatter.SecondQuantization.Common.Diagrammatics.ExternalInsertion.Core.Diagram
import LeanCondensedMatter.Math.Combinatorics.PerfectPairing.VertexDiagram
import LeanCondensedMatter.Math.Combinatorics.FiniteSetDecomposition

set_option linter.style.header false

/-!
# Slot splitting for arbitrary external-insertion diagrams

A subset `T` of interaction vertices divides the ambient legs into two sectors: all external
insertions together with the four legs of vertices in `T`, and the four legs of vertices in
`S \ T`.

A pairing that does not cross this split is equivalent to an external-insertion diagram on `T`
and an ordinary quartic diagram on the complementary slots. Connectivity is deliberately absent
from this layer; later consumers choose `T` from externally supported components.
-/

namespace SecondQuantization
namespace Common

open Combinatorics

variable {ExternalLabel InternalLabel : Type*} {E N : ℕ}

/-- The ambient external-insertion legs presented as the legs of `T`, including every external
leg, together with the quartic legs of `S \ T`. -/
noncomputable def externalInsertionSlotLegSplitting
    {S T : Finset (Fin N)} (h : T ⊆ S) :
    Combinatorics.PositionSplitting
      (2 * T.card + E)
      (2 * (S \ T).card)
      (2 * S.card + E) :=
  (Equiv.sumCongr (externalInsertionLegEquiv E T) (FiniteIndex.evenBlockFinsetEquiv 2 (S \ T))).trans
    (((Equiv.sumAssoc (Fin (2 * E)) (↥T × Fin 4) (↥(S \ T) × Fin 4)).trans
      (Equiv.sumCongr (Equiv.refl (Fin (2 * E)))
        ((Equiv.sumProdDistrib (↥T) (↥(S \ T)) (Fin 4)).symm.trans
          (Equiv.prodCongr (Combinatorics.subsetSumSdiffEquiv h) (Equiv.refl (Fin 4)))))).trans
      (externalInsertionLegEquiv E S).symm)

/-- External legs land on the left side unchanged. -/
@[simp]
theorem externalInsertionSlotLegSplitting_external
    {S T : Finset (Fin N)} (h : T ⊆ S) (e : Fin (2 * E)) :
    externalInsertionSlotLegSplitting (E := E) h
        (Sum.inl ((externalInsertionLegEquiv E T).symm (Sum.inl e))) =
      (externalInsertionLegEquiv E S).symm (Sum.inl e) := by
  simp [externalInsertionSlotLegSplitting]

/-- A left interaction leg lands on the corresponding ambient interaction leg. -/
@[simp]
theorem externalInsertionSlotLegSplitting_left_interaction
    {S T : Finset (Fin N)} (h : T ⊆ S)
    (v : ↥T) (l : Fin 4) :
    externalInsertionSlotLegSplitting (E := E) h
        (Sum.inl ((externalInsertionLegEquiv E T).symm (Sum.inr (v, l)))) =
      (externalInsertionLegEquiv E S).symm
        (Sum.inr (⟨v.1, h v.2⟩, l)) := by
  simp [externalInsertionSlotLegSplitting]

/-- A right quartic leg lands on the corresponding ambient interaction leg. -/
@[simp]
theorem externalInsertionSlotLegSplitting_right_interaction
    {S T : Finset (Fin N)} (h : T ⊆ S)
    (v : ↥(S \ T)) (l : Fin 4) :
    externalInsertionSlotLegSplitting (E := E) h
        (Sum.inr ((FiniteIndex.evenBlockFinsetEquiv 2 (S \ T)).symm (v, l))) =
      (externalInsertionLegEquiv E S).symm
        (Sum.inr (⟨v.1, (Finset.mem_sdiff.mp v.2).1⟩, l)) := by
  simp [externalInsertionSlotLegSplitting]

/-- The ordered right coordinate represents its ambient quartic interaction leg. -/
theorem externalInsertionSlotLegSplitting_orderedRight_apply
    {E N : ℕ} (T : Finset (Fin N))
    (p : Fin (2 * (2 * ((Finset.univ : Finset (Fin N)) \ T).card))) :
    let S := (Finset.univ : Finset (Fin N)) \ T
    let order : Fin S.card ≃ ↥S := (S.orderIsoOfFin rfl).toEquiv
    externalInsertionSlotLegSplitting (E := E) (Finset.subset_univ T) (Sum.inr p) =
      externalInsertionInteractionLeg (E := E)
        (⟨(order (FiniteIndex.evenBlockEquiv 2 S.card p).1).1, Finset.mem_univ _⟩ :
          ↥(Finset.univ : Finset (Fin N))) (FiniteIndex.evenBlockEquiv 2 S.card p).2 := by
  intro S order
  calc
    _ = externalInsertionSlotLegSplitting (E := E) (Finset.subset_univ T)
        (Sum.inr ((FiniteIndex.evenBlockFinsetEquiv 2 S).symm
          ((FiniteIndex.evenBlockFinsetEquiv 2 S) p))) := by
      rw [Equiv.symm_apply_apply]
    _ = _ := externalInsertionSlotLegSplitting_right_interaction
      (E := E) (Finset.subset_univ T) _ _

/-- The external-support side of the canonical fixed slot splitting preserves the
flattened order: external legs stay first, and the increasing support vertices retain
the order of their four local legs. -/
theorem externalInsertionSlotLegSplitting_left_strictMono
    {E N : ℕ} (T : Finset (Fin N)) :
    StrictMono (fun p : Fin (2 * (2 * T.card + E)) =>
      externalInsertionSlotLegSplitting (E := E) (Finset.subset_univ T)
        (Sum.inl p)) := by
  refine externalInsertionLegMap_strictMono
    (E := E) (E' := E) (T := T) (S := (Finset.univ : Finset (Fin N)))
    (Finset.subset_univ T) _ id (fun _ _ h => h) ?_ ?_
  · intro e
    exact externalInsertionSlotLegSplitting_external (E := E) (Finset.subset_univ T) e
  · intro v l
    exact externalInsertionSlotLegSplitting_left_interaction (E := E)
      (Finset.subset_univ T) v l

/-- The canonically ordered vacuum-sector legs retain their flat order when inserted
into the ambient fixed-order external-insertion leg array. -/
theorem externalInsertionSlotLegSplitting_orderedRight_strictMono
    {E N : ℕ} (T : Finset (Fin N)) :
    let S := (Finset.univ : Finset (Fin N)) \ T
    StrictMono (fun p : Fin (2 * (2 * S.card)) =>
      externalInsertionSlotLegSplitting (E := E) (Finset.subset_univ T) (Sum.inr p)) := by
  intro S p q hpq
  change externalInsertionSlotLegSplitting (E := E) (Finset.subset_univ T) (Sum.inr p) <
    externalInsertionSlotLegSplitting (E := E) (Finset.subset_univ T) (Sum.inr q)
  rw [externalInsertionSlotLegSplitting_orderedRight_apply (E := E) T p,
    externalInsertionSlotLegSplitting_orderedRight_apply (E := E) T q,
    externalInsertionInteractionLeg_lt_iff]
  have hlex := (FiniteIndex.blockEquiv_lt_iff
    (show 2 * (2 * S.card) = S.card * 4 by omega) p q).mp hpq
  rcases hlex with hv | ⟨h, hl⟩
  · exact Or.inl ((S.orderIsoOfFin rfl).strictMono hv)
  · refine Or.inr ⟨?_, hl⟩
    apply Subtype.ext
    exact congrArg (fun i => ((S.orderIsoOfFin rfl) i).1) h

/-- The slot split with the vacuum legs indexed by their incident vertices.
The external sector retains its existing atomic coordinates. -/
noncomputable def externalInsertionDependentSlotLegSplitting
    {S T : Finset (Fin N)} (h : T ⊆ S) :
    Fin (2 * (2 * T.card + E)) ⊕ (Σ _ : ↥(S \ T), Fin 4) ≃ Fin (2 * (2 * S.card + E)) :=
  (Equiv.sumCongr (Equiv.refl (Fin (2 * (2 * T.card + E))))
    ((Equiv.sigmaEquivProd ↥(S \ T) (Fin 4)).trans
      (FiniteIndex.evenBlockFinsetEquiv 2 (S \ T)).symm)).trans
    (externalInsertionSlotLegSplitting (E := E) h)

universe u

/-- A binary leg family is a disjoint sum of its two native leg types. -/
private def slotSplitLegTag (α β : Type u) :
    (Σ b : Bool, if b then β else α) ≃ α ⊕ β where
  toFun
    | ⟨false, i⟩ => Sum.inl i
    | ⟨true, i⟩ => Sum.inr i
  invFun
    | Sum.inl i => ⟨false, i⟩
    | Sum.inr i => ⟨true, i⟩
  left_inv := by rintro ⟨b, i⟩; cases b <;> rfl
  right_inv := by rintro (i | i) <;> rfl

private def slotSplitPairings {α β : Type u} (P : PairingOn α) (Q : PairingOn β) :
    ∀ b : Bool, PairingOn (if b then β else α)
  | false => P
  | true => Q

/-- Reconstruct an external-insertion diagram from an external-bearing piece and a quartic
complementary piece. -/
noncomputable def ExternalInsertionDiagram.ofSlotSplit
    {S T : Finset (Fin N)} (h : T ⊆ S)
    (ext : ExternalInsertionDiagram ExternalLabel InternalLabel E N T)
    (vac : Combinatorics.VertexDiagram (fun _ : InternalLabel => Fin 4) (S \ T)) :
    ExternalInsertionDiagram ExternalLabel InternalLabel E N S :=
  ExternalInsertion.assembleFamily
    ((externalInsertionDependentSlotLegSplitting (E := E) h).symm.trans
      (slotSplitLegTag _ _).symm)
    ext.externalLabel
    (fun v => if hv : (v : Fin N) ∈ T then ext.vertexLabel ⟨v, hv⟩
      else vac.vertexLabel ⟨v, Finset.mem_sdiff.mpr ⟨v.2, hv⟩⟩)
    (slotSplitPairings ext.pairing vac.pairing)

/-- Reassembly retains the external labels of the external-bearing piece. -/
@[simp]
theorem ExternalInsertionDiagram.ofSlotSplit_externalLabel
    {S T : Finset (Fin N)} (h : T ⊆ S)
    (ext : ExternalInsertionDiagram ExternalLabel InternalLabel E N T)
    (vac : Combinatorics.VertexDiagram (fun _ : InternalLabel => Fin 4) (S \ T)) (e : Fin (2 * E)) :
    (ExternalInsertionDiagram.ofSlotSplit h ext vac).externalLabel e =
      ext.externalLabel e := rfl

@[simp]
theorem ExternalInsertionDiagram.ofSlotSplit_pairing
    {S T : Finset (Fin N)} (h : T ⊆ S)
    (ext : ExternalInsertionDiagram ExternalLabel InternalLabel E N T)
    (vac : Combinatorics.VertexDiagram (fun _ : InternalLabel => Fin 4) (S \ T)) :
    (ExternalInsertionDiagram.ofSlotSplit h ext vac).pairing =
      PairingOn.ofSplit (externalInsertionDependentSlotLegSplitting (E := E) h)
        ext.pairing vac.pairing := by
  simp only [ExternalInsertionDiagram.ofSlotSplit, ExternalInsertion.assembleFamily,
    ExternalInsertionDiagram.ofData_pairing]
  apply PairingOn.ext
  apply Equiv.ext
  intro p
  obtain ⟨x, rfl⟩ := (externalInsertionDependentSlotLegSplitting (E := E) h).surjective p
  cases x with
  | inl i =>
      rw [PairingOn.ofSplit_partner_inl, PairingOn.transport_partner]
      simp [slotSplitLegTag, slotSplitPairings]
  | inr i =>
      rw [PairingOn.ofSplit_partner_inr, PairingOn.transport_partner]
      simp [slotSplitLegTag, slotSplitPairings]


theorem ExternalInsertionDiagram.ofSlotSplit_vertexLabel_of_mem
    {S T : Finset (Fin N)} (h : T ⊆ S)
    (ext : ExternalInsertionDiagram ExternalLabel InternalLabel E N T)
    (vac : Combinatorics.VertexDiagram (fun _ : InternalLabel => Fin 4) (S \ T))
    (v : ↥S) (hv : (v : Fin N) ∈ T) :
    (ExternalInsertionDiagram.ofSlotSplit h ext vac).vertexLabel v =
      ext.vertexLabel ⟨v, hv⟩ := dite_eq_left hv

theorem ExternalInsertionDiagram.ofSlotSplit_vertexLabel_of_not_mem
    {S T : Finset (Fin N)} (h : T ⊆ S)
    (ext : ExternalInsertionDiagram ExternalLabel InternalLabel E N T)
    (vac : Combinatorics.VertexDiagram (fun _ : InternalLabel => Fin 4) (S \ T))
    (v : ↥S) (hv : (v : Fin N) ∉ T) :
    (ExternalInsertionDiagram.ofSlotSplit h ext vac).vertexLabel v =
      vac.vertexLabel ⟨v, Finset.mem_sdiff.mpr ⟨v.2, hv⟩⟩ := dite_eq_right hv


/-- Reassembling disjoint external-support and vacuum diagrams multiplies their local
interaction-vertex weights, independently of the pairings or particle statistics. -/
theorem ExternalInsertionDiagram.ofSlotSplit_vertexWeight
    {M : Type*} [CommMonoid M]
    {S T : Finset (Fin N)} (h : T ⊆ S)
    (ext : ExternalInsertionDiagram ExternalLabel InternalLabel E N T)
    (vac : Combinatorics.VertexDiagram (fun _ : InternalLabel => Fin 4) (S \ T))
    (w : InternalLabel → M) :
    (ExternalInsertionDiagram.ofSlotSplit h ext vac).vertexWeight w =
      ext.vertexWeight w * vac.vertexWeight w := by
  classical
  unfold ExternalInsertionDiagram.vertexWeight VertexDiagram.vertexWeight
  calc
    (∏ v : ↥S, w ((ExternalInsertionDiagram.ofSlotSplit h ext vac).vertexLabel v)) =
        ∏ v : ↥T ⊕ ↥(S \ T),
          w ((ExternalInsertionDiagram.ofSlotSplit h ext vac).vertexLabel
            (subsetSumSdiffEquiv h v)) :=
      (Equiv.prod_comp (subsetSumSdiffEquiv h)
        (fun v : ↥S =>
          w ((ExternalInsertionDiagram.ofSlotSplit h ext vac).vertexLabel v))).symm
    _ = (∏ v : ↥T, w (ext.vertexLabel v)) *
        ∏ v : ↥(S \ T), w (vac.vertexLabel v) := by
      simp only [Fintype.prod_sum_type, Finset.univ_eq_attach,
        subsetSumSdiffEquiv_inl_apply, subsetSumSdiffEquiv_inr_apply]
      congr 1
      · apply Finset.prod_congr rfl
        intro v _
        rw [ExternalInsertionDiagram.ofSlotSplit_vertexLabel_of_mem
          h ext vac ⟨v.1, h v.2⟩ v.2]
      · apply Finset.prod_congr rfl
        intro v _
        rw [ExternalInsertionDiagram.ofSlotSplit_vertexLabel_of_not_mem
          h ext vac ⟨v.1, (Finset.mem_sdiff.mp v.2).1⟩
            (Finset.mem_sdiff.mp v.2).2]


section Decompose

variable {S T : Finset (Fin N)}

/-- The external-bearing piece of a diagram whose pairing is split by the chosen interaction slots. -/
noncomputable def ExternalInsertionDiagram.slotSplitExternal
    (h : T ⊆ S)
    (d : ExternalInsertionDiagram ExternalLabel InternalLabel E N S)
    (hd : d.pairing.IsSplit (externalInsertionSlotLegSplitting (E := E) h)) :
    ExternalInsertionDiagram ExternalLabel InternalLabel E N T :=
  ExternalInsertionDiagram.ofData d.externalLabel (fun v => d.vertexLabel ⟨v.1, h v.2⟩)
    (d.pairing.splitLeft (externalInsertionDependentSlotLegSplitting (E := E) h) hd)

/-- The complementary vacuum piece as an ordinary quartic diagram. -/
noncomputable def ExternalInsertionDiagram.slotSplitVacuum
    (h : T ⊆ S)
    (d : ExternalInsertionDiagram ExternalLabel InternalLabel E N S)
    (hd : d.pairing.IsSplit (externalInsertionSlotLegSplitting (E := E) h)) :
    Combinatorics.VertexDiagram (fun _ : InternalLabel => Fin 4) (S \ T) where
  vertexLabel v := d.vertexLabel ⟨v.1, (Finset.mem_sdiff.mp v.2).1⟩
  pairing := d.pairing.splitRight (externalInsertionDependentSlotLegSplitting (E := E) h) hd

/-- Taking a split diagram apart and reassembling it returns the original diagram. -/
theorem ExternalInsertionDiagram.ofSlotSplit_slotSplit
    (h : T ⊆ S)
    (d : ExternalInsertionDiagram ExternalLabel InternalLabel E N S)
    (hd : d.pairing.IsSplit (externalInsertionSlotLegSplitting (E := E) h)) :
    ExternalInsertionDiagram.ofSlotSplit h
        (d.slotSplitExternal h hd) (d.slotSplitVacuum h hd) = d := by
  refine ExternalInsertionDiagram.ext rfl (funext fun v => ?_) ?_
  · by_cases hv : (v : Fin N) ∈ T
    · exact ExternalInsertionDiagram.ofSlotSplit_vertexLabel_of_mem h _ _ v hv
    · exact ExternalInsertionDiagram.ofSlotSplit_vertexLabel_of_not_mem h _ _ v hv
  · simp only [ExternalInsertionDiagram.ofSlotSplit_pairing, ExternalInsertionDiagram.slotSplitExternal,
      ExternalInsertionDiagram.slotSplitVacuum, ExternalInsertionDiagram.ofData_pairing]
    exact congrArg Subtype.val ((PairingOn.splitEquiv
      (externalInsertionDependentSlotLegSplitting (E := E) h)).symm_apply_apply ⟨d.pairing, hd⟩)

/-- Reassembling and reading off the external-bearing piece returns that piece. -/
theorem ExternalInsertionDiagram.slotSplitExternal_ofSlotSplit
    (h : T ⊆ S)
    (ext : ExternalInsertionDiagram ExternalLabel InternalLabel E N T)
    (vac : Combinatorics.VertexDiagram (fun _ : InternalLabel => Fin 4) (S \ T))
    (hd : (ExternalInsertionDiagram.ofSlotSplit h ext vac).pairing.IsSplit
      (externalInsertionSlotLegSplitting (E := E) h)) :
    (ExternalInsertionDiagram.ofSlotSplit h ext vac).slotSplitExternal h hd = ext := by
  refine ExternalInsertionDiagram.ext rfl (funext fun v => ?_) ?_
  · exact ExternalInsertionDiagram.ofSlotSplit_vertexLabel_of_mem h ext vac
      ⟨v.1, h v.2⟩ v.2
  · simp only [ExternalInsertionDiagram.slotSplitExternal, ExternalInsertionDiagram.ofData_pairing,
      ExternalInsertionDiagram.ofSlotSplit_pairing]
    exact congrArg Prod.fst ((PairingOn.splitEquiv
      (externalInsertionDependentSlotLegSplitting (E := E) h)).apply_symm_apply
        (ext.pairing, vac.pairing))

/-- Reassembling and reading off the quartic complementary piece returns that piece. -/
theorem ExternalInsertionDiagram.slotSplitVacuum_ofSlotSplit
    (h : T ⊆ S)
    (ext : ExternalInsertionDiagram ExternalLabel InternalLabel E N T)
    (vac : Combinatorics.VertexDiagram (fun _ : InternalLabel => Fin 4) (S \ T))
    (hd : (ExternalInsertionDiagram.ofSlotSplit h ext vac).pairing.IsSplit
      (externalInsertionSlotLegSplitting (E := E) h)) :
    (ExternalInsertionDiagram.ofSlotSplit h ext vac).slotSplitVacuum h hd = vac := by
  let d := (ExternalInsertionDiagram.ofSlotSplit h ext vac).slotSplitVacuum h hd
  have hl : d.vertexLabel = vac.vertexLabel := by
    funext v
    exact ExternalInsertionDiagram.ofSlotSplit_vertexLabel_of_not_mem h ext vac
      ⟨v.1, (Finset.mem_sdiff.mp v.2).1⟩ (Finset.mem_sdiff.mp v.2).2
  have hp : d.pairing = vac.pairing := by
    simp only [d, ExternalInsertionDiagram.slotSplitVacuum, ExternalInsertionDiagram.ofSlotSplit_pairing]
    exact congrArg Prod.snd ((PairingOn.splitEquiv
      (externalInsertionDependentSlotLegSplitting (E := E) h)).apply_symm_apply
        (ext.pairing, vac.pairing))
  exact congrArg₂ (fun (q : ↥(S \ T) → InternalLabel)
    (p : PairingOn (Σ _ : ↥(S \ T), Fin 4)) =>
      (⟨q, p⟩ : VertexDiagram (fun _ : InternalLabel => Fin 4) (S \ T))) hl hp

end Decompose

end Common
end SecondQuantization
