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

/-- The slot split with the vacuum legs indexed by their incident vertices.
The external sector retains its existing atomic coordinates. -/
noncomputable def externalInsertionDependentSlotLegSplitting
    {S T : Finset (Fin N)} (h : T ⊆ S) :
    Fin (2 * (2 * T.card + E)) ⊕ (Σ _ : ↥(S \ T), Fin 4) ≃ Fin (2 * (2 * S.card + E)) :=
  (Equiv.sumCongr (Equiv.refl (Fin (2 * (2 * T.card + E))))
    ((Equiv.sigmaEquivProd ↥(S \ T) (Fin 4)).trans
      (FiniteIndex.evenBlockFinsetEquiv 2 (S \ T)).symm)).trans
    (externalInsertionSlotLegSplitting (E := E) h)

/-- Reconstruct an external-insertion diagram from an external-bearing piece and a quartic
complementary piece. -/
noncomputable def ExternalInsertionDiagram.ofSlotSplit
    {S T : Finset (Fin N)} (h : T ⊆ S)
    (ext : ExternalInsertionDiagram ExternalLabel InternalLabel E N T)
    (vac : Combinatorics.VertexDiagram (fun _ : InternalLabel => Fin 4) (S \ T)) :
    ExternalInsertionDiagram ExternalLabel InternalLabel E N S :=
  ExternalInsertionDiagram.ofData ext.externalLabel
    (fun v => if hv : (v : Fin N) ∈ T then ext.vertexLabel ⟨v, hv⟩
      else vac.vertexLabel ⟨v, Finset.mem_sdiff.mpr ⟨v.2, hv⟩⟩)
    (PairingOn.ofSplit (externalInsertionDependentSlotLegSplitting (E := E) h)
      ext.pairing vac.pairing)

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
        ext.pairing vac.pairing :=
  ExternalInsertionDiagram.ofData_pairing _ _ _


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

end Common
end SecondQuantization
