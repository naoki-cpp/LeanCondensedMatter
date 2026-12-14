import LeanCondensedMatter.SecondQuantization.Common.Diagrammatics.ExternalComponents
import LeanCondensedMatter.Math.Combinatorics.PerfectPairing.VertexDiagram
import LeanCondensedMatter.SecondQuantization.Common.Diagrammatics.InteractionSector
import LeanCondensedMatter.SecondQuantization.Common.Diagrammatics.ExternalInsertion.Core.SlotCongr
import LeanCondensedMatter.Math.Combinatorics.Shuffle.SlotShuffle
import Mathlib.Data.Set.PowersetCard
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Logic.Equiv.Basic
import LeanCondensedMatter.SecondQuantization.Common.Diagrammatics.ExternalInsertion.Core.Diagram
import LeanCondensedMatter.Math.Combinatorics.FiniteSetDecomposition

set_option linter.style.header false

/-!
# Vacuum component decomposition and support fibers

Split an external-insertion diagram into the components meeting external vertices
and the complementary vacuum diagram. Pairings respect this partition, the two
pieces reconstruct the original diagram, and reachability is preserved within
both sides. The external-bearing piece has no vacuum components, but need not
be fully connected. This is the combinatorial boundary for vacuum-bubble
cancellation in normalized correlators; see David Tong, *Quantum Field Theory*,
§3.7.1 (https://www.damtp.cam.ac.uk/user/tong/qft/qfthtml/S3.html).
Fixing the support subset yields a fiber equivalence with the vacuum-free external
piece and an arbitrary quartic complement; finite sums use this same equivalence.
-/

namespace SecondQuantization
namespace Common

open Combinatorics

variable {ExternalLabel InternalLabel : Type*} {E N : ℕ}

/-! ## Slot coordinates and diagram reassembly -/

/-- The ambient external-insertion legs presented as the legs of `T`, including every external
leg, together with the quartic legs of `S \ T`. -/
noncomputable def externalInsertionSupportLegEquiv
    {S T : Finset (Fin N)} (h : T ⊆ S) :
    Fin (2 * (2 * T.card + E)) ⊕ (Σ _ : ↥(S \ T), Fin 4) ≃ Fin (2 * (2 * S.card + E)) :=
  (Equiv.sumCongr (externalInsertionLegEquiv E T)
    (Equiv.sigmaEquivProd ↥(S \ T) (Fin 4))).trans
    (((Equiv.sumAssoc (Fin (2 * E)) (↥T × Fin 4) (↥(S \ T) × Fin 4)).trans
      (Equiv.sumCongr (Equiv.refl (Fin (2 * E)))
        ((Equiv.sumProdDistrib (↥T) (↥(S \ T)) (Fin 4)).symm.trans
          (Equiv.prodCongr (Combinatorics.subsetSumSdiffEquiv h) (Equiv.refl (Fin 4)))))).trans
      (externalInsertionLegEquiv E S).symm)

/-- External legs land on the left side unchanged. -/
@[simp]
theorem externalInsertionSupportLegEquiv_external
    {S T : Finset (Fin N)} (h : T ⊆ S) (e : Fin (2 * E)) :
    externalInsertionSupportLegEquiv (E := E) h
        (Sum.inl ((externalInsertionLegEquiv E T).symm (Sum.inl e))) =
      (externalInsertionLegEquiv E S).symm (Sum.inl e) := by
  simp [externalInsertionSupportLegEquiv]

/-- A left interaction leg lands on the corresponding ambient interaction leg. -/
@[simp]
theorem externalInsertionSupportLegEquiv_left_interaction
    {S T : Finset (Fin N)} (h : T ⊆ S)
    (v : ↥T) (l : Fin 4) :
    externalInsertionSupportLegEquiv (E := E) h
        (Sum.inl ((externalInsertionLegEquiv E T).symm (Sum.inr (v, l)))) =
      (externalInsertionLegEquiv E S).symm
        (Sum.inr (⟨v.1, h v.2⟩, l)) := by
  simp [externalInsertionSupportLegEquiv]

/-- A right quartic leg lands on the ambient leg with the same vertex and local index. -/
@[simp]
theorem externalInsertionSupportLegEquiv_right_interaction
    {S T : Finset (Fin N)} (h : T ⊆ S)
    (v : ↥(S \ T)) (l : Fin 4) :
    externalInsertionSupportLegEquiv (E := E) h (Sum.inr ⟨v, l⟩) =
      externalInsertionInteractionLeg (E := E)
        ⟨v.1, (Finset.mem_sdiff.mp v.2).1⟩ l := by
  simp [externalInsertionSupportLegEquiv, externalInsertionInteractionLeg]

/-- Reconstruct an external-insertion diagram from an external-bearing piece and a quartic
complementary piece. -/
noncomputable def ExternalInsertionDiagram.assembleExternalVacuum
    {S T : Finset (Fin N)} (h : T ⊆ S)
    (ext : ExternalInsertionDiagram ExternalLabel InternalLabel E N T)
    (vac : Combinatorics.VertexDiagram (fun _ : InternalLabel => Fin 4) (S \ T)) :
    ExternalInsertionDiagram ExternalLabel InternalLabel E N S :=
  ExternalInsertionDiagram.ofData ext.externalLabel
    (fun v => if hv : (v : Fin N) ∈ T then ext.vertexLabel ⟨v, hv⟩
      else vac.vertexLabel ⟨v, Finset.mem_sdiff.mpr ⟨v.2, hv⟩⟩)
    (PairingOn.ofSplit (externalInsertionSupportLegEquiv (E := E) h)
      ext.pairing vac.pairing)

@[simp]
theorem ExternalInsertionDiagram.assembleExternalVacuum_pairing
    {S T : Finset (Fin N)} (h : T ⊆ S)
    (ext : ExternalInsertionDiagram ExternalLabel InternalLabel E N T)
    (vac : Combinatorics.VertexDiagram (fun _ : InternalLabel => Fin 4) (S \ T)) :
    (ExternalInsertionDiagram.assembleExternalVacuum h ext vac).pairing =
      PairingOn.ofSplit (externalInsertionSupportLegEquiv (E := E) h)
        ext.pairing vac.pairing :=
  ExternalInsertionDiagram.ofData_pairing _ _ _


theorem ExternalInsertionDiagram.assembleExternalVacuum_vertexLabel_of_mem
    {S T : Finset (Fin N)} (h : T ⊆ S)
    (ext : ExternalInsertionDiagram ExternalLabel InternalLabel E N T)
    (vac : Combinatorics.VertexDiagram (fun _ : InternalLabel => Fin 4) (S \ T))
    (v : ↥S) (hv : (v : Fin N) ∈ T) :
    (ExternalInsertionDiagram.assembleExternalVacuum h ext vac).vertexLabel v =
      ext.vertexLabel ⟨v, hv⟩ := dite_eq_left hv

theorem ExternalInsertionDiagram.assembleExternalVacuum_vertexLabel_of_not_mem
    {S T : Finset (Fin N)} (h : T ⊆ S)
    (ext : ExternalInsertionDiagram ExternalLabel InternalLabel E N T)
    (vac : Combinatorics.VertexDiagram (fun _ : InternalLabel => Fin 4) (S \ T))
    (v : ↥S) (hv : (v : Fin N) ∉ T) :
    (ExternalInsertionDiagram.assembleExternalVacuum h ext vac).vertexLabel v =
      vac.vertexLabel ⟨v, Finset.mem_sdiff.mpr ⟨v.2, hv⟩⟩ := dite_eq_right hv


/-- Reassembling disjoint external-support and vacuum diagrams multiplies their local
interaction-vertex weights, independently of the pairings or particle statistics. -/
theorem ExternalInsertionDiagram.assembleExternalVacuum_vertexWeight
    {M : Type*} [CommMonoid M]
    {S T : Finset (Fin N)} (h : T ⊆ S)
    (ext : ExternalInsertionDiagram ExternalLabel InternalLabel E N T)
    (vac : Combinatorics.VertexDiagram (fun _ : InternalLabel => Fin 4) (S \ T))
    (w : InternalLabel → M) :
    (ExternalInsertionDiagram.assembleExternalVacuum h ext vac).vertexWeight w =
      ext.vertexWeight w * vac.vertexWeight w := by
  classical
  unfold ExternalInsertionDiagram.vertexWeight VertexDiagram.vertexWeight
  calc
    (∏ v : ↥S, w ((ExternalInsertionDiagram.assembleExternalVacuum h ext vac).vertexLabel v)) =
        ∏ v : ↥T ⊕ ↥(S \ T),
          w ((ExternalInsertionDiagram.assembleExternalVacuum h ext vac).vertexLabel
            (subsetSumSdiffEquiv h v)) :=
      (Equiv.prod_comp (subsetSumSdiffEquiv h)
        (fun v : ↥S =>
          w ((ExternalInsertionDiagram.assembleExternalVacuum h ext vac).vertexLabel v))).symm
    _ = (∏ v : ↥T, w (ext.vertexLabel v)) *
        ∏ v : ↥(S \ T), w (vac.vertexLabel v) := by
      simp only [Fintype.prod_sum_type, Finset.univ_eq_attach,
        subsetSumSdiffEquiv_inl_apply, subsetSumSdiffEquiv_inr_apply]
      congr 1
      · apply Finset.prod_congr rfl
        intro v _
        rw [ExternalInsertionDiagram.assembleExternalVacuum_vertexLabel_of_mem
          h ext vac ⟨v.1, h v.2⟩ v.2]
      · apply Finset.prod_congr rfl
        intro v _
        rw [ExternalInsertionDiagram.assembleExternalVacuum_vertexLabel_of_not_mem
          h ext vac ⟨v.1, (Finset.mem_sdiff.mp v.2).1⟩
            (Finset.mem_sdiff.mp v.2).2]

section Decompose

variable {S T : Finset (Fin N)}

/-- The external-bearing piece of a diagram whose pairing is split by the chosen interaction slots. -/
private noncomputable def ExternalInsertionDiagram.restrictSupport
    (h : T ⊆ S)
    (d : ExternalInsertionDiagram ExternalLabel InternalLabel E N S)
    (hd : d.pairing.IsSplit (externalInsertionSupportLegEquiv (E := E) h)) :
    ExternalInsertionDiagram ExternalLabel InternalLabel E N T :=
  ExternalInsertionDiagram.ofData d.externalLabel (fun v => d.vertexLabel ⟨v.1, h v.2⟩)
    (d.pairing.splitLeft (externalInsertionSupportLegEquiv (E := E) h) hd)

/-- The complementary vacuum piece as an ordinary quartic diagram. -/
private noncomputable def ExternalInsertionDiagram.restrictVacuum
    (h : T ⊆ S)
    (d : ExternalInsertionDiagram ExternalLabel InternalLabel E N S)
    (hd : d.pairing.IsSplit (externalInsertionSupportLegEquiv (E := E) h)) :
    Combinatorics.VertexDiagram (fun _ : InternalLabel => Fin 4) (S \ T) where
  vertexLabel v := d.vertexLabel ⟨v.1, (Finset.mem_sdiff.mp v.2).1⟩
  pairing := d.pairing.splitRight (externalInsertionSupportLegEquiv (E := E) h) hd

/-- Taking a split diagram apart and reassembling it returns the original diagram. -/
private theorem ExternalInsertionDiagram.assembleExternalVacuum_restrict
    (h : T ⊆ S)
    (d : ExternalInsertionDiagram ExternalLabel InternalLabel E N S)
    (hd : d.pairing.IsSplit (externalInsertionSupportLegEquiv (E := E) h)) :
    ExternalInsertionDiagram.assembleExternalVacuum h
        (d.restrictSupport h hd) (d.restrictVacuum h hd) = d := by
  refine ExternalInsertionDiagram.ext rfl (funext fun v => ?_) ?_
  · by_cases hv : (v : Fin N) ∈ T
    · exact ExternalInsertionDiagram.assembleExternalVacuum_vertexLabel_of_mem h _ _ v hv
    · exact ExternalInsertionDiagram.assembleExternalVacuum_vertexLabel_of_not_mem h _ _ v hv
  · simp only [ExternalInsertionDiagram.assembleExternalVacuum_pairing, ExternalInsertionDiagram.restrictSupport,
      ExternalInsertionDiagram.restrictVacuum, ExternalInsertionDiagram.ofData_pairing]
    exact congrArg Subtype.val ((PairingOn.splitEquiv
      (externalInsertionSupportLegEquiv (E := E) h)).symm_apply_apply ⟨d.pairing, hd⟩)

end Decompose

/-- The canonical divide between externally supported interaction slots and the remaining vacuum
slots is respected by the ambient pairing. -/
private theorem ExternalInsertionDiagram.pairing_isSplit_externallySupportedInteractionPart
    {S : Finset (Fin N)}
    (d : ExternalInsertionDiagram ExternalLabel InternalLabel E N S) :
    d.pairing.IsSplit
      (externalInsertionSupportLegEquiv (E := E)
        (externallySupportedInteractionPart_subset d.vertexGraph)) := by
  classical
  let T := (externallySupportedInteractionPart d.vertexGraph)
  let hT : T ⊆ S := (externallySupportedInteractionPart_subset d.vertexGraph)
  let split := externalInsertionSupportLegEquiv (E := E) hT
  have hleft (leg : Fin (2 * (2 * S.card + E))) :
      (∃ i : Fin (2 * (2 * T.card + E)), split (Sum.inl i) = leg) ↔
        ComponentMeetsExternal
          (d.vertexGraph.componentBlock (externalInsertionVertexOfLeg leg)) := by
    constructor
    · rintro ⟨i, rfl⟩
      obtain ⟨x, rfl⟩ := (externalInsertionLegEquiv E T).symm.surjective i
      dsimp only [split]
      rcases x with e | ⟨v, l⟩
      · rw [externalInsertionSupportLegEquiv_external]
        change ComponentMeetsExternal
          (d.vertexGraph.componentBlock
            (externalInsertionVertexOfLeg (externalInsertionExternalLeg E S e)))
        simpa using
          (show ComponentMeetsExternal (d.vertexGraph.componentBlock (Sum.inl e)) from
            ⟨e, d.vertexGraph.self_mem_componentBlock (Sum.inl e)⟩)
      · rw [externalInsertionSupportLegEquiv_left_interaction]
        let vS : ↥S := ⟨v.1, hT v.2⟩
        change ComponentMeetsExternal
          (d.vertexGraph.componentBlock
            (externalInsertionVertexOfLeg (externalInsertionInteractionLeg (E := E) vS l)))
        simpa using (mem_externallySupportedInteractionPart d.vertexGraph vS).1 v.2
    · obtain ⟨x, rfl⟩ := (externalInsertionLegEquiv E S).symm.surjective leg
      intro hmeet
      rcases x with e | ⟨v, l⟩
      · exact ⟨(externalInsertionLegEquiv E T).symm (Sum.inl e),
          externalInsertionSupportLegEquiv_external hT e⟩
      · change ComponentMeetsExternal
          (d.vertexGraph.componentBlock
            (externalInsertionVertexOfLeg (externalInsertionInteractionLeg (E := E) v l))) at hmeet
        rw [externalInsertionVertexOfLeg_interactionLeg] at hmeet
        have hvT : v.1 ∈ T := (mem_externallySupportedInteractionPart d.vertexGraph v).2 hmeet
        exact ⟨(externalInsertionLegEquiv E T).symm (Sum.inr (⟨v.1, hvT⟩, l)),
          externalInsertionSupportLegEquiv_left_interaction hT ⟨v.1, hvT⟩ l⟩
  exact pairing_isSplit_of_externalComponent d.pairing
    (externalInsertionVertexOfLeg (E := E)) split hleft

variable {S T : Finset (Fin N)}

/-- The external-bearing and vacuum vertex sectors partition the ambient vertices. -/
private noncomputable def supportVertexEquiv (h : T ⊆ S) :
    (ExternalInsertionVertex E T ⊕ ↥(S \ T)) ≃ ExternalInsertionVertex E S :=
  (Equiv.sumAssoc (Fin (2 * E)) ↥T ↥(S \ T)).trans
    (Equiv.sumCongr (Equiv.refl (Fin (2 * E))) (subsetSumSdiffEquiv h))

/-- The external-bearing vertex inclusion leaves external vertices unchanged and
includes retained interaction vertices in the ambient slot set. -/
@[simp]
private theorem supportVertexEquiv_inl (h : T ⊆ S) (x : ExternalInsertionVertex E T) :
    supportVertexEquiv h (Sum.inl x) =
      (match x with
      | Sum.inl e => Sum.inl e
      | Sum.inr v => Sum.inr ⟨v.1, h v.2⟩) := by
  cases x with
  | inl e => rfl
  | inr v =>
      change (Sum.inr (subsetSumSdiffEquiv h (Sum.inl v)) : ExternalInsertionVertex E S) = _
      rw [subsetSumSdiffEquiv_inl_apply]

/-- Left legs retain the corresponding vertices under the splitting. -/
private theorem supportVertex_of_left_leg (h : T ⊆ S)
    (i : Fin (2 * (2 * T.card + E))) :
    externalInsertionVertexOfLeg
        (externalInsertionSupportLegEquiv (E := E) h (Sum.inl i)) =
      supportVertexEquiv h (Sum.inl (externalInsertionVertexOfLeg i)) := by
  obtain ⟨x, rfl⟩ := (externalInsertionLegEquiv E T).symm.surjective i
  cases x with
  | inl e =>
      rw [externalInsertionSupportLegEquiv_external]
      simp [externalInsertionVertexOfLeg, supportVertexEquiv]
  | inr p =>
      obtain ⟨v, l⟩ := p
      rw [externalInsertionSupportLegEquiv_left_interaction]
      simp [externalInsertionVertexOfLeg, supportVertexEquiv]

/-- Right legs retain their incident vertices under the dependent splitting. -/
private theorem supportVertex_of_right_leg (h : T ⊆ S)
    (i : Σ _ : ↥(S \ T), Fin 4) :
    externalInsertionVertexOfLeg
        (externalInsertionSupportLegEquiv (E := E) h (Sum.inr i)) =
      supportVertexEquiv (E := E) h (Sum.inr i.1) := by
  rcases i with ⟨v, l⟩
  change externalInsertionVertexOfLeg
      (externalInsertionSupportLegEquiv (E := E) h (Sum.inr ⟨v, l⟩)) =
      (Sum.inr (subsetSumSdiffEquiv h (Sum.inr v)) : ExternalInsertionVertex E S)
  rw [subsetSumSdiffEquiv_inr_apply, externalInsertionSupportLegEquiv_right_interaction]
  exact externalInsertionVertexOfLeg_interactionLeg (E := E) _ l

variable (h : T ⊆ S)
    (ext : ExternalInsertionDiagram ExternalLabel InternalLabel E N T)
    (vac : Combinatorics.VertexDiagram (fun _ : InternalLabel => Fin 4) (S \ T))

/-- A split external-insertion diagram has the disjoint sum of its external-bearing
and vacuum vertex graphs. -/
private noncomputable def supportVertexGraphIso :
    (ext.vertexGraph ⊕g vac.vertexGraph) ≃g
      (ExternalInsertionDiagram.assembleExternalVacuum h ext vac).vertexGraph where
  toEquiv := supportVertexEquiv h
  map_rel_iff' := by
    intro u v
    simp only [ExternalInsertionDiagram.vertexGraph, ExternalInsertionDiagram.assembleExternalVacuum_pairing]
    exact (PairingOn.vertexGraphOfSplitIso (externalInsertionSupportLegEquiv (E := E) h)
    ext.pairing vac.pairing
    (externalInsertionVertexOfLeg (E := E) (S := T)) Sigma.fst
    (supportVertexEquiv h) (externalInsertionVertexOfLeg (E := E) (S := S))
    (fun i => supportVertex_of_left_leg h i)
    (fun i => supportVertex_of_right_leg h i)).map_rel_iff'

/-- Reachability in the external-bearing piece is reflected by the disjoint graph sum. -/
private theorem supportVertex_reachable_iff (x y : ExternalInsertionVertex E T) :
    (ExternalInsertionDiagram.assembleExternalVacuum h ext vac).vertexGraph.Reachable
        (supportVertexEquiv h (Sum.inl x))
        (supportVertexEquiv h (Sum.inl y)) ↔
      ext.vertexGraph.Reachable x y := by
  change (ExternalInsertionDiagram.assembleExternalVacuum h ext vac).vertexGraph.Reachable
      ((supportVertexGraphIso h ext vac) (Sum.inl x))
      ((supportVertexGraphIso h ext vac) (Sum.inl y)) ↔ _
  simp only [SimpleGraph.Iso.reachable_iff, SimpleGraph.reachable_sum_inl_iff]

/-- The canonical external-bearing diagram contains no pure-vacuum connected components.
All components touching distinct external insertions are retained independently. -/
private theorem ExternalInsertionDiagram.hasNoVacuumComponent_restrictSupport
    {S : Finset (Fin N)}
    (d : ExternalInsertionDiagram ExternalLabel InternalLabel E N S) :
    HasNoVacuumComponent
      (d.restrictSupport (externallySupportedInteractionPart_subset d.vertexGraph)
        d.pairing_isSplit_externallySupportedInteractionPart).vertexGraph := by
  classical
  intro v
  let T := (externallySupportedInteractionPart d.vertexGraph)
  let h : T ⊆ S := (externallySupportedInteractionPart_subset d.vertexGraph)
  let ext := d.restrictSupport h d.pairing_isSplit_externallySupportedInteractionPart
  let vac := d.restrictVacuum h d.pairing_isSplit_externallySupportedInteractionPart
  let vS : ↥S := ⟨v.1, h v.2⟩
  obtain ⟨e, he⟩ := (mem_externallySupportedInteractionPart d.vertexGraph vS).1 v.2
  have hreach : d.vertexGraph.Reachable (Sum.inl e) (Sum.inr vS) :=
    (d.vertexGraph.mem_componentBlock (Sum.inr vS) (Sum.inl e)).1 he
  refine ⟨e, ?_⟩
  apply (supportVertex_reachable_iff h ext vac (Sum.inl e) (Sum.inr v)).1
  rw [show ExternalInsertionDiagram.assembleExternalVacuum h ext vac = d from
    d.assembleExternalVacuum_restrict h d.pairing_isSplit_externallySupportedInteractionPart]
  simpa [supportVertexEquiv] using hreach


/-- Reassembling a vacuum-free external-bearing diagram with an arbitrary quartic complement
has exactly the chosen external-support interaction slots. No connectivity between distinct
external components is assumed. -/
private theorem ExternalInsertionDiagram.externallySupportedInteractionPart_assembleExternalVacuum
    (h : T ⊆ S)
    (ext : ExternalInsertionDiagram ExternalLabel InternalLabel E N T)
    (vac : Combinatorics.VertexDiagram (fun _ : InternalLabel => Fin 4) (S \ T))
    (hext : HasNoVacuumComponent ext.vertexGraph) :
    externallySupportedInteractionPart (ExternalInsertionDiagram.assembleExternalVacuum h ext vac).vertexGraph = T := by
  classical
  let d := ExternalInsertionDiagram.assembleExternalVacuum h ext vac
  apply Finset.Subset.antisymm
  · intro v hv
    by_contra hvT
    have hvS : v ∈ S := (externallySupportedInteractionPart_subset d.vertexGraph) hv
    let vS : ↥S := ⟨v, hvS⟩
    let w : ↥(S \ T) := ⟨v, Finset.mem_sdiff.mpr ⟨hvS, hvT⟩⟩
    obtain ⟨e, he⟩ := (mem_externallySupportedInteractionPart d.vertexGraph vS).1 hv
    have hr : d.vertexGraph.Reachable (Sum.inl e) (Sum.inr vS) :=
      (d.vertexGraph.mem_componentBlock (Sum.inr vS) (Sum.inl e)).1 he
    apply SimpleGraph.not_reachable_sum_inl_inr
      (G := ext.vertexGraph) (H := vac.vertexGraph) (Sum.inl e) w
    apply (SimpleGraph.Iso.reachable_iff
      (φ := supportVertexGraphIso h ext vac)
      (u := Sum.inl (Sum.inl e)) (v := Sum.inr w)).mp
    change d.vertexGraph.Reachable
      (supportVertexEquiv h (Sum.inl (Sum.inl e)))
      (supportVertexEquiv h (Sum.inr w))
    simpa [supportVertexEquiv, vS, w] using hr
  · intro v hv
    let vT : ↥T := ⟨v, hv⟩
    let vS : ↥S := ⟨v, h hv⟩
    obtain ⟨e, he⟩ := hext vT
    have hr : d.vertexGraph.Reachable (Sum.inl e) (Sum.inr vS) := by
      simpa [d, supportVertexEquiv] using
        (supportVertex_reachable_iff h ext vac (Sum.inl e) (Sum.inr vT)).2 he
    apply (mem_externallySupportedInteractionPart d.vertexGraph vS).2
    exact ⟨e, (d.vertexGraph.mem_componentBlock (Sum.inr vS) (Sum.inl e)).2 hr⟩

end Common
end SecondQuantization

/-! ## Support-fiber equivalence and finite sums -/

namespace SecondQuantization
namespace Common

open Combinatorics

variable {ExternalLabel InternalLabel : Type*} {E N : ℕ}
  {S T : Finset (Fin N)}

private theorem ExternalInsertionDiagram.pairing_isSplit_of_support_eq
    (h : T ⊆ S)
    {d : ExternalInsertionDiagram ExternalLabel InternalLabel E N S}
    (hd : (externallySupportedInteractionPart d.vertexGraph) = T) :
    d.pairing.IsSplit (externalInsertionSupportLegEquiv (E := E) h) := by
  subst hd
  exact d.pairing_isSplit_externallySupportedInteractionPart

/-- Fiber over a chosen externally supported interaction-slot subset.

The inverse assembles the two diagrams without joining their pairings. Vacuum-freeness of the
external piece ensures that no supported slot is lost upon reassembly. -/
noncomputable def ExternalInsertionDiagram.externalSupportFiberEquiv
    (h : T ⊆ S) :
    {d : ExternalInsertionDiagram ExternalLabel InternalLabel E N S //
      (externallySupportedInteractionPart d.vertexGraph) = T} ≃
      {ext : ExternalInsertionDiagram ExternalLabel InternalLabel E N T //
        HasNoVacuumComponent ext.vertexGraph} ×
        Combinatorics.VertexDiagram (fun _ : InternalLabel => Fin 4) (S \ T) where
  toFun d :=
    (⟨d.1.restrictSupport h
        (ExternalInsertionDiagram.pairing_isSplit_of_support_eq h d.2),
      by
        obtain ⟨diagram, hd⟩ := d
        subst hd
        exact diagram.hasNoVacuumComponent_restrictSupport⟩,
      d.1.restrictVacuum h
        (ExternalInsertionDiagram.pairing_isSplit_of_support_eq h d.2))
  invFun p :=
    ⟨ExternalInsertionDiagram.assembleExternalVacuum h p.1.1 p.2,
      ExternalInsertionDiagram.externallySupportedInteractionPart_assembleExternalVacuum
        h p.1.1 p.2 p.1.2⟩
  left_inv d :=
    Subtype.ext (ExternalInsertionDiagram.assembleExternalVacuum_restrict h d.1
      (ExternalInsertionDiagram.pairing_isSplit_of_support_eq h d.2))
  right_inv p := by
    obtain ⟨⟨ext, hext⟩, vac⟩ := p
    simp only [Prod.mk.injEq]
    have hp := (PairingOn.splitEquiv
      (externalInsertionSupportLegEquiv (E := E) h)).apply_symm_apply
        (ext.pairing, vac.pairing)
    refine ⟨Subtype.ext ?_, ?_⟩
    · refine ExternalInsertionDiagram.ext rfl (funext fun v => ?_) ?_
      · exact ExternalInsertionDiagram.assembleExternalVacuum_vertexLabel_of_mem h ext vac
          ⟨v.1, h v.2⟩ v.2
      · simp only [ExternalInsertionDiagram.restrictSupport,
          ExternalInsertionDiagram.ofData_pairing, ExternalInsertionDiagram.assembleExternalVacuum_pairing]
        exact congrArg Prod.fst hp
    · have hl : (fun v : ↥(S \ T) =>
          (ExternalInsertionDiagram.assembleExternalVacuum h ext vac).vertexLabel
            ⟨v.1, (Finset.mem_sdiff.mp v.2).1⟩) = vac.vertexLabel := by
        funext v
        exact ExternalInsertionDiagram.assembleExternalVacuum_vertexLabel_of_not_mem h ext vac
          ⟨v.1, (Finset.mem_sdiff.mp v.2).1⟩ (Finset.mem_sdiff.mp v.2).2
      simp only [ExternalInsertionDiagram.restrictVacuum,
        ExternalInsertionDiagram.assembleExternalVacuum_pairing]
      exact congrArg₂ (fun (q : ↥(S \ T) → InternalLabel)
        (p : PairingOn (Σ _ : ↥(S \ T), Fin 4)) =>
          (⟨q, p⟩ : VertexDiagram (fun _ : InternalLabel => Fin 4) (S \ T)))
        hl (congrArg Prod.snd hp)


/-! ## Finite sums over support fibers -/

open Classical in
/-- Reindex a finite sum over arbitrary external-insertion diagrams by their externally
supported interaction slots and the corresponding vacuum-free / quartic diagram pair.

The supported slot subsets are indexed by a subtype rather than a dependent `Sigma`
equivalence, so each fiber can be reindexed independently. -/
theorem ExternalInsertionDiagram.sum_eq_sum_externalSupportFiber
    [Fintype ExternalLabel] [Fintype InternalLabel]
    (S : Finset (Fin N)) {M : Type*} [AddCommMonoid M]
    (F : ExternalInsertionDiagram ExternalLabel InternalLabel E N S → M) :
    (∑ d : ExternalInsertionDiagram ExternalLabel InternalLabel E N S, F d) =
      ∑ T : {T : Finset (Fin N) // T ⊆ S},
        ∑ p : {ext : ExternalInsertionDiagram ExternalLabel InternalLabel E N T.1 //
            HasNoVacuumComponent ext.vertexGraph} ×
              Combinatorics.VertexDiagram (fun _ : InternalLabel => Fin 4) (S \ T.1),
          F ((ExternalInsertionDiagram.externalSupportFiberEquiv T.2).symm p).1 := by
  classical
  let g (d : ExternalInsertionDiagram ExternalLabel InternalLabel E N S) :
      {T : Finset (Fin N) // T ⊆ S} :=
    ⟨(externallySupportedInteractionPart d.vertexGraph), (externallySupportedInteractionPart_subset d.vertexGraph)⟩
  rw [← Fintype.sum_fiberwise g F]
  refine Finset.sum_congr rfl fun T _ => ?_
  let e : {d : ExternalInsertionDiagram ExternalLabel InternalLabel E N S //
        (externallySupportedInteractionPart d.vertexGraph) = T.1} ≃ {d // g d = T} :=
    (Equiv.refl _).subtypeEquiv (fun d => by
      change (externallySupportedInteractionPart d.vertexGraph) = T.1 ↔ g d = T
      exact ⟨fun h => Subtype.ext h, fun h => congrArg (fun t => t.1) h⟩)
  exact (Equiv.sum_comp
    ((ExternalInsertionDiagram.externalSupportFiberEquiv T.2).symm.trans e)
    (fun d => F d.1)).symm

/-- Standardize both halves of a shuffle fiber: vacuum-free external insertions and
ordered quartic vacuum data. The vacuum complement uses the canonical quartic API. -/
noncomputable def ExternalInsertionDiagram.standardizedSupportFiberDataEquiv
    {m k : ℕ} (shuffle : SlotShuffle m k) :
    ({ext : ExternalInsertionDiagram ExternalLabel InternalLabel E (m + k)
          shuffle.leftSlots // HasNoVacuumComponent ext.vertexGraph} ×
      Combinatorics.VertexDiagram (fun _ : InternalLabel => Fin 4)
        ((Finset.univ : Finset (Fin (m + k))) \ shuffle.leftSlots)) ≃
    ({ext : ExternalInsertionDiagram ExternalLabel InternalLabel E m
          (Finset.univ : Finset (Fin m)) //
          HasNoVacuumComponent ext.vertexGraph} ×
      Combinatorics.VertexDiagram.OrderedData (fun _ : InternalLabel => Fin 4) k) :=
  Equiv.prodCongr
    (ExternalInsertionDiagram.standardizeVacuumFree
      shuffle.leftSlots (show shuffle.leftSlots.card = m by simp))
    (Combinatorics.VertexDiagram.orderedDataEquiv shuffle.sdiffLeftSlotsOrderEquiv)



/-! ## Standardized sums over support fibers -/

open Classical in
/-- Reindex a fixed-cardinality external-support sum by shuffles and standardized,
shuffle-independent diagram data. -/
theorem ExternalInsertionDiagram.sum_leftSlotSet_standardizedSupportFiber
    [Fintype ExternalLabel] [Fintype InternalLabel]
    {E m k : ℕ} {R : Type*} [AddCommMonoid R]
    (F : ExternalInsertionDiagram ExternalLabel InternalLabel E (m + k)
      (Finset.univ : Finset (Fin (m + k))) → R) :
    (∑ T : Set.powersetCard (Fin (m + k)) m,
      ∑ p : {ext : ExternalInsertionDiagram ExternalLabel InternalLabel E (m + k)
          T.1 // HasNoVacuumComponent ext.vertexGraph} ×
        Combinatorics.VertexDiagram (fun _ : InternalLabel => Fin 4)
          ((Finset.univ : Finset (Fin (m + k))) \ T.1),
        F ((ExternalInsertionDiagram.externalSupportFiberEquiv
            (Finset.subset_univ T.1)).symm p).1) =
      ∑ shuffle : SlotShuffle m k,
        ∑ q : {ext : ExternalInsertionDiagram ExternalLabel InternalLabel E m
              (Finset.univ : Finset (Fin m)) //
              HasNoVacuumComponent ext.vertexGraph} ×
            Combinatorics.VertexDiagram.OrderedData (fun _ : InternalLabel => Fin 4) k,
          F ((ExternalInsertionDiagram.externalSupportFiberEquiv
              (Finset.subset_univ shuffle.leftSlots)).symm
              ((ExternalInsertionDiagram.standardizedSupportFiberDataEquiv
                (E := E) shuffle).symm q)).1 := by
  classical
  rw [sum_leftSlotSet]
  change
    (∑ shuffle : SlotShuffle m k,
      ∑ p : {ext : ExternalInsertionDiagram ExternalLabel InternalLabel E (m + k)
          shuffle.leftSlots // HasNoVacuumComponent ext.vertexGraph} ×
        Combinatorics.VertexDiagram (fun _ : InternalLabel => Fin 4)
          ((Finset.univ : Finset (Fin (m + k))) \ shuffle.leftSlots),
        F ((ExternalInsertionDiagram.externalSupportFiberEquiv
            (Finset.subset_univ shuffle.leftSlots)).symm p).1) = _
  apply Finset.sum_congr rfl
  intro shuffle _
  exact (Equiv.sum_comp
    (ExternalInsertionDiagram.standardizedSupportFiberDataEquiv (E := E) shuffle).symm
    (fun p => F ((ExternalInsertionDiagram.externalSupportFiberEquiv
      (Finset.subset_univ shuffle.leftSlots)).symm p).1)).symm

end Common
end SecondQuantization
