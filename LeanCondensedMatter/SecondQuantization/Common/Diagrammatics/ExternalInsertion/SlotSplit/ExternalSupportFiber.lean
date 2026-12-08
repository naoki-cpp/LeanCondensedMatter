import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Logic.Equiv.Basic
import LeanCondensedMatter.SecondQuantization.Common.Diagrammatics.ExternalInsertion.SlotSplit.ExternalSupportConnectivity

set_option linter.style.header false

/-!
# Fibers of the external-support decomposition

Fixing the ambient interaction slots `S` and the externally supported subset `T`, the diagrams
with support exactly `T` are equivalent to a vacuum-free external-insertion diagram on `T`
together with an arbitrary quartic diagram on the complement `S \ T`.

Unlike a fully connected cumulant, the external-bearing diagram may have multiple disconnected
components meeting different external insertions. Finite sums are reindexed along the same
support-fiber equivalence.
-/

namespace SecondQuantization
namespace Common

open Combinatorics

variable {ExternalLabel InternalLabel : Type*} {E N : ℕ}
  {S T : Finset (Fin N)}

private theorem ExternalInsertionDiagram.pairing_isSplit_of_support_eq
    (h : T ⊆ S)
    {d : ExternalInsertionDiagram ExternalLabel InternalLabel E N S}
    (hd : (externallySupportedInteractionPart d.vertexGraph) = T) :
    d.pairing.IsSplit (externalInsertionSlotLegSplitting (E := E) h) := by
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
    (⟨d.1.slotSplitExternal h
        (ExternalInsertionDiagram.pairing_isSplit_of_support_eq h d.2),
      by
        obtain ⟨diagram, hd⟩ := d
        subst hd
        simpa [ExternalInsertionDiagram.externalBearingDiagram] using
          diagram.hasNoVacuumComponent_externalBearingDiagram⟩,
      d.1.slotSplitVacuum h
        (ExternalInsertionDiagram.pairing_isSplit_of_support_eq h d.2))
  invFun p :=
    ⟨ExternalInsertionDiagram.ofSlotSplit h p.1.1 p.2,
      ExternalInsertionDiagram.externallySupportedInteractionPart_ofSlotSplit
        h p.1.1 p.2 p.1.2⟩
  left_inv d :=
    Subtype.ext (ExternalInsertionDiagram.ofSlotSplit_slotSplit h d.1
      (ExternalInsertionDiagram.pairing_isSplit_of_support_eq h d.2))
  right_inv p := by
    obtain ⟨⟨ext, hext⟩, vac⟩ := p
    simp only [Prod.mk.injEq]
    refine ⟨Subtype.ext ?_, ?_⟩
    · exact ExternalInsertionDiagram.slotSplitExternal_ofSlotSplit h ext vac _
    · exact ExternalInsertionDiagram.slotSplitVacuum_ofSlotSplit h ext vac _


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

end Common
end SecondQuantization
