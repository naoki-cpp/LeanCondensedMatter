import LeanCondensedMatter.SecondQuantization.Common.Algebra.Statistics
import LeanCondensedMatter.Math.Combinatorics.PerfectPairing.EvenBlockComponents
import Mathlib.Analysis.Complex.Basic
import Mathlib.Data.Fintype.EquivFin

set_option linter.style.header false

/-!
# Fermionic external-component signs

Regroup external field slots by partition blocks without changing their order
inside a block. The Koszul sign is independent of block order when every block
has even size, including vacuum blocks of size zero.
-/

namespace SecondQuantization
namespace Fermionic

open Combinatorics

variable {ExternalLabel InternalLabel : Type*} {r E N : ℕ}

/-- Fermionic exchange sign for regrouping ambient external insertions into component blocks,
preserving the canonical increasing external order inside each component. -/
noncomputable def componentExternalOrderSign
    {S : Finset (Fin N)}
    (d : VertexDiagram.EvenBlocks r ExternalLabel InternalLabel E N S)
    (blockOrder :
      d.vertexGraph.componentPartition.parts ≃
        Fin (Fintype.card d.vertexGraph.componentPartition.parts)) : ℂ :=
  (Common.Statistics.fermion.zetaInt : ℂ) ^
    d.componentExternalShuffle.orderedBlockInversionCount blockOrder

/-- The fermionic external-component regrouping sign is independent of the
chosen order of full graph components, including the vacuum components.

Every component carries an even number of external fermion legs, so reversing
two component blocks changes the inversion count by an even number. -/
theorem componentExternalOrderSign_eq_of_blockOrder
    {S : Finset (Fin N)}
    (d : VertexDiagram.EvenBlocks r ExternalLabel InternalLabel E N S)
    (order₁ order₂ :
      d.vertexGraph.componentPartition.parts ≃
        Fin (Fintype.card d.vertexGraph.componentPartition.parts)) :
    componentExternalOrderSign d order₁ = componentExternalOrderSign d order₂ := by
  unfold componentExternalOrderSign
  exact d.componentExternalShuffle.pow_orderedBlockInversionCount_eq_of_even_reversals
    (by norm_num [Common.Statistics.zetaInt_fermion])
    order₁ order₂ (fun B _ _ _ => Even.mul_right ⟨d.externalPairCount B, by omega⟩ _)

/-- Any family covering the external components suffices for the sign sum.
Extra vacuum components contribute no inversions. -/
theorem componentExternalOrderSign_eq_supportedParts
    {S : Finset (Fin N)}
    (d : VertexDiagram.EvenBlocks r ExternalLabel InternalLabel E N S)
    (blockOrder :
      d.vertexGraph.componentPartition.parts ≃
        Fin (Fintype.card d.vertexGraph.componentPartition.parts))
    (support : Finset d.vertexGraph.componentPartition.parts)
    (hcover : ∀ e, (d.vertexGraph.connectedComponentMk (Sum.inl e)).toPart ∈ support) :
    componentExternalOrderSign d blockOrder =
      (Common.Statistics.fermion.zetaInt : ℂ) ^
        (∑ BC ∈ support.offDiag,
          if blockOrder BC.1 < blockOrder BC.2 then
            d.componentExternalShuffle.blockInversionCount BC.1 BC.2 else 0) := by
  unfold componentExternalOrderSign
  congr 1
  apply d.componentExternalShuffle.orderedBlockInversionCount_eq_sum_offDiag
  intro B hB
  have hVac : B.1.toLeft = ∅ :=
    Finset.eq_empty_iff_forall_notMem.mpr fun e he => by
      have h : (d.vertexGraph.connectedComponentMk (Sum.inl e)).toPart = B :=
        Subtype.ext ((d.vertexGraph.componentPartition.part_eq_iff_mem B.2).2 (Finset.mem_toLeft.mp he))
      exact hB (h ▸ hcover e)
  simp [Combinatorics.VertexDiagram.EvenBlocks.externalPairCount, hVac]

/-- A diagram with all external insertions in one connected component has no
external regrouping sign, even if additional pure-vacuum components remain.

The chosen component order is immaterial: all other components carry zero
external slots and therefore contribute no inter-block inversions. -/
theorem componentExternalOrderSign_eq_one_of_allExternalVerticesConnected
    {S : Finset (Fin N)}
    (d : VertexDiagram.EvenBlocks r ExternalLabel InternalLabel E N S)
    (anchor : Fin (2 * E))
    (hconnected : (Set.range (d.vertexGraph.connectedComponentMk ∘ Sum.inl)).Subsingleton)
    (blockOrder :
      d.vertexGraph.componentPartition.parts ≃
        Fin (Fintype.card d.vertexGraph.componentPartition.parts)) :
    componentExternalOrderSign d blockOrder = 1 := by
  classical
  let A := (d.vertexGraph.connectedComponentMk (Sum.inl anchor)).toPart
  have hcover (e) : (d.vertexGraph.connectedComponentMk (Sum.inl e)).toPart ∈ ({A} : Finset _) :=
    Finset.mem_singleton.mpr (congrArg SimpleGraph.ConnectedComponent.toPart
      (hconnected ⟨e, rfl⟩ ⟨anchor, rfl⟩))
  rw [componentExternalOrderSign_eq_supportedParts d blockOrder {A} hcover]
  simp

/-- For every vacuum-free physical Wick diagram, its source external-partition
shuffle sign equals the sign obtained from the actual full-graph connected
components, with any chosen component order.

The proof uses the *sets of occupied ambient external slots*, rather than
casting between separately indexed local `Fin` types. The occupied sets agree
by the exact connected-component/external-block equivalence, and the order
independence uses even external component sizes. -/
theorem koszulSign_eq_componentExternalOrderSign_of_vacuumFree
    {S : Finset (Fin N)} (d : VertexDiagram.EvenBlocks r ExternalLabel InternalLabel E N S)
    (hVac : Function.Surjective (d.vertexGraph.connectedComponentMk ∘ Sum.inl))
    (blockOrder : d.vertexGraph.componentPartition.parts ≃
      Fin (Fintype.card d.vertexGraph.componentPartition.parts)) :
    Finpartition.koszulSign ℂ (d.vertexGraph.componentPartitionAlong Sum.inl) =
      componentExternalOrderSign d blockOrder := by
  classical
  let π := d.vertexGraph.componentPartitionAlong Sum.inl
  let e : d.vertexGraph.componentPartition.parts ≃ π.parts :=
    Finpartition.fiberPartsEquivAlong d.vertexGraph.connectedComponentMk Sum.inl (fun {_} _ => hVac _)
  let sourceOrder : π.parts ≃ Fin (Fintype.card π.parts) := Fintype.equivFin π.parts
  let hcard : Fintype.card d.vertexGraph.componentPartition.parts =
      Fintype.card π.parts := Fintype.card_congr e
  let compOrder : d.vertexGraph.componentPartition.parts ≃
      Fin (Fintype.card d.vertexGraph.componentPartition.parts) :=
    (e.trans sourceOrder).trans (Fin.castOrderIso hcard.symm).toEquiv
  change (-1 : ℂ) ^ π.shuffleOfIncreasingOrder.orderedBlockInversionCount sourceOrder =
    componentExternalOrderSign d blockOrder
  rw [← componentExternalOrderSign_eq_of_blockOrder d compOrder blockOrder]
  unfold componentExternalOrderSign
  rw [Common.Statistics.zetaInt_fermion, Int.cast_neg, Int.cast_one]
  congr 1
  symm
  refine d.componentExternalShuffle.orderedBlockInversionCount_congr
    π.shuffleOfIncreasingOrder e ?_ compOrder sourceOrder
    (fun _ _ => (Fin.castOrderIso hcard.symm).lt_iff_lt)
  have slots (B : d.vertexGraph.componentPartition.parts) :
      d.componentExternalShuffle.blockSlotSet B = (e B).1 := by
    rw [show (e B).1 = B.1.toLeft from
      Finpartition.fiberPartsEquivAlong_inl d.vertexGraph.connectedComponentMk (fun {_} _ => hVac _) B]
    ext x
    rw [d.componentExternalShuffle.mem_blockSlotSet, Finset.mem_toLeft, Subtype.ext_iff]
    exact d.vertexGraph.componentPartition.part_eq_iff_mem B.2
  intro B C hBC
  rw [d.componentExternalShuffle.blockInversionCount_eq_sum_blockSlotSet hBC,
    Finpartition.shuffleOfIncreasingOrder_blockInversionCount _ π (e B) (e C)
      (e.injective.ne hBC), slots B, slots C]

end Fermionic
end SecondQuantization
