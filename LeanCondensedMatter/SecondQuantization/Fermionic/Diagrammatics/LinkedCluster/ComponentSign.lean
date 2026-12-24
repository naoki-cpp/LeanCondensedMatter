import LeanCondensedMatter.Math.Combinatorics.SetPartition.GraphComponents
import LeanCondensedMatter.Math.Combinatorics.Shuffle.FamilySlotShuffleInversions
import LeanCondensedMatter.Math.Combinatorics.Shuffle.FinpartitionOrderShuffle
import LeanCondensedMatter.SecondQuantization.Common.Algebra.Statistics
import LeanCondensedMatter.Math.Combinatorics.PerfectPairing.EvenBlockComponents
import LeanCondensedMatter.Math.Combinatorics.PerfectPairing.VertexDiagram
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

/-- Fermionic Koszul sign for grouping a subset of external insertions by
partition blocks. The order on the blocks is explicit, because the sign
of odd blocks need not be order independent. Physical nonvanishing blocks
have even cardinality. -/
noncomputable def externalPartitionOrderSign
    {S : Finset (Fin (2 * E))} (π : Finpartition S)
    (blockOrder : π.parts ≃ Fin (Fintype.card π.parts)) : ℂ :=
  (Common.Statistics.fermion.zetaInt : ℂ) ^
    π.shuffleOfIncreasingOrder.orderedBlockInversionCount blockOrder

/-- For even-sized external blocks, the source regrouping sign does not
depend on their arbitrary order. This applies to partitions of every
subset, not only the full family of external insertions. -/
theorem externalPartitionOrderSign_eq_of_blockOrder
    {S : Finset (Fin (2 * E))} (π : Finpartition S)
    (heven : ∀ B : π.parts, Even (B : Finset (Fin (2 * E))).card)
    (order₁ order₂ : π.parts ≃ Fin (Fintype.card π.parts)) :
    externalPartitionOrderSign π order₁ = externalPartitionOrderSign π order₂ := by
  unfold externalPartitionOrderSign
  exact π.shuffleOfIncreasingOrder.pow_orderedBlockInversionCount_eq_of_even_reversals
    (by norm_num [Common.Statistics.zetaInt_fermion]) order₁ order₂
    (fun B _ _ _ => (heven B).mul_right _)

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

/-- The external-order fermionic sign only involves connected components
meeting the external sector. Pure-vacuum components may occur anywhere in
the explicit block order but contribute no inversions. -/
theorem componentExternalOrderSign_eq_supportedParts
    {S : Finset (Fin N)}
    (d : VertexDiagram.EvenBlocks r ExternalLabel InternalLabel E N S)
    (blockOrder :
      d.vertexGraph.componentPartition.parts ≃
        Fin (Fintype.card d.vertexGraph.componentPartition.parts)) :
    componentExternalOrderSign d blockOrder =
      (Common.Statistics.fermion.zetaInt : ℂ) ^
        (∑ BC ∈ (d.vertexGraph.markedComponentParts Sum.inl).offDiag,
          if blockOrder BC.1 < blockOrder BC.2 then
            d.componentExternalShuffle.blockInversionCount BC.1 BC.2 else 0) := by
  unfold componentExternalOrderSign
  congr 1
  apply d.componentExternalShuffle.orderedBlockInversionCount_eq_sum_offDiag
  intro B hB
  have hVac : B.1.toLeft = ∅ :=
    Finset.eq_empty_iff_forall_notMem.mpr fun e he =>
      hB ((d.vertexGraph.mem_markedComponentParts Sum.inl B).2 ⟨e, Finset.mem_toLeft.mp he⟩)
  simp [Combinatorics.VertexDiagram.EvenBlocks.externalPairCount, hVac]

/-- A diagram with all external insertions in one connected component has no
external regrouping sign, even if additional pure-vacuum components remain.

The chosen component order is immaterial: all other components carry zero
external slots and therefore contribute no inter-block inversions. -/
theorem componentExternalOrderSign_eq_one_of_allExternalVerticesConnected
    {S : Finset (Fin N)}
    (d : VertexDiagram.EvenBlocks r ExternalLabel InternalLabel E N S)
    (anchor : Fin (2 * E))
    (hconnected : d.vertexGraph.PairwiseReachable Sum.inl)
    (blockOrder :
      d.vertexGraph.componentPartition.parts ≃
        Fin (Fintype.card d.vertexGraph.componentPartition.parts)) :
    componentExternalOrderSign d blockOrder = 1 := by
  classical
  rw [componentExternalOrderSign_eq_supportedParts d blockOrder,
    (d.vertexGraph.pairwiseReachable_iff_markedComponentParts_eq_singleton Sum.inl anchor).mp hconnected]
  simp

open Common

/-- A fixed convention for a partition's fermionic source sign. For partitions
with even blocks the choice of block order does not affect the result. Odd
blocks produce zero terms in the physical connected-diagram product. -/
noncomputable def externalPartitionSourceSign
    {S : Finset (Fin (2 * E))} (π : Finpartition S) : ℂ :=
  externalPartitionOrderSign π (Fintype.equivFin π.parts)

/-- Coarsenings of separated even source blocks have trivial outer Koszul
sign, even when the coarse blocks themselves interleave. Inversions between
two original blocks come in whole even-size batches. -/
theorem externalPartitionSourceSign_eq_one_of_le_of_separated
    {S : Finset (Fin (2 * E))} (ρ σ : Finpartition S) (hle : ρ ≤ σ)
    (heven : ∀ A : ρ.parts, Even A.1.card)
    (hsep : ∀ A B : ρ.parts, A ≠ B →
      (∀ x ∈ A.1, ∀ y ∈ B.1, x < y) ∨
      (∀ x ∈ A.1, ∀ y ∈ B.1, y < x)) :
    externalPartitionSourceSign σ = 1 := by
  classical
  let fiber (C : σ.parts) := ρ.parts.filter fun A => A ⊆ C.val
  have hfiber (C : σ.parts) {A : Finset (Fin (2 * E))} (hA : A ∈ fiber C) :
      A ∈ ρ.parts ∧ A ⊆ C.val :=
    Finset.mem_filter.mp hA
  have hcover (C : σ.parts) : (fiber C).biUnion id = C.val := by
    ext x
    constructor
    · intro h
      obtain ⟨A, hA, hx⟩ := Finset.mem_biUnion.mp h
      exact (hfiber C hA).2 hx
    · intro hx
      obtain ⟨A, hA, hxA⟩ := ρ.exists_mem (σ.le C.property hx)
      obtain ⟨D, hD, hAD⟩ := hle hA
      have hDC : D = C.val := σ.eq_of_mem_parts hD C.property (hAD hxA) hx
      exact Finset.mem_biUnion.mpr ⟨A, Finset.mem_filter.mpr ⟨hA, hDC ▸ hAD⟩, hxA⟩
  have hdis (C : σ.parts) : (fiber C : Set (Finset (Fin (2 * E)))).PairwiseDisjoint id :=
    ρ.disjoint.subset (Finset.coe_subset.mpr (Finset.filter_subset _ _))
  unfold externalPartitionSourceSign externalPartitionOrderSign
  rw [Common.Statistics.zetaInt_fermion, Int.cast_neg, Int.cast_one, neg_one_pow_eq_ite]
  apply ite_eq_left
  unfold Combinatorics.FamilySlotShuffleTo.orderedBlockInversionCount
  apply Finset.even_sum
  rintro ⟨C, D⟩ hCD
  have hne : C ≠ D := (Finset.mem_offDiag.mp hCD).2.2
  split
  · rw [Finpartition.shuffleOfIncreasingOrder_blockInversionCount S σ C D hne,
      ← hcover C, Finset.sum_biUnion (hdis C)]
    apply Finset.even_sum
    intro A hA
    apply Finset.even_sum
    intro x hx
    rw [← hcover D, Finset.sum_biUnion (hdis D)]
    apply Finset.even_sum
    intro B hB
    have hd : Disjoint A B := (σ.disjoint C.property D.property (Subtype.val_injective.ne hne)).mono
      (hfiber C hA).2 (hfiber D hB).2
    have hAB : A ≠ B := fun h => ρ.ne_bot (hfiber C hA).1
      (disjoint_self.mp (by subst B; exact hd))
    change x ∈ A at hx
    change Even (∑ y ∈ B, if y < x then (1 : ℕ) else 0)
    rcases hsep ⟨A, (hfiber C hA).1⟩ ⟨B, (hfiber D hB).1⟩
      (fun h => hAB (congrArg Subtype.val h)) with hab | hba
    · have hz : (∑ y ∈ B, if y < x then (1 : ℕ) else 0) = 0 :=
        Finset.sum_eq_zero fun y hy => ite_eq_right (not_lt_of_ge (hab x hx y hy).le)
      rw [hz]
      decide
    · have hc : (∑ y ∈ B, if y < x then (1 : ℕ) else 0) = ∑ _ ∈ B, 1 :=
        Finset.sum_congr rfl fun y hy => ite_eq_left (hba x hx y hy)
      rw [hc]
      simpa using heven ⟨B, (hfiber D hB).1⟩
  · decide

/-- Regrouping pairwise order-separated even blocks has trivial fermionic sign.
Even cardinalities alone would not suffice for interleaved blocks. -/
theorem externalPartitionSourceSign_eq_one_of_separated
    {S : Finset (Fin (2 * E))} (π : Finpartition S)
    (heven : ∀ B : π.parts, Even B.1.card)
    (hsep : ∀ B C : π.parts, B ≠ C →
      (∀ x ∈ B.1, ∀ y ∈ C.1, x < y) ∨
      (∀ x ∈ B.1, ∀ y ∈ C.1, y < x)) :
    externalPartitionSourceSign π = 1 :=
  externalPartitionSourceSign_eq_one_of_le_of_separated π π le_rfl heven hsep

/-- Grouping an external set into a single source block has trivial
fermionic shuffle sign. This is the diagonal normalization needed for the
triangular source moment-to-cumulant transform. -/
theorem externalPartitionSourceSign_top
    (S : Finset (Fin (2 * E))) :
    externalPartitionSourceSign (⊤ : Finpartition S) = 1 := by
  classical
  haveI : Subsingleton (↥(⊤ : Finpartition S).parts) :=
    ⟨fun B C => Subtype.ext (Finpartition.parts_top_subsingleton S B.2 C.2)⟩
  unfold externalPartitionSourceSign externalPartitionOrderSign
  rw [Combinatorics.FamilySlotShuffleTo.orderedBlockInversionCount_eq_zero_of_subsingleton]
  exact pow_zero _

/-- For every vacuum-free physical Wick diagram, its source external-partition
shuffle sign equals the sign obtained from the actual full-graph connected
components, with any chosen component order.

The proof uses the *sets of occupied ambient external slots*, rather than
casting between separately indexed local `Fin` types. The occupied sets agree
by the exact connected-component/external-block equivalence, and the order
independence uses even external component sizes. -/
theorem externalPartitionSourceSign_eq_componentExternalOrderSign_of_vacuumFree
    {S : Finset (Fin N)} (d : VertexDiagram.EvenBlocks r ExternalLabel InternalLabel E N S)
    (hVac : HasNoVacuumComponent d.vertexGraph)
    (blockOrder : d.vertexGraph.componentPartition.parts ≃
      Fin (Fintype.card d.vertexGraph.componentPartition.parts)) :
    externalPartitionSourceSign (d.vertexGraph.componentPartitionAlong Sum.inl) =
      componentExternalOrderSign d blockOrder := by
  classical
  let π := d.vertexGraph.componentPartitionAlong Sum.inl
  let e := vacuumFreeComponentsEquivExternalBlocks d.vertexGraph hVac
  let sourceOrder : π.parts ≃ Fin (Fintype.card π.parts) := Fintype.equivFin π.parts
  let hcard : Fintype.card d.vertexGraph.componentPartition.parts =
      Fintype.card π.parts := Fintype.card_congr e
  let compOrder : d.vertexGraph.componentPartition.parts ≃
      Fin (Fintype.card d.vertexGraph.componentPartition.parts) :=
    (e.trans sourceOrder).trans (Fin.castOrderIso hcard.symm).toEquiv
  change externalPartitionOrderSign π sourceOrder = componentExternalOrderSign d blockOrder
  rw [← componentExternalOrderSign_eq_of_blockOrder d compOrder blockOrder]
  unfold externalPartitionOrderSign componentExternalOrderSign
  rw [← π.shuffleOfIncreasingOrder.castTotalEquiv_orderedBlockInversionCount
    (Finset.card_fin (2 * E)) sourceOrder]
  congr 1
  symm
  refine d.componentExternalShuffle.orderedBlockInversionCount_eq_of_blockSlotSet
    π.shuffleOfIncreasingOrderFull e ?_ compOrder sourceOrder
    (fun _ _ => (Fin.castOrderIso hcard.symm).lt_iff_lt)
  intro B
  rw [π.shuffleOfIncreasingOrderFull_blockSlotSet,
    show (e B).1 = B.1.toLeft from vacuumFreeComponentsEquivExternalBlocks_apply d.vertexGraph hVac B]
  ext x
  rw [d.componentExternalShuffle.mem_blockSlotSet, Finset.mem_toLeft, Subtype.ext_iff]
  exact d.vertexGraph.componentBlock_eq_iff_mem B.2 _

end Fermionic
end SecondQuantization
