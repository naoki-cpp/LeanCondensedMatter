import LeanCondensedMatter.Math.Combinatorics.Shuffle.FamilySlotShuffleInversions
import LeanCondensedMatter.Math.Combinatorics.Shuffle.FinpartitionOrderShuffle
import LeanCondensedMatter.SecondQuantization.Common.Algebra.Statistics
import LeanCondensedMatter.SecondQuantization.Common.Diagrammatics.ExternalInsertion.Components.ComponentRestriction
import Mathlib.Analysis.Complex.Basic
import LeanCondensedMatter.SecondQuantization.Fermionic.Diagrammatics.ExternalInsertion.Amplitude
import Mathlib.Data.Fintype.EquivFin

set_option linter.style.header false

/-!
# Fermionic component and source partition signs

## Fermionic external-component shuffle sign

The canonical external-insertion component shuffle groups external legs by connected component,
preserving their increasing order within each block. Its ordered block-inversion count determines
the fermionic exchange sign that remains in component amplitude factorization.

The component order is explicit in the componentwise factorization formula, but the
fermionic sign is invariant under that choice because each component has an
even external-leg count. Time ordering is handled downstream.

## Fermionic external-source partition signs

The source convention fixes a canonical block order for the external-slot
shuffle. We compare it to the fermionic regrouping sign of actual Wick
diagram components, including the vacuum-free multi-component case.
The corresponding source sign is independent of physical Dyson coefficients.
-/

namespace SecondQuantization
namespace Fermionic

open Combinatorics

variable {ExternalLabel InternalLabel : Type*} {E N : ℕ}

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
  exact π.shuffleOfIncreasingOrder.pow_orderedBlockInversionCount_eq_of_even_sizes
    (by norm_num [Common.Statistics.zetaInt_fermion]) order₁ order₂ heven

/-- Fermionic exchange sign for regrouping ambient external insertions into component blocks,
preserving the canonical increasing external order inside each component. -/
noncomputable def componentExternalOrderSign
    {S : Finset (Fin N)}
    (d : Common.ExternalInsertionDiagram ExternalLabel InternalLabel E N S)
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
    (d : Common.ExternalInsertionDiagram ExternalLabel InternalLabel E N S)
    (order₁ order₂ :
      d.vertexGraph.componentPartition.parts ≃
        Fin (Fintype.card d.vertexGraph.componentPartition.parts)) :
    componentExternalOrderSign d order₁ = componentExternalOrderSign d order₂ := by
  unfold componentExternalOrderSign
  exact d.componentExternalShuffle.pow_orderedBlockInversionCount_eq_of_even_sizes
    (by norm_num [Common.Statistics.zetaInt_fermion])
    order₁ order₂ (fun B => ⟨d.externalPairCount B, by omega⟩)

/-- The external-order fermionic sign only involves connected components
meeting the external sector. Pure-vacuum components may occur anywhere in
the explicit block order but contribute no inversions. -/
theorem componentExternalOrderSign_eq_supportedParts
    {S : Finset (Fin N)}
    (d : Common.ExternalInsertionDiagram ExternalLabel InternalLabel E N S)
    (blockOrder :
      d.vertexGraph.componentPartition.parts ≃
        Fin (Fintype.card d.vertexGraph.componentPartition.parts)) :
    componentExternalOrderSign d blockOrder =
      (Common.Statistics.fermion.zetaInt : ℂ) ^
        (∑ BC ∈ (Common.externallySupportedComponentParts d.vertexGraph).offDiag,
          if blockOrder BC.1 < blockOrder BC.2 then
            d.componentExternalShuffle.blockInversionCount BC.1 BC.2 else 0) := by
  unfold componentExternalOrderSign
  congr 1
  apply d.componentExternalShuffle.orderedBlockInversionCount_eq_sum_offDiag
  intro B hB
  have hVac : Common.ComponentIsVacuum
      (B : Finset (Common.ExternalInsertionVertex E S)) :=
    fun h => hB ((Common.mem_externallySupportedComponentParts d.vertexGraph B).2 h)
  simp [d.externalPairCount_eq_zero_of_vacuum B hVac]

/-- A diagram with all external insertions in one connected component has no
external regrouping sign, even if additional pure-vacuum components remain.

The chosen component order is immaterial: all other components carry zero
external slots and therefore contribute no inter-block inversions. -/
theorem componentExternalOrderSign_eq_one_of_allExternalVerticesConnected
    {S : Finset (Fin N)}
    (d : Common.ExternalInsertionDiagram ExternalLabel InternalLabel E N S)
    (anchor : Fin (2 * E))
    (hconnected : Common.AllExternalVerticesConnected d.vertexGraph)
    (blockOrder :
      d.vertexGraph.componentPartition.parts ≃
        Fin (Fintype.card d.vertexGraph.componentPartition.parts)) :
    componentExternalOrderSign d blockOrder = 1 := by
  classical
  let A : d.vertexGraph.componentPartition.parts :=
    ⟨d.vertexGraph.componentBlock (Sum.inl anchor),
      d.vertexGraph.componentBlock_mem_componentPartition (Sum.inl anchor)⟩
  have hsingle : Common.externallySupportedComponentParts d.vertexGraph = {A} :=
    (Common.allExternalVerticesConnected_iff_supportedComponentParts_eq_singleton
      d.vertexGraph anchor).mp hconnected
  rw [componentExternalOrderSign_eq_supportedParts d blockOrder, hsingle]
  simp

end Fermionic
end SecondQuantization

namespace SecondQuantization
namespace Fermionic

open Common
open scoped BigOperators

variable {Mode : Type*} {E : ℕ}

/-- A fixed convention for a partition's fermionic source sign. For partitions
with even blocks the choice of block order does not affect the result. Odd
blocks produce zero terms in the physical connected-diagram product. -/
noncomputable def externalPartitionSourceSign
    {S : Finset (Fin (2 * E))} (π : Finpartition S) : ℂ :=
  externalPartitionOrderSign π (Fintype.equivFin π.parts)

/-- The sign of an even-block refinement is the coarse sign times its
block-local signs, by the statistics-independent shuffle factorization. -/
theorem externalPartitionSourceSign_bind
    {S : Finset (Fin (2 * E))} (σ : Finpartition S)
    (Q : ∀ B : σ.parts, Finpartition B.1)
    (heven : ∀ C : (σ.bind fun B hB => Q ⟨B, hB⟩).parts, Even C.1.card) :
    externalPartitionSourceSign (σ.bind fun B hB => Q ⟨B, hB⟩) =
      externalPartitionSourceSign σ * ∏ B : σ.parts, externalPartitionSourceSign (Q B) := by
  unfold externalPartitionSourceSign externalPartitionOrderSign
  exact Finpartition.pow_orderedBlockInversionCount_bind
    (Common.Statistics.fermion.zetaInt : ℂ)
    (by norm_num [Common.Statistics.zetaInt_fermion])
    (by norm_num [Common.Statistics.zetaInt_fermion]) σ Q heven

/-- Any coarsening of pairwise order-separated even observable blocks has
trivial fermionic source sign. The coarser blocks themselves may interleave:
for each fixed leg, its inversions with a constituent observable block have
even cardinality. -/
theorem externalPartitionSourceSign_eq_one_of_separated_refinement
    {S : Finset (Fin (2 * E))} (ρ π : Finpartition S) (hρπ : ρ ≤ π)
    (heven : ∀ B : ρ.parts, Even B.1.card)
    (hsep : ∀ B C : ρ.parts, B ≠ C →
      (∀ x ∈ B.1, ∀ y ∈ C.1, x < y) ∨
      (∀ x ∈ B.1, ∀ y ∈ C.1, y < x)) :
    externalPartitionSourceSign π = 1 := by
  classical
  let shuffle := π.shuffleOfIncreasingOrder
  have hInv (B C : π.parts) (hne : B ≠ C) :
      Even (shuffle.blockInversionCount B C) := by
    change Even (π.shuffleOfIncreasingOrder.blockInversionCount B C)
    rw [Finpartition.shuffleOfIncreasingOrder_blockInversionCount S π B C hne]
    apply Finset.even_sum
    intro x hx
    obtain ⟨A, hA, hxA⟩ := ρ.exists_mem (π.le B.2 hx)
    obtain ⟨D, hD, hAD⟩ := hρπ hA
    have hDB : D = B.1 := π.eq_of_mem_parts hD B.2 (hAD hxA) hx
    have hAB : A ⊆ B.1 := hDB ▸ hAD
    let q := ρ.restrict (π.le C.2)
    have hsum : (∑ y ∈ C.1, if y < x then (1 : ℕ) else 0) =
        ∑ T ∈ q.parts, ∑ y ∈ T, if y < x then 1 else 0 := by
      calc
        _ = ∑ y ∈ q.parts.biUnion id, if y < x then (1 : ℕ) else 0 := by
          rw [q.biUnion_parts]
        _ = _ := Finset.sum_biUnion q.disjoint
    rw [hsum]
    apply Finset.even_sum
    intro T hT
    obtain ⟨hTne, U, hU, hUT⟩ := Finpartition.mem_restrict_iff.mp hT
    obtain ⟨V, hV, hUV⟩ := hρπ hU
    have hTV : T ⊆ V := by
      rw [← hUT]
      exact inf_le_left.trans hUV
    have hVC : V = C.1 :=
      Finpartition.eq_of_inf_ne_bot hV C.2 hTV (q.le hT) hTne
    have hUC : U ⊆ C.1 := hVC ▸ hUV
    have hUeq : U = T := (inf_eq_left.mpr hUC).symm.trans hUT
    rw [← hUeq]
    have hAU : (⟨A, hA⟩ : ρ.parts) ≠ ⟨U, hU⟩ := by
      intro he
      have hAU' : A = U := congrArg Subtype.val he
      apply hne
      apply Subtype.ext
      exact Finpartition.eq_of_inf_ne_bot B.2 C.2 hAB (hAU'.symm ▸ hUC) (ρ.ne_bot hA)
    rcases hsep ⟨A, hA⟩ ⟨U, hU⟩ hAU with h | h
    · rw [Finset.sum_eq_zero (fun y hy' => ite_eq_right (not_lt_of_ge (h x hxA y hy').le))]
      decide
    · have hc : (∑ y ∈ U, if y < x then (1 : ℕ) else 0) = U.card := by
        calc
          _ = ∑ _y ∈ U, (1 : ℕ) :=
            Finset.sum_congr rfl fun y hy' => ite_eq_left (h x hxA y hy')
          _ = _ := by simp
      rw [hc]
      exact heven ⟨U, hU⟩
  have hEven : Even (shuffle.orderedBlockInversionCount (Fintype.equivFin π.parts)) := by
    unfold Combinatorics.FamilySlotShuffleTo.orderedBlockInversionCount
    apply Finset.even_sum
    intro BC hBC
    by_cases h : Fintype.equivFin π.parts BC.1 < Fintype.equivFin π.parts BC.2
    · rw [ite_eq_left h]
      exact hInv BC.1 BC.2 (Finset.mem_offDiag.mp hBC).2.2
    · rw [ite_eq_right h]
      decide
  unfold externalPartitionSourceSign externalPartitionOrderSign
  change (Common.Statistics.fermion.zetaInt : ℂ) ^
    shuffle.orderedBlockInversionCount (Fintype.equivFin π.parts) = 1
  rw [Common.Statistics.zetaInt_fermion, Int.cast_neg, Int.cast_one,
    neg_one_pow_eq_ite, ite_eq_left hEven]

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
    {n : ℕ} (d : ExternalInsertionWickDiagram Mode E n)
    (hVac : HasNoVacuumComponent d.vertexGraph)
    (blockOrder : d.vertexGraph.componentPartition.parts ≃
      Fin (Fintype.card d.vertexGraph.componentPartition.parts)) :
    externalPartitionSourceSign (externalComponentPartition d.vertexGraph) =
      componentExternalOrderSign d blockOrder := by
  classical
  let π := externalComponentPartition d.vertexGraph
  let e := vacuumFreeComponentsEquivExternalBlocks d.vertexGraph hVac
  let sourceOrder : π.parts ≃ Fin (Fintype.card π.parts) := Fintype.equivFin π.parts
  let hcard : Fintype.card d.vertexGraph.componentPartition.parts =
      Fintype.card π.parts := Fintype.card_congr e
  let compOrder : d.vertexGraph.componentPartition.parts ≃
      Fin (Fintype.card d.vertexGraph.componentPartition.parts) :=
    (e.trans sourceOrder).trans (Fin.castOrderIso hcard.symm).toEquiv
  have hset (B : d.vertexGraph.componentPartition.parts) :
      d.componentExternalShuffle.blockSlotSet B =
        π.shuffleOfIncreasingOrderFull.blockSlotSet (e B) := by
    rw [d.componentExternalShuffle_blockSlotSet, π.shuffleOfIncreasingOrderFull_blockSlotSet]
    exact (vacuumFreeComponentsEquivExternalBlocks_apply d.vertexGraph hVac B).symm
  have horder (B C : d.vertexGraph.componentPartition.parts) :
      compOrder B < compOrder C ↔
        sourceOrder (e B) < sourceOrder (e C) :=
    (Fin.castOrderIso hcard.symm).lt_iff_lt
  change externalPartitionOrderSign π sourceOrder = componentExternalOrderSign d blockOrder
  rw [← componentExternalOrderSign_eq_of_blockOrder d compOrder blockOrder]
  unfold externalPartitionOrderSign componentExternalOrderSign
  rw [← Finpartition.shuffleOfIncreasingOrderFull_orderedBlockInversionCount]
  exact congrArg (fun n : ℕ => (Common.Statistics.fermion.zetaInt : ℂ) ^ n)
    (d.componentExternalShuffle.orderedBlockInversionCount_eq_of_blockSlotSet
      π.shuffleOfIncreasingOrderFull e hset compOrder sourceOrder horder).symm


end Fermionic
end SecondQuantization
