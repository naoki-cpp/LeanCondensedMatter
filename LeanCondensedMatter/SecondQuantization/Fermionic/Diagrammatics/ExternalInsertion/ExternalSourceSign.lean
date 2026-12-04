import LeanCondensedMatter.SecondQuantization.Fermionic.Diagrammatics.ExternalInsertion.ComponentSign
import LeanCondensedMatter.SecondQuantization.Fermionic.Diagrammatics.ExternalInsertion.Diagram
import LeanCondensedMatter.SecondQuantization.Common.Diagrammatics.ExternalInsertion.Components.ComponentRestriction
import Mathlib.Data.Fintype.EquivFin

set_option linter.style.header false

/-!
# Fermionic external-source partition signs

The source convention fixes a canonical block order for the external-slot
shuffle. We compare it to the fermionic regrouping sign of actual Wick
diagram components, including the vacuum-free multi-component case.
The corresponding source sign is independent of physical Dyson coefficients.
-/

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

/-- A partition into pairwise separated even blocks has trivial Koszul sign.
The condition is on the ambient positions, not on the arbitrary enumeration
of the blocks. -/
theorem externalPartitionSourceSign_eq_one_of_separated
    {S : Finset (Fin (2 * E))} (π : Finpartition S)
    (heven : ∀ B : π.parts, Even (B : Finset (Fin (2 * E))).card)
    (hsep : ∀ B C : π.parts, B ≠ C →
      (∀ x ∈ B.1, ∀ y ∈ C.1, x < y) ∨
      (∀ x ∈ B.1, ∀ y ∈ C.1, y < x)) :
    externalPartitionSourceSign π = 1 := by
  classical
  let shuffle := π.shuffleOfIncreasingOrder
  have hInv (B C : π.parts) (hne : B ≠ C) :
      Even (shuffle.blockInversionCount B C) := by
    have hz (D F : π.parts) (hne' : D ≠ F)
        (h : ∀ x ∈ D.1, ∀ y ∈ F.1, x < y) :
        shuffle.blockInversionCount D F = 0 := by
      rw [Finpartition.shuffleOfIncreasingOrder_blockInversionCount S π D F hne']
      exact Finset.sum_eq_zero (fun x hx =>
        Finset.sum_eq_zero (fun y hy => ite_eq_right (not_lt_of_ge (h x hx y hy).le)))
    rcases hsep B C hne with h | h
    · rw [hz B C hne h]
      decide
    · have hs := shuffle.blockInversionCount_add_swap B C hne
      rw [hz C B hne.symm (fun y hy x hx => h x hx y hy), add_zero] at hs
      rw [hs]
      exact (heven B).mul_right _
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

/-- The Koszul weight of a partition obtained by refining each block equals
the coarse Koszul weight times the local refinement weights, provided every
refined block is even. -/
theorem externalPartitionSourceSign_bind
    {S : Finset (Fin (2 * E))} (σ : Finpartition S)
    (Q : ∀ B : σ.parts, Finpartition (B : Finset (Fin (2 * E))))
    (heven : ∀ (B : σ.parts) (C : (Q B).parts),
      Even (C : Finset (Fin (2 * E))).card) :
    externalPartitionSourceSign (σ.bind fun B hB => Q ⟨B, hB⟩) =
      externalPartitionSourceSign σ * ∏ B : σ.parts, externalPartitionSourceSign (Q B) := by
  unfold externalPartitionSourceSign externalPartitionOrderSign
  exact Finpartition.pow_orderedBlockInversionCount_bind σ Q heven
    (by norm_num [Common.Statistics.zetaInt_fermion])

/-- Above a grouping with even separated blocks, every coarsening has unit
Koszul weight, even when its blocks are not themselves separated. -/
theorem externalPartitionSourceSign_eq_one_of_coarsening_separated
    {S : Finset (Fin (2 * E))} {ρ σ : Finpartition S} (h : ρ ≤ σ)
    (heven : ∀ B : ρ.parts, Even (B : Finset (Fin (2 * E))).card)
    (hsep : ∀ B C : ρ.parts, B ≠ C →
      (∀ x ∈ B.1, ∀ y ∈ C.1, x < y) ∨
      (∀ x ∈ B.1, ∀ y ∈ C.1, y < x)) :
    externalPartitionSourceSign σ = 1 := by
  classical
  let Q (B : σ.parts) := ρ.restrict (σ.le B.2)
  have hmem (B : σ.parts) (C : (Q B).parts) : C.1 ∈ ρ.parts := by
    obtain ⟨hC0, D, hD, hDC⟩ := Finpartition.mem_restrict_iff.mp C.2
    obtain ⟨B', hB', hDB'⟩ := h hD
    have hBB' : B.1 = B' := Finpartition.eq_of_inf_ne_bot B.2 hB'
      (show C.1 ≤ B.1 from (Q B).le C.2)
      (show C.1 ≤ B' from hDC ▸ inf_le_left.trans hDB') hC0
    rw [← hBB'] at hDB'
    rw [inf_eq_left.2 hDB'] at hDC
    exact hDC ▸ hD
  have hE (B : σ.parts) (C : (Q B).parts) :
      Even (C : Finset (Fin (2 * E))).card := heven ⟨C.1, hmem B C⟩
  have hQ (B : σ.parts) : externalPartitionSourceSign (Q B) = 1 := by
    apply externalPartitionSourceSign_eq_one_of_separated _ (hE B)
    intro C D hne
    exact hsep ⟨C.1, hmem B C⟩ ⟨D.1, hmem B D⟩
      (fun hCD => hne (Subtype.ext (congrArg Subtype.val hCD)))
  have hfactor := externalPartitionSourceSign_bind σ Q hE
  change externalPartitionSourceSign
      (σ.bind fun B hB => ρ.restrict (σ.le hB)) = _ at hfactor
  rw [Finpartition.bind_restrict_eq_of_le h, externalPartitionSourceSign_eq_one_of_separated
    ρ heven hsep] at hfactor
  simpa [hQ] using hfactor.symm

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
