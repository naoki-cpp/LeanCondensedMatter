import LeanCondensedMatter.Math.Combinatorics.SetPartition.Refinement
import Mathlib.Data.Finset.Lattice.Fold

set_option linter.style.header false

/-!
# Coarsenings of a finite set partition

A coarsening of a partition `π` is equivalently a partition of the finite set `π.parts`. This is the
upper-interval counterpart of the refinement-fiber decomposition. The union of a subfamily of
blocks is its lattice join (`Finset.sup id`); the native supremum-independence laws control
these joins without a separate set-union operation.
-/

variable {α : Type*} [DecidableEq α]

namespace Finpartition

variable {a : Finset α}

private def blockFiber (π : Finpartition a) (B : Finset α) : Finset (Finset α) :=
  π.parts.filter fun A => A ≤ B

/-- A coarsening of `π` induces a partition of the block set of `π`. -/
private def quotientByCoarsening (π σ : Finpartition a) (hπσ : π ≤ σ) :
    Finpartition π.parts := by
  classical
  refine Finpartition.ofExistsUnique
    (σ.parts.image (blockFiber π)) ?_ ?_ ?_
  · intro C hC
    obtain ⟨B, hB, rfl⟩ := Finset.mem_image.mp hC
    exact Finset.filter_subset _ _
  · intro A hA
    obtain ⟨B, hB, hAB⟩ := hπσ hA
    refine ⟨blockFiber π B, ⟨Finset.mem_image.mpr ⟨B, hB, rfl⟩,
      Finset.mem_filter.mpr ⟨hA, hAB⟩⟩, ?_⟩
    intro C hC
    obtain ⟨hC, hAC⟩ := hC
    obtain ⟨B', hB', rfl⟩ := Finset.mem_image.mp hC
    have hAB' : A ≤ B' := (Finset.mem_filter.mp hAC).2
    rw [eq_of_inf_ne_bot hB hB' hAB hAB' (π.ne_bot hA)]
  · intro h0
    obtain ⟨B, hB, hfiber⟩ := Finset.mem_image.mp h0
    obtain ⟨A, hA, hAB⟩ := exists_le_of_le hπσ hB
    have hmem : A ∈ blockFiber π B := Finset.mem_filter.mpr ⟨hA, hAB⟩
    rw [hfiber] at hmem
    simpa using hmem

/-- A partition of the block set of `π` induces a coarsening by taking joins of its blocks.
The independence and covering laws are inherited from the two finite partitions. -/
private def liftBlockPartition (π : Finpartition a) (Q : Finpartition π.parts) :
    Finpartition a := by
  classical
  refine {
    parts := Q.parts.image (fun C => C.sup id)
    supIndep := ?_
    sup_parts := ?_
    bot_notMem := ?_
  }
  · apply Finset.SupIndep.image
    change Q.parts.SupIndep (fun C => C.sup id)
    rw [Finset.supIndep_iff_pairwiseDisjoint]
    intro C hC D hD hCD
    exact π.supIndep.disjoint_sup_sup (Q.le hC) (Q.le hD) (Q.disjoint hC hD hCD)
  · rw [Finset.sup_image]
    change (Q.parts.sup fun C => C.sup id) = a
    rw [← Finset.sup_biUnion]
    change (Q.parts.biUnion id).sup id = a
    rw [Q.biUnion_parts, π.sup_parts]
  · intro h
    obtain ⟨C, hC, he⟩ := Finset.mem_image.mp h
    obtain ⟨A, hA⟩ := Q.nonempty_of_mem_parts hC
    exact π.ne_bot (Q.le hC hA) ((Finset.sup_eq_bot_iff id C).mp he A hA)

/-- Each coarse block is the join of the finer blocks it contains. -/
theorem sup_filter_parts_eq_of_le {π σ : Finpartition a} (hπσ : π ≤ σ)
    {B : Finset α} (hB : B ∈ σ.parts) :
    (π.parts.filter fun A => A ≤ B).sup id = B := by
  classical
  rw [Finset.sup_eq_biUnion]
  ext x
  constructor
  · intro hx
    obtain ⟨A, hA, hxA⟩ := Finset.mem_biUnion.mp hx
    exact (Finset.mem_filter.mp hA).2 hxA
  · intro hxB
    have hxa : x ∈ a := σ.le hB hxB
    obtain ⟨A, hA, hxA⟩ := π.exists_mem hxa
    obtain ⟨C, hC, hAC⟩ := hπσ hA
    have hCB : C = B := σ.eq_of_mem_parts hC hB (hAC hxA) hxB
    subst C
    exact Finset.mem_biUnion.mpr
      ⟨A, Finset.mem_filter.mpr ⟨hA, hAC⟩, hxA⟩

/-- Taking the union of any subfamily of partition blocks and recovering the blocks
contained in that union are inverse operations. -/
private theorem blockFiber_sup_eq (π : Finpartition a)
    {C : Finset (Finset α)} (hC : C ⊆ π.parts) :
    blockFiber π (C.sup id) = C := by
  classical
  ext A
  simp only [blockFiber, Finset.mem_filter]
  refine ⟨fun ⟨hAπ, hAle⟩ => ?_, fun hAC => ⟨hC hAC, Finset.le_sup (f := id) hAC⟩⟩
  by_contra h
  exact π.ne_bot hAπ (disjoint_self.mp ((π.supIndep hC hAπ h).mono_right hAle))

private theorem le_liftBlockPartition (π : Finpartition a) (Q : Finpartition π.parts) :
    π ≤ liftBlockPartition π Q := by
  classical
  intro A hA
  obtain ⟨C, hC, hAC⟩ := Q.exists_mem hA
  exact ⟨C.sup id, Finset.mem_image.mpr ⟨C, hC, rfl⟩,
    Finset.le_sup (f := id) hAC⟩

private theorem lift_quotientByCoarsening_eq {π σ : Finpartition a} (hπσ : π ≤ σ) :
    liftBlockPartition π (quotientByCoarsening π σ hπσ) = σ := by
  classical
  apply Finpartition.ext
  change (σ.parts.image (blockFiber π)).image (fun C => C.sup id) = σ.parts
  rw [Finset.image_image]
  exact (Finset.image_congr (g := id) (fun B hB => sup_filter_parts_eq_of_le hπσ hB)).trans
    Finset.image_id

private theorem quotient_liftBlockPartition_eq (π : Finpartition a) (Q : Finpartition π.parts) :
    quotientByCoarsening π (liftBlockPartition π Q) (le_liftBlockPartition π Q) = Q := by
  classical
  apply Finpartition.ext
  change (Q.parts.image (fun C => C.sup id)).image (blockFiber π) = Q.parts
  rw [Finset.image_image]
  exact (Finset.image_congr (g := id) (fun C hC => blockFiber_sup_eq π (Q.le hC))).trans
    Finset.image_id

/-- Coarsenings of `π` are order-isomorphic to partitions of the block set of `π`. -/
def coarseningsOrderIsoBlockPartitions (π : Finpartition a) :
    {σ : Finpartition a // π ≤ σ} ≃o Finpartition π.parts := by
  classical
  refine Equiv.toOrderIso {
    toFun σ := quotientByCoarsening π σ.1 σ.2
    invFun Q := ⟨liftBlockPartition π Q, le_liftBlockPartition π Q⟩
    left_inv σ := Subtype.ext (lift_quotientByCoarsening_eq σ.2)
    right_inv Q := quotient_liftBlockPartition_eq π Q
  } ?_ ?_
  · intro σ τ hστ C hC
    obtain ⟨B, hB, rfl⟩ := Finset.mem_image.mp hC
    obtain ⟨D, hD, hBD⟩ := (show σ.val ≤ τ.val from hστ) hB
    refine ⟨blockFiber π D, Finset.mem_image.mpr ⟨D, hD, rfl⟩, ?_⟩
    intro A hA
    obtain ⟨hAπ, hAB⟩ := Finset.mem_filter.mp hA
    exact Finset.mem_filter.mpr ⟨hAπ, hAB.trans hBD⟩
  · intro Q Q' hQQ' B hB
    obtain ⟨C, hC, rfl⟩ := Finset.mem_image.mp hB
    obtain ⟨C', hC', hCC'⟩ := hQQ' hC
    exact ⟨C'.sup id, Finset.mem_image.mpr ⟨C', hC', rfl⟩, Finset.sup_mono hCC'⟩

/-- Coarsenings of a finite partition form a finite type. -/
noncomputable instance coarseningsFintype (π : Finpartition a) :
    Fintype {σ : Finpartition a // π ≤ σ} :=
  Fintype.ofEquiv (Finpartition π.parts) (coarseningsOrderIsoBlockPartitions π).toEquiv.symm

/-- Passing from a coarsening of `π` to the induced partition of the block set preserves the
number of blocks. -/
theorem card_parts_coarseningsOrderIsoBlockPartitions (π : Finpartition a)
    (σ : {σ : Finpartition a // π ≤ σ}) :
    (coarseningsOrderIsoBlockPartitions π σ).parts.card = σ.1.parts.card := by
  classical
  change (σ.1.parts.image (blockFiber π)).card = σ.1.parts.card
  rw [Finset.card_image_iff]
  intro B hB C hC hBC
  have hflat := congrArg (fun C : Finset (Finset α) => C.sup id) hBC
  simpa only [blockFiber, sup_filter_parts_eq_of_le σ.2 hB, sup_filter_parts_eq_of_le σ.2 hC] using hflat



/-- Products over lifted coarsening blocks are products over their grouping fibers. -/
theorem prod_parts_coarseningsOrderIsoBlockPartitions_symm
    {M : Type*} [CommMonoid M] (π : Finpartition a) (Q : Finpartition π.parts)
    (f : Finset α → M) :
    (∏ B ∈ (π.coarseningsOrderIsoBlockPartitions.symm Q).val.parts, f B) =
      ∏ C ∈ Q.parts, f (C.sup id) := by
  classical
  change (∏ B ∈ Q.parts.image (fun C => C.sup id), f B) = _
  rw [Finset.prod_image]
  intro U hU V hV h
  simpa only [blockFiber_sup_eq π (Q.le hU), blockFiber_sup_eq π (Q.le hV)] using
    congrArg (blockFiber π) h

noncomputable section

/-- In refinement order the join is the finest common coarsening.
It exists because the partition poset is finite and has meets and a top element. -/
scoped instance instSemilatticeSupFinset : SemilatticeSup (Finpartition a) := by
  classical
  exact
    { sup := fun π ρ => (Finset.univ.filter fun σ => π ≤ σ ∧ ρ ≤ σ).inf id
      le_sup_left := fun _ _ => Finset.le_inf fun _ h => (Finset.mem_filter.mp h).2.1
      le_sup_right := fun _ _ => Finset.le_inf fun _ h => (Finset.mem_filter.mp h).2.2
      sup_le := fun _ _ σ hp hr =>
        Finset.inf_le (f := id) (Finset.mem_filter.mpr ⟨Finset.mem_univ σ, hp, hr⟩) }

end

end Finpartition
