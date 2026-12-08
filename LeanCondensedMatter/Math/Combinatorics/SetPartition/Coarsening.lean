import LeanCondensedMatter.Math.Combinatorics.SetPartition.Refinement

set_option linter.style.header false

/-!
# Coarsenings of a finite set partition

A coarsening of a partition `π` is equivalently a partition of the finite set `π.parts`. This is the
upper-interval counterpart of the refinement-fiber decomposition.
-/

variable {α : Type*} [DecidableEq α]

namespace Finpartition

variable {a : Finset α}

private def blockFiber (π : Finpartition a) (B : Finset α) : Finset (Finset α) :=
  π.parts.filter fun A => A ≤ B

private def flattenBlock (C : Finset (Finset α)) : Finset α :=
  C.biUnion id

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

/-- A partition of the block set of `π` induces a coarsening of `π` by taking blockwise unions. -/
private def liftBlockPartition (π : Finpartition a) (Q : Finpartition π.parts) :
    Finpartition a := by
  classical
  refine Finpartition.ofExistsUnique
    (Q.parts.image flattenBlock) ?_ ?_ ?_
  · intro B hB
    obtain ⟨C, hC, rfl⟩ := Finset.mem_image.mp hB
    exact Finset.biUnion_subset.mpr (fun A hA => π.le (Q.le hC hA))
  · intro x hx
    obtain ⟨A, hA, hxA⟩ := π.exists_mem hx
    obtain ⟨C, hC, hAC⟩ := Q.exists_mem hA
    refine ⟨flattenBlock C, ⟨Finset.mem_image.mpr ⟨C, hC, rfl⟩,
      Finset.mem_biUnion.mpr ⟨A, hAC, hxA⟩⟩, ?_⟩
    intro D hD
    obtain ⟨hD, hxD⟩ := hD
    obtain ⟨C', hC', rfl⟩ := Finset.mem_image.mp hD
    obtain ⟨A', hA'C', hxA'⟩ := Finset.mem_biUnion.mp hxD
    have hA' : A' ∈ π.parts := Q.le hC' hA'C'
    have hAA' : A' = A := π.eq_of_mem_parts hA' hA hxA' hxA
    subst A'
    rw [Q.eq_of_mem_parts hC' hC hA'C' hAC]
  · intro h0
    obtain ⟨C, hC, hflatten⟩ := Finset.mem_image.mp h0
    obtain ⟨A, hAC⟩ := Q.nonempty_of_mem_parts hC
    have hne : (flattenBlock C).Nonempty :=
      Finset.biUnion_nonempty.mpr ⟨A, hAC, π.nonempty_of_mem_parts (Q.le hC hAC)⟩
    exact hne.ne_empty hflatten

private theorem flatten_blockFiber_eq {π σ : Finpartition a} (hπσ : π ≤ σ)
    {B : Finset α} (hB : B ∈ σ.parts) :
    flattenBlock (blockFiber π B) = B := by
  classical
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
private theorem blockFiber_flatten_eq (π : Finpartition a)
    {C : Finset (Finset α)} (hC : C ⊆ π.parts) :
    blockFiber π (flattenBlock C) = C := by
  classical
  ext A
  constructor
  · intro hA
    obtain ⟨hAπ, hAle⟩ := Finset.mem_filter.mp hA
    obtain ⟨x, hxA⟩ := Finset.nonempty_iff_ne_empty.mpr (π.ne_bot hAπ)
    obtain ⟨A', hA'C, hxA'⟩ := Finset.mem_biUnion.mp (hAle hxA)
    have hAA' : A = A' := π.eq_of_mem_parts hAπ (hC hA'C) hxA hxA'
    rwa [hAA']
  · intro hAC
    exact Finset.mem_filter.mpr ⟨hC hAC, Finset.subset_biUnion_of_mem id hAC⟩

private theorem le_liftBlockPartition (π : Finpartition a) (Q : Finpartition π.parts) :
    π ≤ liftBlockPartition π Q := by
  classical
  intro A hA
  obtain ⟨C, hC, hAC⟩ := Q.exists_mem hA
  exact ⟨flattenBlock C, Finset.mem_image.mpr ⟨C, hC, rfl⟩,
    Finset.subset_biUnion_of_mem id hAC⟩

private theorem quotientByCoarsening_mono {π σ τ : Finpartition a}
    (hπσ : π ≤ σ) (hπτ : π ≤ τ) (hστ : σ ≤ τ) :
    quotientByCoarsening π σ hπσ ≤ quotientByCoarsening π τ hπτ := by
  classical
  intro C hC
  obtain ⟨B, hB, rfl⟩ := Finset.mem_image.mp hC
  obtain ⟨D, hD, hBD⟩ := hστ hB
  refine ⟨blockFiber π D, Finset.mem_image.mpr ⟨D, hD, rfl⟩, ?_⟩
  intro A hA
  obtain ⟨hAπ, hAB⟩ := Finset.mem_filter.mp hA
  exact Finset.mem_filter.mpr ⟨hAπ, hAB.trans hBD⟩

private theorem liftBlockPartition_mono (π : Finpartition a) {Q Q' : Finpartition π.parts}
    (hQQ' : Q ≤ Q') : liftBlockPartition π Q ≤ liftBlockPartition π Q' := by
  classical
  intro B hB
  obtain ⟨C, hC, rfl⟩ := Finset.mem_image.mp hB
  obtain ⟨C', hC', hCC'⟩ := hQQ' hC
  exact ⟨flattenBlock C', Finset.mem_image.mpr ⟨C', hC', rfl⟩,
    Finset.biUnion_subset_biUnion_of_subset_left id hCC'⟩

private theorem lift_quotientByCoarsening_eq {π σ : Finpartition a} (hπσ : π ≤ σ) :
    liftBlockPartition π (quotientByCoarsening π σ hπσ) = σ := by
  classical
  apply Finpartition.ext
  change (σ.parts.image (blockFiber π)).image flattenBlock = σ.parts
  rw [Finset.image_image]
  exact (Finset.image_congr (g := id) (fun B hB => flatten_blockFiber_eq hπσ hB)).trans
    Finset.image_id

private theorem quotient_liftBlockPartition_eq (π : Finpartition a) (Q : Finpartition π.parts) :
    quotientByCoarsening π (liftBlockPartition π Q) (le_liftBlockPartition π Q) = Q := by
  classical
  apply Finpartition.ext
  change (Q.parts.image flattenBlock).image (blockFiber π) = Q.parts
  rw [Finset.image_image]
  exact (Finset.image_congr (g := id) (fun C hC => blockFiber_flatten_eq π (Q.le hC))).trans
    Finset.image_id

/-- Coarsenings of `π` are equivalent to partitions of the block set of `π`. -/
def coarseningsEquivBlockPartitions (π : Finpartition a) :
    {σ : Finpartition a // π ≤ σ} ≃ Finpartition π.parts where
  toFun σ := quotientByCoarsening π σ.1 σ.2
  invFun Q := ⟨liftBlockPartition π Q, le_liftBlockPartition π Q⟩
  left_inv σ := Subtype.ext (lift_quotientByCoarsening_eq σ.2)
  right_inv Q := quotient_liftBlockPartition_eq π Q

/-- Coarsenings of a finite partition form a finite type. -/
noncomputable instance coarseningsFintype (π : Finpartition a) :
    Fintype {σ : Finpartition a // π ≤ σ} :=
  Fintype.ofEquiv (Finpartition π.parts) (coarseningsEquivBlockPartitions π).symm

/-- Passing from a coarsening of `π` to the induced partition of the block set preserves the
number of blocks. -/
theorem card_parts_coarseningsEquivBlockPartitions (π : Finpartition a)
    (σ : {σ : Finpartition a // π ≤ σ}) :
    (coarseningsEquivBlockPartitions π σ).parts.card = σ.1.parts.card := by
  classical
  change (σ.1.parts.image (blockFiber π)).card = σ.1.parts.card
  rw [Finset.card_image_iff]
  intro B hB C hC hBC
  have hflat := congrArg flattenBlock hBC
  simpa [flatten_blockFiber_eq σ.2 hB, flatten_blockFiber_eq σ.2 hC] using hflat

/-- Order-isomorphism form of `coarseningsEquivBlockPartitions`. -/
def coarseningsOrderIsoBlockPartitions (π : Finpartition a) :
    {σ : Finpartition a // π ≤ σ} ≃o Finpartition π.parts where
  toEquiv := coarseningsEquivBlockPartitions π
  map_rel_iff' := by
    intro σ τ
    constructor
    · intro h
      change quotientByCoarsening π σ.1 σ.2 ≤
        quotientByCoarsening π τ.1 τ.2 at h
      have hlift := liftBlockPartition_mono π h
      rw [lift_quotientByCoarsening_eq σ.2, lift_quotientByCoarsening_eq τ.2] at hlift
      exact hlift
    · exact quotientByCoarsening_mono σ.2 τ.2


/-- Two partitions jointly connect their support if their only common coarsening
is the indiscrete partition. This is the join-equals-top criterion without
choosing a join operation on finite partitions. -/
def JointlyConnected (π ρ : Finpartition a) : Prop :=
  ∀ σ : Finpartition a, π ≤ σ → ρ ≤ σ → σ = ⊤

/-- For a grouping with exactly two distinct blocks, joint connectivity means
that the fine partition does not refine the grouping. -/
theorem jointlyConnected_iff_not_le_of_two_parts
    (π ρ : Finpartition a) {A B : Finset α} (hAB : A ≠ B)
    (hparts : ρ.parts = {A, B}) :
    π.JointlyConnected ρ ↔ ¬ π ≤ ρ := by
  classical
  have hA : A ∈ ρ.parts := by simp [hparts]
  have hB : B ∈ ρ.parts := by simp [hparts]
  have hnt : ρ ≠ ⊤ := by
    intro h
    rw [h] at hA hB
    exact hAB ((Finset.mem_singleton.mp (parts_top_subset a hA)).trans
      (Finset.mem_singleton.mp (parts_top_subset a hB)).symm)
  constructor
  · intro h hle
    exact hnt (h ρ hle le_rfl)
  · intro h σ hπ hρ
    by_contra hn
    obtain ⟨C, hC, hAC⟩ := hρ hA
    obtain ⟨D, hD, hBD⟩ := hρ hB
    have hcover (x : α) (hx : x ∈ a) : x ∈ A ∨ x ∈ B := by
      rw [← ρ.biUnion_parts, hparts] at hx
      simpa [Finset.mem_biUnion] using hx
    have hCD : C ≠ D := by
      intro he
      have hsub : a ⊆ C := by
        intro x hx
        rcases hcover x hx with hx | hx
        · exact hAC hx
        · exact he.symm ▸ hBD hx
      exact (part_ssubset_of_ne_top σ hn hC).ne
        (Finset.Subset.antisymm (σ.le hC) hsub)
    have hCA : C ⊆ A := by
      intro x hx
      rcases hcover x (σ.le hC hx) with hxA | hxB
      · exact hxA
      · exact (hCD (σ.eq_of_mem_parts hC hD hx (hBD hxB))).elim
    have hDB : D ⊆ B := by
      intro x hx
      rcases hcover x (σ.le hD hx) with hxA | hxB
      · exact (hCD (σ.eq_of_mem_parts hC hD (hAC hxA) hx)).elim
      · exact hxB
    apply h (hπ.trans ?_)
    intro T hT
    obtain ⟨x, hx⟩ := σ.nonempty_of_mem_parts hT
    rcases hcover x (σ.le hT hx) with hxA | hxB
    · have he := σ.eq_of_mem_parts hT hC hx (hAC hxA)
      exact ⟨A, hA, he.symm ▸ hCA⟩
    · have he := σ.eq_of_mem_parts hT hD hx (hBD hxB)
      exact ⟨B, hB, he.symm ▸ hDB⟩

end Finpartition
