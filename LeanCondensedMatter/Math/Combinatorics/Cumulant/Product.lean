import LeanCondensedMatter.Math.Combinatorics.Cumulant.Inversion
import LeanCondensedMatter.Math.Combinatorics.SetPartition.Coarsening
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Finset.Grade

set_option linter.style.header false

/-!
# Product cumulants and joint connectedness

In the Leonov–Shiryaev product-cumulant formula an elementary partition is
retained only when its join with the grouping partition is top. Here the
criterion is stated as the absence of a proper common coarsening. This does
not require a second finite partition type. The same Möbius cancellation
works with signed weights once their refinement sums have been proved to
factor into the grouped moments.
-/

namespace Finpartition

open IncidenceAlgebra

variable {α R : Type*} [DecidableEq α] [CommRing R] {S : Finset α}

/-- The elementary partition is connected after grouping by `ρ`: its only
common coarsening with `ρ` is the one-block partition (the join is top). -/
def IsConnectedOver (π ρ : Finpartition S) : Prop :=
  ∀ σ : Finpartition S, π ≤ σ → ρ ≤ σ → σ = ⊤

private noncomputable def commonCoarsening (π ρ : Finpartition S) : Finpartition S := by
  classical
  exact (Finset.univ.filter fun σ => π ≤ σ ∧ ρ ≤ σ).inf id

private theorem le_commonCoarsening (π ρ : Finpartition S) :
    π ≤ commonCoarsening π ρ ∧ ρ ≤ commonCoarsening π ρ := by
  classical
  unfold commonCoarsening
  exact ⟨Finset.le_inf fun σ h => (Finset.mem_filter.mp h).2.1,
    Finset.le_inf fun σ h => (Finset.mem_filter.mp h).2.2⟩

private theorem commonCoarsening_le {π ρ σ : Finpartition S} (hp : π ≤ σ) (hr : ρ ≤ σ) :
    commonCoarsening π ρ ≤ σ := by
  classical
  unfold commonCoarsening
  exact Finset.inf_le (f := id) (Finset.mem_filter.mpr ⟨Finset.mem_univ σ, hp, hr⟩)

private theorem commonCoarsening_eq_top_iff (π ρ : Finpartition S) :
    commonCoarsening π ρ = ⊤ ↔ π.IsConnectedOver ρ := by
  constructor
  · intro hj σ hp hr
    exact top_le_iff.mp (hj ▸ commonCoarsening_le hp hr)
  · intro h
    exact h _ (le_commonCoarsening π ρ).1 (le_commonCoarsening π ρ).2

open Classical in
/-- Given the grouped refinement-factorization identity, ordinary Möbius inversion on the
set of groups keeps exactly the elementary partitions connected after grouping. This
form can also be applied to signed elementary weights; it does not supply the physical
factorization hypothesis for those weights. -/
theorem cumulantFromMoment_eq_sum_connectedOver
    (ρ : Finpartition S) (hS : S ≠ ∅) (m : Finset (Finset α) → R)
    (w : Finpartition S → R)
    (hfactor : ∀ q : Finpartition ρ.parts,
      (∑ π ∈ Finset.Iic (ρ.coarseningsOrderIsoBlockPartitions.symm q).val, w π) =
        partitionProduct m q) :
    cumulantFromMoment m ρ.parts =
      ∑ π : Finpartition S, if π.IsConnectedOver ρ then w π else 0 := by
  classical
  let iso := ρ.coarseningsOrderIsoBlockPartitions
  let push (π : Finpartition S) := iso ⟨commonCoarsening π ρ, (le_commonCoarsening π ρ).2⟩
  let f (q : Finpartition ρ.parts) := ∑ π ∈ Finset.univ.filter (fun π => push π = q), w π
  have hpush (π : Finpartition S) (q : Finpartition ρ.parts) :
      push π ≤ q ↔ π ≤ (iso.symm q).val := by
    rw [← iso.le_symm_apply]
    change commonCoarsening π ρ ≤ (iso.symm q).val ↔ _
    exact ⟨(le_commonCoarsening π ρ).1.trans, fun h => commonCoarsening_le h (iso.symm q).property⟩
  have hg (q : Finpartition ρ.parts) :
      partitionProduct m q = ∑ r ∈ Finset.Iic q, f r := by
    rw [← hfactor q]
    change _ = ∑ r ∈ Finset.Iic q, ∑ π ∈ Finset.univ.filter (fun π => push π = r), w π
    rw [Finset.sum_fiberwise_eq_sum_filter]
    congr 1
    ext π
    simp [hpush, iso]
  have htop (π : Finpartition S) : push π = ⊤ ↔ π.IsConnectedOver ρ := by
    have ht : iso ⟨⊤, le_top⟩ = ⊤ := by
      apply top_le_iff.mp
      obtain ⟨q, hq⟩ := iso.surjective (⊤ : Finpartition ρ.parts)
      rw [← hq]
      exact iso.monotone (show q.val ≤ (⊤ : Finpartition S) from le_top)
    rw [← ht, show push π = iso ⟨commonCoarsening π ρ, (le_commonCoarsening π ρ).2⟩ from rfl,
      iso.injective.eq_iff, Subtype.ext_iff, commonCoarsening_eq_top_iff]
  have hρ : ρ.parts ≠ ∅ := fun h => hS (ρ.parts_eq_empty_iff.mp h)
  have hinv := moebius_inversion_bot f (partitionProduct m) hg (⊤ : Finpartition ρ.parts)
  rw [Finset.Iic_top] at hinv
  rw [cumulantFromMoment, ite_eq_right hρ, weightedPartitionSum, ← hinv]
  change (∑ π ∈ Finset.univ.filter (fun π => push π = ⊤), w π) = _
  rw [Finset.sum_filter]
  exact Finset.sum_congr rfl fun π _ => by simp only [htop]

/-- Rescaling each elementary slot rescales the ordinary cumulant of the
grouped moments by the product on the whole support. Each Möbius term uses
each slot exactly once, even though its partition is a partition of groups. -/
theorem cumulantFromMoment_grouped_mul_elementWeights
    (ρ : Finpartition S) (a : α → R) (m : Finset α → R) :
    cumulantFromMoment (fun C => (∏ x ∈ C.sup id, a x) * m (C.sup id)) ρ.parts =
      (∏ x ∈ S, a x) * cumulantFromMoment (fun C => m (C.sup id)) ρ.parts := by
  classical
  by_cases h : ρ.parts = ∅
  · simp [h]
  simp only [cumulantFromMoment, h, ite_false, weightedPartitionSum, partitionProduct,
    Finset.prod_mul_distrib, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro q _
  rw [← ρ.prod_parts_coarseningsOrderIsoBlockPartitions_symm q (fun B => ∏ x ∈ B, a x),
    prod_prod_parts]
  ac_rfl

open Classical in
/-- The classical Leonov–Shiryaev formula: the cumulant of groups of elementary
variables is the sum of elementary cumulant products connected after grouping. -/
theorem cumulantFromMoment_product_eq_sum_connectedOver
    (ρ : Finpartition S) (hS : S ≠ ∅) (κ : Finset α → R) :
    cumulantFromMoment (fun B => momentFromCumulant κ (B.sup id)) ρ.parts =
      ∑ π : Finpartition S, if π.IsConnectedOver ρ then partitionProduct κ π else 0 := by
  classical
  apply cumulantFromMoment_eq_sum_connectedOver ρ hS
  intro q
  rw [sum_Iic_partitionProduct_eq]
  exact ρ.prod_parts_coarseningsOrderIsoBlockPartitions_symm q (momentFromCumulant κ)


/-- A common coarsening of a two-block partition is either unchanged or top. -/
theorem eq_or_eq_top_of_le_of_parts_pair {ρ σ : Finpartition S} {A B : Finset α}
    (hparts : ρ.parts = {A, B}) (h : ρ ≤ σ) : σ = ρ ∨ σ = ⊤ := by
  classical
  have hA : A ∈ ρ.parts := by rw [hparts]; simp
  have hB : B ∈ ρ.parts := by rw [hparts]; simp
  obtain ⟨U, hU, hAU⟩ := h hA
  obtain ⟨V, hV, hBV⟩ := h hB
  have hcover : S = A ∪ B := by
    rw [← ρ.sup_parts, hparts, Finset.sup_insert, Finset.sup_singleton]
    rfl
  by_cases huv : U = V
  · right
    apply top_unique
    intro C hC
    have hCS := Finset.mem_singleton.mp ((parts_top_subset S) hC)
    refine ⟨U, hU, ?_⟩
    subst V
    rw [hCS, hcover]
    exact Finset.union_subset hAU hBV
  · left
    have hUA : U ≤ A := by
      intro x hx
      have hs : x ∈ A ∪ B := hcover ▸ σ.le hU hx
      exact (Finset.mem_union.mp hs).resolve_right fun hb =>
        huv (σ.eq_of_mem_parts hU hV hx (hBV hb))
    have hVB : V ≤ B := by
      intro x hx
      have hs : x ∈ A ∪ B := hcover ▸ σ.le hV hx
      exact (Finset.mem_union.mp hs).resolve_left fun ha =>
        huv (σ.eq_of_mem_parts hU hV (hAU ha) hx)
    apply le_antisymm ?_ h
    intro W hW
    obtain ⟨x, hx⟩ := σ.nonempty_of_mem_parts hW
    have hs : x ∈ A ∪ B := hcover ▸ σ.le hW hx
    rcases Finset.mem_union.mp hs with ha | hb
    · exact ⟨A, hA, (σ.eq_of_mem_parts hW hU hx (hAU ha)).le.trans hUA⟩
    · exact ⟨B, hB, (σ.eq_of_mem_parts hW hV hx (hBV hb)).le.trans hVB⟩

/-- The ordinary cumulant on two distinct arguments is their covariance. -/
theorem cumulantFromMoment_pair (m : Finset α → R) {a b : α} (hab : a ≠ b) :
    cumulantFromMoment m {a, b} = m {a, b} - m {a} * m {b} := by
  classical
  have hsingle (x : α) : cumulantFromMoment m {x} = m {x} := by
    letI : Unique (Finpartition ({x} : Finset α)) :=
      (Finset.isAtom_singleton x).uniqueFinpartition (P := (⊤ : Finpartition ({x} : Finset α)))
    have h := momentFromCumulant_cumulantFromMoment m (S := {x}) (by simp)
    rw [momentFromCumulant_eq_sum, Fintype.sum_unique,
      Subsingleton.elim (default : Finpartition ({x} : Finset α)) ⊤,
      partitionProduct_top (S := {x}) (by simp)] at h
    exact h
  have hparts : (⊥ : Finpartition ({a, b} : Finset α)).parts = {{a}, {b}} := by
    simp
  have hne : (⊥ : Finpartition ({a, b} : Finset α)) ≠ ⊤ := by
    intro h
    have ha : ({a} : Finset α) ∈ (⊤ : Finpartition ({a, b} : Finset α)).parts := by
      rw [← h, hparts]
      simp
    have he := Finset.mem_singleton.mp ((parts_top_subset _) ha)
    have hb : b ∈ ({a} : Finset α) := by rw [he]; simp
    exact hab (Finset.mem_singleton.mp hb).symm
  have huniv : (Finset.univ : Finset (Finpartition ({a, b} : Finset α))) = {⊥, ⊤} := by
    ext π
    simp only [Finset.mem_univ, true_iff, Finset.mem_insert, Finset.mem_singleton]
    exact eq_or_eq_top_of_le_of_parts_pair hparts bot_le
  have h := momentFromCumulant_cumulantFromMoment m (S := {a, b}) (by simp)
  rw [momentFromCumulant_eq_sum, huniv,
    Finset.sum_insert (show (⊥ : Finpartition ({a, b} : Finset α)) ∉ {⊤} by simp [hne]),
    Finset.sum_singleton, partitionProduct_top (S := {a, b}) (by simp), partitionProduct, hparts,
    Finset.prod_insert (show ({a} : Finset α) ∉ ({{b}} : Finset (Finset α)) by simp [hab]),
    Finset.prod_singleton] at h
  simp only [hsingle] at h
  rw [← h, add_sub_cancel_left]

end Finpartition
