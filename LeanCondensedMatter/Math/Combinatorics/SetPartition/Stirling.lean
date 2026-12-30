import LeanCondensedMatter.Math.Combinatorics.SetPartition.Coarsening
import LeanCondensedMatter.Math.Combinatorics.SetPartition.DistinguishedBlock
import Mathlib.Combinatorics.Enumerative.Stirling
import Mathlib.Data.Nat.Choose.Sum

set_option linter.style.header false

/-!
# Stirling enumeration of finite set partitions

Finite partitions of a finite set with exactly `k` blocks are counted by the Stirling number of
the second kind.  The proof uses the distinguished-block decomposition and the standard Stirling
recurrence, and is independent of incidence-algebra or Möbius-inversion machinery.
See NIST DLMF §26.8(i), https://dlmf.nist.gov/26.8.i, for the counting interpretation.
-/

namespace Finpartition

variable {α : Type*} [DecidableEq α]

private theorem sum_choose_mul_stirlingSecond (n k : ℕ) :
    (∑ i ∈ Finset.range (n + 1), n.choose i * Nat.stirlingSecond i k) =
      Nat.stirlingSecond (n + 1) (k + 1) := by
  induction n generalizing k with
  | zero =>
      cases k <;> simp [Nat.stirlingSecond]
  | succ n ih =>
      cases k with
      | zero =>
          rw [Finset.sum_range_succ'
            (fun i => (n + 1).choose i * Nat.stirlingSecond i 0) (n + 1)]
          simp [Nat.stirlingSecond_one_right]
      | succ k =>
          have hsplit := Finset.sum_choose_succ_mul
            (R := ℕ) (fun i _ => Nat.stirlingSecond i (k + 1)) n
          simp only [Nat.cast_id] at hsplit
          rw [show n + 1 + 1 = n + 2 by omega, hsplit]
          simp_rw [Nat.stirlingSecond_succ_succ _ k, mul_add, Finset.sum_add_distrib,
            mul_left_comm _ (k + 1), ← Finset.mul_sum]
          rw [ih (k + 1), ih k, Nat.stirlingSecond_succ_succ (n + 1) (k + 1)]
          ring

/-- Finite partitions with exactly `k` blocks are counted by the Stirling number of the second
kind. -/
theorem card_partitions_with_card_parts_eq_stirlingSecond (s : Finset α) (k : ℕ) :
    Fintype.card {P : Finpartition s // P.parts.card = k} =
      Nat.stirlingSecond s.card k := by
  classical
  simpa [partitionProduct] using
    (sum_partitionProduct_partsCard_eq_of_recurrence
      (R := ℕ) (fun _ => 1) Nat.stirlingSecond Nat.stirlingSecond_zero
      Nat.stirlingSecond_zero_succ Nat.stirlingSecond_succ_zero
      (fun n k => by
        simp only [Nat.cast_id, mul_one]
        rw [← sum_choose_mul_stirlingSecond, ← Finset.sum_range_reflect]
        apply Finset.sum_congr rfl
        intro i hi
        have hin := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
        rw [Nat.add_sub_cancel, Nat.choose_symm hin]) s k).symm

/-- A sum of a function of the number of blocks groups by Stirling multiplicities. -/
theorem sum_partsCard_eq_stirlingSecond {R : Type*} [CommSemiring R]
    (s : Finset α) (f : ℕ → R) :
    (∑ π : Finpartition s, f π.parts.card) =
      ∑ k ∈ Finset.range (s.card + 1), (Nat.stirlingSecond s.card k : R) * f k := by
  classical
  rw [← Finset.sum_fiberwise_of_maps_to'
    (s := (Finset.univ : Finset (Finpartition s))) (t := Finset.range (s.card + 1))
    (g := fun π => π.parts.card) (fun π _ => Finset.mem_range.mpr
      (Nat.lt_succ_of_le π.card_parts_le_card)) f]
  apply Finset.sum_congr rfl
  intro k _
  calc
    _ = ∑ _ : {π : Finpartition s // π.parts.card = k}, f k :=
      Finset.sum_subtype _ (fun π : Finpartition s => by simp) (fun _ => f k)
    _ = _ := by simp [card_partitions_with_card_parts_eq_stirlingSecond, nsmul_eq_mul]

/-- Coarsenings of `π` with exactly `k` blocks are counted by the Stirling number of the second
kind on the block set of `π`. -/
theorem card_coarsenings_with_card_parts_eq_stirlingSecond {s : Finset α}
    (π : Finpartition s) (k : ℕ) :
    Fintype.card
        {σ : {σ : Finpartition s // π ≤ σ} // σ.1.parts.card = k} =
      Nat.stirlingSecond π.parts.card k := by
  classical
  let e := (coarseningsOrderIsoBlockPartitions π).toEquiv
  calc
    Fintype.card
        {σ : {σ : Finpartition s // π ≤ σ} // σ.1.parts.card = k} =
        Fintype.card {Q : Finpartition π.parts // Q.parts.card = k} := by
          apply Fintype.card_congr
          refine Equiv.subtypeEquiv e ?_
          intro σ
          change σ.1.parts.card = k ↔
            (coarseningsOrderIsoBlockPartitions π σ).parts.card = k
          rw [card_parts_coarseningsOrderIsoBlockPartitions]
    _ = Nat.stirlingSecond π.parts.card k :=
      card_partitions_with_card_parts_eq_stirlingSecond π.parts k

/-- A partition with two blocks is a coatom in the refinement order. -/
theorem isCoatom_of_card_parts_eq_two {s : Finset α} {π : Finpartition s}
    (h : π.parts.card = 2) : IsCoatom π := by
  classical
  have hne : π ≠ ⊤ := by
    intro he
    have ht := Finset.card_le_card (parts_top_subset s)
    rw [he] at h
    rw [Finset.card_singleton] at ht
    omega
  refine ⟨hne, ?_⟩
  intro σ hσ
  let T := {ρ : Finpartition s // π ≤ ρ}
  let p : T := ⟨π, le_rfl⟩
  let t : T := ⟨⊤, le_top⟩
  have hpt : p ≠ t := fun e => hne (congrArg Subtype.val e)
  have hc : Fintype.card T = 2 := by
    rw [Fintype.card_congr π.coarseningsOrderIsoBlockPartitions.toEquiv]
    have hc := sum_partsCard_eq_stirlingSecond π.parts (fun _ => (1 : ℕ))
    rw [h] at hc
    have hsum : (∑ k ∈ Finset.range (2 + 1), Nat.stirlingSecond 2 k) = 2 := by decide
    simpa [hsum] using hc
  have hu : ({p, t} : Finset T) = Finset.univ :=
    Finset.eq_of_subset_of_card_le (Finset.subset_univ _) (by simp [hc, hpt])
  have hm : (⟨σ, hσ.le⟩ : T) ∈ ({p, t} : Finset T) := by rw [hu]; exact Finset.mem_univ _
  rcases Finset.mem_insert.mp hm with e | e
  · exact (hσ.ne (congrArg Subtype.val e).symm).elim
  · exact congrArg Subtype.val (Finset.mem_singleton.mp e)

end Finpartition
