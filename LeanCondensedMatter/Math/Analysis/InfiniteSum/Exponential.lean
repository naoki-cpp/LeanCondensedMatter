import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Topology.Algebra.InfiniteSum.Real

set_option linter.style.header false

/-!
# Exponential sums and sublevel counts

A bound on every finite subset of a sublevel set counts repeated values
without choosing an enumeration or assigning a finite count to an infinite set.
-/

namespace Real

/-- Summability above a nonnegative threshold is equivalent to exponential
sublevel bounds at every rate above it. Neither condition settles the endpoint. -/
theorem forall_summable_exp_neg_mul_iff_card_le {ι : Type*} {E : ι → ℝ} {m b : ℝ}
    (hE : ∀ i, m ≤ E i) (hb : 0 ≤ b) :
    (∀ β : ℝ, b < β → Summable fun i => exp (-β * E i)) ↔
      ∀ α : ℝ, b < α → ∃ C : ℝ, ∀ R : ℝ, ∀ s : Finset ι,
        (∀ i ∈ s, E i ≤ R) → (s.card : ℝ) ≤ C * exp (α * R) := by
  constructor
  · intro h α hα
    refine ⟨∑' i, exp (-α * E i), fun R s hs => ?_⟩
    have hα₀ := neg_nonpos.mpr (hb.trans hα.le)
    have hsum := s.card_nsmul_le_sum (fun i => exp (-α * E i)) (exp (-α * R))
      (fun i hi => exp_le_exp.mpr (mul_le_mul_of_nonpos_left (hs i hi) hα₀))
    rw [nsmul_eq_mul, neg_mul, exp_neg, ← div_eq_mul_inv] at hsum
    exact (div_le_iff₀ (exp_pos _)).mp
      (hsum.trans ((h α hα).sum_le_tsum s fun _ _ => exp_nonneg _))
  · intro h β hβ
    obtain ⟨α, ha, hlt⟩ := exists_between hβ
    obtain ⟨C, hC⟩ := h α ha
    have hC₀ : 0 ≤ C := by simpa using hC 0 ∅ (by simp)
    have hg := (summable_exp_nat_mul_iff.mpr (sub_neg.mpr hlt)).mul_left
      (C * exp (α * (m + 1) - β * m))
    let bin (i : ι) := ⌊E i - m⌋₊
    refine summable_of_sum_le (fun _ => exp_nonneg _) fun s =>
      le_trans ?_ (hg.sum_le_tsum (s.image bin) fun _ _ => by positivity)
    rw [← Finset.sum_fiberwise_of_maps_to (fun _ => Finset.mem_image_of_mem bin)]
    refine Finset.sum_le_sum fun n _ => ?_
    have bounds (i : ι) (hi : i ∈ s.filter fun j => bin j = n) :
        m + n ≤ E i ∧ E i ≤ m + n + 1 := by
      rw [← (Finset.mem_filter.mp hi).2]
      unfold bin
      constructor
      · linarith only [Nat.floor_le (sub_nonneg.mpr (hE i))]
      · linarith only [Nat.lt_floor_add_one (E i - m)]
    refine le_trans (Finset.sum_le_card_nsmul _ _ (exp (-β * (m + n))) fun i hi =>
      exp_le_exp.mpr (mul_le_mul_of_nonpos_left (bounds i hi).1
        (neg_nonpos.mpr (hb.trans hβ.le)))) ?_
    rw [nsmul_eq_mul]
    refine le_trans (mul_le_mul_of_nonneg_right
      (hC _ _ fun i hi => (bounds i hi).2) (exp_nonneg _)) ?_
    rw [mul_assoc, ← exp_add, mul_assoc, ← exp_add]
    exact le_of_eq (by ring_nf)

end Real
