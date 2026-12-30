import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Topology.Algebra.InfiniteSum.Real

set_option linter.style.header false

/-!
# Normalization of summable real weights

Scalar normalization and its laws do not require a Hilbert basis or an operator.
Unit total mass requires a nonzero sum; nonnegativity is stated separately.
-/

noncomputable section

namespace Real

variable {ι : Type*}

/-- Normalize a real family by its total sum. -/
def normalizedWeight (a : ι → ℝ) (_ha : Summable a) (_hZ : (∑' i, a i) ≠ 0)
    (i : ι) : ℝ :=
  (∑' j, a j)⁻¹ * a i

/-- A summable family with nonzero total normalizes to unit mass. -/
theorem hasSum_normalizedWeight (a : ι → ℝ) (ha : Summable a) (hZ : (∑' i, a i) ≠ 0) :
    HasSum (normalizedWeight a ha hZ) 1 := by
  have hscaled := ha.hasSum.mul_left (∑' i, a i)⁻¹
  rw [inv_mul_cancel₀ hZ] at hscaled
  exact hscaled

/-- Weights normalized by a nonzero total are absolutely summable. -/
theorem summable_norm_normalizedWeight (a : ι → ℝ) (ha : Summable a) (hZ : (∑' i, a i) ≠ 0) :
    Summable fun i => ‖normalizedWeight a ha hZ i‖ := by
  simpa only [Real.norm_eq_abs] using (hasSum_normalizedWeight a ha hZ).summable.abs

/-- Normalization of a nonnegative family remains nonnegative. -/
theorem normalizedWeight_nonneg (a : ι → ℝ) (ha : ∀ i, 0 ≤ a i)
    (hs : Summable a) (hZ : (∑' i, a i) ≠ 0) (i : ι) :
    0 ≤ normalizedWeight a hs hZ i :=
  mul_nonneg (inv_nonneg.mpr (tsum_nonneg ha)) (ha i)

/-- Multiplying all weights by a nonzero scalar preserves normalization. -/
theorem normalizedWeight_mul_left (a : ι → ℝ) (ha : Summable a) (hZ : (∑' i, a i) ≠ 0)
    (c : ℝ) (hc : c ≠ 0) (i : ι) :
    normalizedWeight (fun j => c * a j) (ha.mul_left c)
      (by rw [tsum_mul_left]; exact mul_ne_zero hc hZ) i = normalizedWeight a ha hZ i := by
  have _hs := ha.mul_left c
  have _hne : (∑' j, c * a j) ≠ 0 := by rw [tsum_mul_left]; exact mul_ne_zero hc hZ
  unfold normalizedWeight
  rw [tsum_mul_left, mul_inv_rev, mul_assoc, ← mul_assoc c⁻¹ c, inv_mul_cancel₀ hc, one_mul]

/-- A strictly positive family with total mass and squared mass both one has exactly one index,
whose weight is one. -/
theorem exists_unique_index_of_hasSum_sq_eq_one (p : ι → ℝ)
    (hpos : ∀ i, 0 < p i) (hp : HasSum p 1)
    (hsq : HasSum (fun i => p i ^ 2) 1) :
    ∃ i, p i = 1 ∧ ∀ j, j = i := by
  classical
  have hle (i : ι) : p i ≤ 1 := le_hasSum hp i (fun j _ => (hpos j).le)
  have hone (i : ι) : p i = 1 := by
    refine (hle i).eq_or_lt.resolve_right fun hi => ?_
    exact lt_irrefl (1 : ℝ) (hasSum_lt (fun j => by nlinarith [hpos j, hle j])
      (i := i) (by nlinarith [hpos i]) hsq hp)
  have hn : Nonempty ι := not_isEmpty_iff.mp fun h => by
    simpa using hp.tsum_eq
  obtain ⟨i⟩ := hn
  refine ⟨i, hone i, fun j => ?_⟩
  by_contra hji
  have hh := hp.summable.sum_le_tsum ({j, i} : Finset ι) (fun k _ => (hpos k).le)
  rw [hp.tsum_eq] at hh
  norm_num [hji, hone] at hh

end Real
