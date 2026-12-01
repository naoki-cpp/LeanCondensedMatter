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
def normalizedWeight (a : ι → ℝ) (i : ι) : ℝ :=
  (∑' j, a j)⁻¹ * a i

/-- Absolute summability is preserved by normalization. -/
theorem summable_norm_normalizedWeight (a : ι → ℝ)
    (ha : Summable fun i => ‖a i‖) :
    Summable fun i => ‖normalizedWeight a i‖ := by
  have hscaled := ha.mul_left ‖(∑' j, a j)⁻¹‖
  simpa [normalizedWeight, norm_mul] using hscaled

/-- A summable real family with nonzero total normalizes to total mass one. -/
theorem hasSum_normalizedWeight (a : ι → ℝ)
    (ha : Summable a) (hZ : (∑' i, a i) ≠ 0) :
    HasSum (normalizedWeight a) 1 := by
  have hscaled := ha.hasSum.mul_left (∑' i, a i)⁻¹
  rw [inv_mul_cancel₀ hZ] at hscaled
  exact hscaled

/-- Normalization of a nonnegative family remains nonnegative. -/
theorem normalizedWeight_nonneg (a : ι → ℝ) (ha : ∀ i, 0 ≤ a i) (i : ι) :
    0 ≤ normalizedWeight a i :=
  mul_nonneg (inv_nonneg.mpr (tsum_nonneg ha)) (ha i)

/-- Multiplying all weights by the same nonzero scalar does not change their
normalized values, regardless of whether the original total is zero. -/
theorem normalizedWeight_mul_left (a : ι → ℝ) (c : ℝ) (hc : c ≠ 0) (i : ι) :
    normalizedWeight (fun j => c * a j) i = normalizedWeight a i := by
  unfold normalizedWeight
  rw [tsum_mul_left, mul_inv_rev]
  calc
    (∑' j, a j)⁻¹ * c⁻¹ * (c * a i) =
        (∑' j, a j)⁻¹ * ((c⁻¹ * c) * a i) := by ring
    _ = (∑' j, a j)⁻¹ * a i := by rw [inv_mul_cancel₀ hc, one_mul]


/-- Each nonnegative weight is bounded above by the sum of the family. -/
theorem weight_le_of_hasSum {p : ι → ℝ} {s : ℝ}
    (hp : HasSum p s) (hn : ∀ i, 0 ≤ p i) (i : ι) : p i ≤ s := by
  simpa only [hp.tsum_eq] using hp.summable.le_tsum i (fun j _ => hn j)

/-- A strictly positive family with total mass and squared mass both one has exactly one index,
whose weight is one. -/
theorem exists_unique_index_of_hasSum_sq_eq_one (p : ι → ℝ)
    (hpos : ∀ i, 0 < p i) (hp : HasSum p 1)
    (hsq : HasSum (fun i => p i ^ 2) 1) :
    ∃ i, p i = 1 ∧ ∀ j, j = i := by
  classical
  have hle (i : ι) : p i ≤ 1 := weight_le_of_hasSum hp (fun j => (hpos j).le) i
  have hgap : HasSum (fun i => p i - p i ^ 2) 0 := by
    simpa using hp.sub hsq
  have hgap_nonneg (i : ι) : 0 ≤ p i - p i ^ 2 := by
    nlinarith [hpos i, hle i]
  have hone (i : ι) : p i = 1 := by
    have hi := hgap.summable.le_tsum i (fun j _ => hgap_nonneg j)
    rw [hgap.tsum_eq] at hi
    nlinarith [hpos i, hgap_nonneg i]
  have hn : Nonempty ι := by
    by_contra h
    letI : IsEmpty ι := ⟨fun i => h ⟨i⟩⟩
    have hh := hp.tsum_eq
    simp at hh
  let i := Classical.choice hn
  refine ⟨i, hone i, fun j => ?_⟩
  by_contra hji
  have hh := hp.summable.sum_le_tsum ({j, i} : Finset ι) (fun k _ => (hpos k).le)
  rw [hp.tsum_eq] at hh
  norm_num [hji, hone] at hh

end Real
