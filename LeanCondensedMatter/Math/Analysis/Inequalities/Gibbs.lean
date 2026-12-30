import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

set_option linter.style.header false

/-!
# Scalar and summable-family Gibbs inequalities

Entropy comparison for normalized nonnegative real families, with explicit summability,
positive comparison weights, logarithmic energy bounds, and their equality conditions.
-/

namespace Real

/-- From `exp(-u) ≤ q`, obtain `-log q ≤ u`. -/
theorem neg_log_le_of_exp_le {u q : ℝ} (hq : Real.exp (-u) ≤ q) : -Real.log q ≤ u := by
  have hlog := Real.log_le_log (Real.exp_pos _) hq
  rw [Real.log_exp] at hlog
  linarith

private theorem gibbs_scalar_lt_of_ne {x y : ℝ} (hx : 0 ≤ x) (hy : 0 < y) (hne : x ≠ y) :
    Real.negMulLog x + x - y < -x * Real.log y := by
  rcases hx.eq_or_lt with rfl | hx
  · simpa using hy
  have hlog := Real.log_lt_sub_one_of_pos (div_pos hy hx)
    (mt (div_eq_one_iff_eq hx.ne').mp (Ne.symm hne))
  rw [Real.log_div hy.ne' hx.ne'] at hlog
  have hmul := mul_lt_mul_of_pos_left hlog hx
  rw [mul_sub x (y / x), mul_div_cancel₀ _ hx.ne'] at hmul
  unfold Real.negMulLog
  linarith

/-- Gibbs' scalar inequality. -/
theorem gibbs_scalar_ineq (x y : ℝ) (hx : 0 ≤ x) (hy : 0 < y) :
    Real.negMulLog x + x - y ≤ -x * Real.log y := by
  rcases eq_or_ne x y with rfl | hne
  · simp [Real.negMulLog]
  exact (gibbs_scalar_lt_of_ne hx hy hne).le

/-- Equality in Gibbs' scalar inequality holds exactly on the diagonal `x = y`. -/
theorem gibbs_scalar_ineq_eq_iff (x y : ℝ) (hx : 0 ≤ x) (hy : 0 < y) :
    Real.negMulLog x + x - y = -x * Real.log y ↔ x = y := by
  constructor
  · exact fun heq ↦ Classical.byContradiction fun hne ↦ (gibbs_scalar_lt_of_ne hx hy hne).ne heq
  · rintro rfl
    simp [Real.negMulLog]

private theorem gibbsComparison_deficit {p q Z u : ℝ} (hq : 0 < q) (hZ : 0 < Z) :
    p * u + p * Real.log Z - p + q / Z - Real.negMulLog p =
      (-p * Real.log (q / Z) - (Real.negMulLog p + p - q / Z)) +
        p * (u - -Real.log q) := by
  rw [Real.log_div hq.ne' hZ.ne']
  ring

/-- Combine `gibbs_scalar_ineq` with a bound on `-log q`. -/
theorem negMulLog_le_of_neg_log_le {p q Z u : ℝ} (hp : 0 ≤ p) (hq : 0 < q) (hZ : 0 < Z)
    (hlog : -Real.log q ≤ u) :
    Real.negMulLog p ≤ p * u + p * Real.log Z - p + q / Z := by
  apply sub_nonneg.mp
  rw [gibbsComparison_deficit hq hZ]
  exact add_nonneg (sub_nonneg.mpr (gibbs_scalar_ineq _ _ hp (div_pos hq hZ)))
    (mul_nonneg hp (sub_nonneg.mpr hlog))

/-- Equality in the scalar Gibbs comparison forces the normalized comparison weight and
logarithmic bound to be attained, including when the probability is only assumed nonnegative. -/
theorem negMulLog_eq_iff_of_neg_log_le {p q Z u : ℝ}
    (hp : 0 ≤ p) (hq : 0 < q) (hZ : 0 < Z) (hlog : -Real.log q ≤ u) :
    Real.negMulLog p = p * u + p * Real.log Z - p + q / Z ↔
      p = q / Z ∧ -Real.log q = u := by
  have hqZ := div_pos hq hZ
  rw [eq_comm (a := Real.negMulLog p), ← sub_eq_zero, gibbsComparison_deficit hq hZ,
    add_eq_zero_iff_of_nonneg (sub_nonneg.mpr (gibbs_scalar_ineq _ _ hp hqZ))
      (mul_nonneg hp (sub_nonneg.mpr hlog)),
    sub_eq_zero, eq_comm (a := -p * Real.log (q / Z)), gibbs_scalar_ineq_eq_iff _ _ hp hqZ]
  refine and_congr_right fun hpq => ?_
  rw [mul_eq_zero, or_iff_right (hpq.trans_ne hqZ.ne'), sub_eq_zero]
  exact eq_comm

private theorem hasSum_gibbsComparison
    {ι : Type*} (p q energy : ι → ℝ) (β Z : ℝ) (_hZ : 0 < Z)
    (hp : HasSum p 1) (henergy : Summable fun i => p i * energy i) (hq : Summable q) :
    HasSum (fun i => β * (p i * energy i) + p i * Real.log Z - p i + q i / Z)
      (β * (∑' i, p i * energy i) + Real.log Z - 1 + ∑' i, q i / Z) := by
  simpa only [one_mul, tsum_div_const] using
    (((henergy.hasSum.mul_left β).add (hp.mul_right (Real.log Z))).sub hp).add
      (hq.hasSum.div_const Z)

/-- Countable Gibbs entropy bound for a normalized nonnegative family. The comparison weights need
only have total mass at most `Z`; the logarithmic estimate supplies the energy term. -/
theorem summable_negMulLog_and_tsum_le_gibbs
    {ι : Type*} (p q energy : ι → ℝ) (β Z : ℝ)
    (hp_nonneg : ∀ i, 0 ≤ p i)
    (hp_hasSum : HasSum p 1)
    (henergy : Summable fun i => p i * energy i)
    (hq_summable : Summable q)
    (hq_tsum_le : ∑' i, q i ≤ Z)
    (hq_pos : ∀ i, 0 < q i)
    (hZ : 0 < Z)
    (hlog : ∀ i, -Real.log (q i) ≤ β * energy i) :
    Summable (fun i => Real.negMulLog (p i)) ∧
      ∑' i, Real.negMulLog (p i) ≤
        β * (∑' i, p i * energy i) + Real.log Z := by
  have hB := hasSum_gibbsComparison p q energy β Z hZ hp_hasSum henergy hq_summable
  have hbound (i : ι) : Real.negMulLog (p i) ≤
      β * (p i * energy i) + p i * Real.log Z - p i + q i / Z := by
    simpa only [mul_left_comm (p i) β (energy i)] using
      negMulLog_le_of_neg_log_le (hp_nonneg i) (hq_pos i) hZ (hlog i)
  have hp_le_one : ∀ i, p i ≤ 1 := by
    intro i
    simpa only [hp_hasSum.tsum_eq] using
      hp_hasSum.summable.le_tsum i (fun j _ => hp_nonneg j)
  have hnegMulLog_nonneg : ∀ i, 0 ≤ Real.negMulLog (p i) :=
    fun i => Real.negMulLog_nonneg (hp_nonneg i) (hp_le_one i)
  have hnegMulLog_summable : Summable (fun i => Real.negMulLog (p i)) :=
    Summable.of_nonneg_of_le hnegMulLog_nonneg hbound hB.summable
  have hsum_le := hnegMulLog_summable.tsum_mono hB.summable hbound
  have hqZsum_le : ∑' i, q i / Z ≤ 1 := by
    rw [tsum_div_const]
    exact (div_le_one₀ hZ).2 hq_tsum_le
  refine ⟨hnegMulLog_summable, ?_⟩
  rw [hB.tsum_eq] at hsum_le
  linarith

/-- Equality in the countable Gibbs entropy bound holds exactly when the comparison mass,
normalized weights, and logarithmic energy bounds are all saturated. Zero probabilities are allowed
in the hypotheses; equality forces them to coincide with the positive normalized weights. -/
theorem tsum_negMulLog_eq_gibbs_iff
    {ι : Type*} (p q energy : ι → ℝ) (β Z : ℝ)
    (hp_nonneg : ∀ i, 0 ≤ p i) (hp_hasSum : HasSum p 1)
    (henergy : Summable fun i => p i * energy i)
    (hq_summable : Summable q) (hq_tsum_le : ∑' i, q i ≤ Z)
    (hq_pos : ∀ i, 0 < q i) (hZ : 0 < Z)
    (hlog : ∀ i, -Real.log (q i) ≤ β * energy i) :
    (∑' i, Real.negMulLog (p i)) = β * (∑' i, p i * energy i) + Real.log Z ↔
      (∑' i, q i) = Z ∧ ∀ i, p i = q i / Z ∧ -Real.log (q i) = β * energy i := by
  have hB := hasSum_gibbsComparison p q energy β Z hZ hp_hasSum henergy hq_summable
  obtain ⟨hentropy, _⟩ := summable_negMulLog_and_tsum_le_gibbs
    p q energy β Z hp_nonneg hp_hasSum henergy hq_summable hq_tsum_le hq_pos hZ hlog
  have hbound (i : ι) : Real.negMulLog (p i) ≤
      β * (p i * energy i) + p i * Real.log Z - p i + q i / Z := by
    simpa only [mul_left_comm (p i) β (energy i)] using
      negMulLog_le_of_neg_log_le (hp_nonneg i) (hq_pos i) hZ (hlog i)
  have hmass : (∑' i, q i / Z) = 1 ↔ (∑' i, q i) = Z := by
    rw [tsum_div_const, div_eq_one_iff_eq hZ.ne']
  constructor
  · intro heq
    have hsum_le := hentropy.tsum_le_tsum hbound hB.summable
    rw [heq, hB.tsum_eq] at hsum_le
    have hqZsum : (∑' i, q i / Z) = 1 :=
      le_antisymm (by
        rw [tsum_div_const]
        exact (div_le_one₀ hZ).2 hq_tsum_le) (by linarith)
    have hsum_eq : (∑' i, Real.negMulLog (p i)) =
        ∑' i, (β * (p i * energy i) + p i * Real.log Z - p i + q i / Z) := by
      rw [heq, hB.tsum_eq, hqZsum]
      ring
    have hterm (i : ι) :
        Real.negMulLog (p i) =
          β * (p i * energy i) + p i * Real.log Z - p i + q i / Z := by
      apply le_antisymm (hbound i)
      by_contra hnot
      exact (ne_of_lt (Summable.tsum_lt_tsum hbound
        (lt_of_not_ge hnot) hentropy hB.summable)) hsum_eq
    refine ⟨hmass.mp hqZsum, fun i => ?_⟩
    apply (negMulLog_eq_iff_of_neg_log_le (hp_nonneg i) (hq_pos i) hZ (hlog i)).mp
    calc
      Real.negMulLog (p i) =
          β * (p i * energy i) + p i * Real.log Z - p i + q i / Z := hterm i
      _ = p i * (β * energy i) + p i * Real.log Z - p i + q i / Z := by ring
  · rintro ⟨hqsum, hterm⟩
    have hqZsum := hmass.mpr hqsum
    calc
      (∑' i, Real.negMulLog (p i)) =
          ∑' i, (β * (p i * energy i) + p i * Real.log Z - p i + q i / Z) := by
        apply tsum_congr
        intro i
        have hi := (negMulLog_eq_iff_of_neg_log_le
          (hp_nonneg i) (hq_pos i) hZ (hlog i)).mpr (hterm i)
        nlinarith [hi]
      _ = β * (∑' i, p i * energy i) + Real.log Z := by
        rw [hB.tsum_eq, hqZsum]
        ring

end Real
