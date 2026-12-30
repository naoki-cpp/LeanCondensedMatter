import LeanCondensedMatter.Math.Combinatorics.Permutation.AssignmentCycleTrace
import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Data.Rat.Cast.Lemmas
import Mathlib.RingTheory.PowerSeries.Log

set_option linter.style.header false

/-!
# Formal trace-log interpretation of connected permutation cycles

Over any field of characteristic zero, the connected-cycle series packages the EGF-normalized assignment-summed single-cycle
contributions and identifies them with scalar matrix power traces. No power series over the
noncommutative matrix algebra is constructed. Mathlib's scalar `PowerSeries.log` and `PowerSeries.rescale` remain
the sole logarithm and scalar-substitution implementations. The rescaled scalar logarithm is then
paired coefficientwise with the matrix power trace `tr(K^m)`.

The resulting scalar series is the coefficientwise meaning of `tr log(1 - ζ t K)`. The canonical
identity is division-free: multiplying the connected-cycle series by `ζ` gives the negative
trace-log series for every exchange weight, including `ζ = 0`. Division by `ζ` appears only in
nonzero-weight specializations.
-/

namespace Combinatorics

variable {ι R : Type*} [Fintype ι] [Field R] [CharZero R]

/-- The formal connected-cycle series associated with exchange weight `ζ` and finite kernel `K`.

Its constant coefficient is zero. At positive order `m`, its coefficient is the EGF-normalized
assignment-summed one-cycle contribution. -/
noncomputable def permutationConnectedCycleSeries
    (ζ : R) (K : Matrix ι ι R) : PowerSeries R :=
  PowerSeries.mk fun m =>
    if m = 0 then 0
    else
      have hfac : (Nat.factorial m : R) ≠ 0 := by
        exact_mod_cast Nat.factorial_ne_zero m
      (∑ x : Fin m → ι,
        singleCycleContribution ζ (fun a b : Fin m => K (x a) (x b)) Finset.univ) /
          (Units.mk0 (Nat.factorial m : R) hfac).val

@[simp]
theorem constantCoeff_permutationConnectedCycleSeries
    (ζ : R) (K : Matrix ι ι R) :
    PowerSeries.constantCoeff (permutationConnectedCycleSeries ζ K) = 0 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff]
  simp [permutationConnectedCycleSeries]

private theorem cast_order_ne_zero {m : ℕ} (hm : 0 < m) : (m : R) ≠ 0 :=
  Nat.cast_ne_zero.mpr hm.ne'

/-- Positive coefficients of the formal connected-cycle series are the universal cyclic trace
coefficients `ζ^(m-1) tr(K^m) / m`. -/
theorem coeff_permutationConnectedCycleSeries_of_pos
    [DecidableEq ι] (ζ : R) (K : Matrix ι ι R) (m : ℕ) (hm : 0 < m) :
    PowerSeries.coeff m (permutationConnectedCycleSeries ζ K) =
      ζ ^ (m - 1) * Matrix.trace (K ^ m) / (m : R) := by
  rw [permutationConnectedCycleSeries, PowerSeries.coeff_mk]
  rw [ite_eq_right (Nat.ne_of_gt hm)]
  rw [sum_singleCycleContribution_assignments_eq_factorial_mul_trace ζ K m hm]
  simp only [Units.val_mk0]
  apply (div_eq_div_iff (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m))
    (cast_order_ne_zero hm)).2
  rw [← Nat.mul_factorial_pred (Nat.ne_of_gt hm)]
  push_cast
  ring


variable [DecidableEq ι]

/-- The formal scalar series representing `tr log(1 - ζ t K)` through matrix power traces.

`PowerSeries.rescale (-ζ)` is Mathlib's substitution `f(X) ↦ f(-ζ X)`, so this definition uses
Mathlib's `log(1 + X)` directly rather than reimplementing logarithm coefficients. -/
noncomputable def formalTraceLogOneSubSeries
    (ζ : R) (K : Matrix ι ι R) : PowerSeries R :=
  PowerSeries.mk fun m =>
    PowerSeries.coeff m (PowerSeries.rescale (-ζ) (PowerSeries.log R)) * Matrix.trace (K ^ m)

@[simp]
theorem coeff_formalTraceLogOneSubSeries
    (ζ : R) (K : Matrix ι ι R) (m : ℕ) :
    PowerSeries.coeff m (formalTraceLogOneSubSeries ζ K) =
      (-ζ) ^ m * PowerSeries.coeff m (PowerSeries.log R) * Matrix.trace (K ^ m) := by
  rw [formalTraceLogOneSubSeries, PowerSeries.coeff_mk, PowerSeries.coeff_rescale]

@[simp]
theorem constantCoeff_formalTraceLogOneSubSeries
    (ζ : R) (K : Matrix ι ι R) :
    PowerSeries.constantCoeff (formalTraceLogOneSubSeries ζ K) = 0 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff, coeff_formalTraceLogOneSubSeries,
    PowerSeries.coeff_zero_eq_constantCoeff, PowerSeries.constantCoeff_log, mul_zero, zero_mul]

/-- Division-free formal trace-log identity for arbitrary exchange weight.

Multiplying the connected-cycle series by `ζ` gives the negative coefficientwise trace-log
series, including at the `ζ = 0` boundary. -/
theorem smul_permutationConnectedCycleSeries_eq_neg_traceLog
    (ζ : R) (K : Matrix ι ι R) :
    ζ • permutationConnectedCycleSeries ζ K =
      -formalTraceLogOneSubSeries ζ K := by
  ext m
  rw [PowerSeries.coeff_smul, map_neg]
  change ζ * PowerSeries.coeff m (permutationConnectedCycleSeries ζ K) =
    -PowerSeries.coeff m (formalTraceLogOneSubSeries ζ K)
  cases m with
  | zero =>
    simp only [PowerSeries.coeff_zero_eq_constantCoeff, constantCoeff_permutationConnectedCycleSeries,
      constantCoeff_formalTraceLogOneSubSeries, mul_zero, neg_zero]
  | succ n =>
    rw [coeff_permutationConnectedCycleSeries_of_pos ζ K _ (Nat.succ_pos n),
      coeff_formalTraceLogOneSubSeries, PowerSeries.coeff_log,
      ite_eq_right (Nat.succ_ne_zero n)]
    change _ = -((-ζ) ^ (n + 1) *
      (((-1 : ℚ) ^ ((n + 1) + 1) / ((n + 1 : ℕ) : ℚ) : ℚ) : R) * Matrix.trace (K ^ (n + 1)))
    rw [Rat.cast_div, Rat.cast_pow, Rat.cast_neg, Rat.cast_one, Rat.cast_natCast,
      ← mul_div_assoc ((-ζ) ^ (n + 1)), pow_succ (-1 : R),
      ← mul_assoc ((-ζ) ^ (n + 1)), ← mul_pow]
    simp only [neg_mul_neg, mul_one, Nat.succ_sub_one, pow_succ]
    ring

/-- For a diagonal kernel and nonzero exchange weight, the connected-cycle series is the scaled sum
of the modewise formal logarithms `log(1 - ζ wᵢ t)`. -/
theorem permutationConnectedCycleSeries_diagonal_eq_neg_inv_smul_sum_log
    (ζ : R) (w : ι → R) (hζ : ζ ≠ 0) :
    permutationConnectedCycleSeries ζ (Matrix.diagonal w) =
      (-ζ⁻¹) • ∑ i : ι, PowerSeries.rescale (-ζ * w i) (PowerSeries.log R) := by
  have htrace :
      formalTraceLogOneSubSeries ζ (Matrix.diagonal w) =
        ∑ i : ι, PowerSeries.rescale (-ζ * w i) (PowerSeries.log R) := by
    ext m
    rw [coeff_formalTraceLogOneSubSeries, Matrix.diagonal_pow, Matrix.trace_diagonal]
    simp only [Pi.pow_apply, map_sum, PowerSeries.coeff_rescale]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [mul_pow]
    ring
  rw [neg_smul, ← smul_neg, eq_inv_smul_iff₀ hζ,
    smul_permutationConnectedCycleSeries_eq_neg_traceLog, htrace]

end Combinatorics
