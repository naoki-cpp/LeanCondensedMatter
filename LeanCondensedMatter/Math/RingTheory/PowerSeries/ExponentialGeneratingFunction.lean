import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.Data.Nat.Choose.Sum

set_option linter.style.header false

/-!
# Exponential generating function coefficients

Factorial-scaled formal coefficients turn multiplication into binomial convolution and
formal differentiation into the successor shift. No convergence or invertibility of factorials
is needed.
-/

open scoped BigOperators

namespace PowerSeries

/-- The factorial-scaled coefficient of a formal power series. -/
noncomputable def egfCoeff {R : Type*} [Semiring R] (f : PowerSeries R) (n : ℕ) : R :=
  (n.factorial : R) * coeff n f

theorem egfCoeff_C_mul {R : Type*} [Semiring R] (a : R) (f : PowerSeries R) (n : ℕ) :
    egfCoeff (C a * f) n = a * egfCoeff f n := by
  rw [egfCoeff, coeff_C_mul, egfCoeff, ← mul_assoc, (Nat.cast_commute _ a).eq, mul_assoc]

variable {R : Type*} [CommSemiring R]

theorem egfCoeff_derivative (f : PowerSeries R) (n : ℕ) :
    egfCoeff (derivative f) n = egfCoeff f (n + 1) := by
  rw [egfCoeff, coeff_derivative, egfCoeff, Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ]
  ac_rfl

theorem egfCoeff_mul (f g : PowerSeries R) (n : ℕ) :
    egfCoeff (f * g) n =
      ∑ k ∈ Finset.range (n + 1),
        (n.choose k : R) * egfCoeff f k * egfCoeff g (n - k) := by
  rw [egfCoeff, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k hk
  have hkn := Nat.le_of_lt_succ (Finset.mem_range.mp hk)
  rw [← Nat.choose_mul_factorial_mul_factorial hkn, Nat.cast_mul, Nat.cast_mul,
    egfCoeff, egfCoeff]
  ac_rfl

end PowerSeries
