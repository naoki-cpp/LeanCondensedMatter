import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.Ring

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

variable {R : Type*} [CommSemiring R]

theorem egfCoeff_C_mul (a : R) (f : PowerSeries R) (n : ℕ) :
    egfCoeff (C a * f) n = a * egfCoeff f n := by
  rw [egfCoeff, coeff_C_mul, egfCoeff]
  ring

theorem egfCoeff_derivative (f : PowerSeries R) (n : ℕ) :
    egfCoeff (derivative f) n = egfCoeff f (n + 1) := by
  simp only [egfCoeff, coeff_derivative, Nat.factorial_succ, Nat.cast_mul,
    Nat.cast_add, Nat.cast_one]
  ring

theorem egfCoeff_mul (f g : PowerSeries R) (n : ℕ) :
    egfCoeff (f * g) n =
      ∑ k ∈ Finset.range (n + 1),
        (n.choose k : R) * egfCoeff f k * egfCoeff g (n - k) := by
  rw [egfCoeff, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k hk
  have hkn : k ≤ n := Nat.le_of_lt_succ (Finset.mem_range.mp hk)
  have hfac : (n.factorial : R) =
      (n.choose k : R) * (k.factorial : R) * ((n - k).factorial : R) := by
    simpa only [Nat.cast_mul] using
      congrArg (fun m : ℕ => (m : R)) (Nat.choose_mul_factorial_mul_factorial hkn).symm
  rw [hfac]
  simp only [egfCoeff]
  ring

end PowerSeries
