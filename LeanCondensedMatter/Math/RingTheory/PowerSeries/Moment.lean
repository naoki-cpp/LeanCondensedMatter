import LeanCondensedMatter.Math.RingTheory.PowerSeries.Normalization
import LeanCondensedMatter.Math.RingTheory.PowerSeries.ExponentialGeneratingFunction

set_option linter.style.header false

/-!
# Factorial-normalized power-series moments

The triangular recurrence for factorial-normalized formal-log coefficients follows from the
general coefficient multiplication and differentiation laws, independently of set-partition inversion.
-/

open scoped BigOperators

namespace Combinatorics

open PowerSeries

variable {R : Type*} [CommRing R] [Algebra ℚ R]

/-- The factorial-normalized moment and formal-log coefficients satisfy the triangular
moment-cumulant recurrence. -/
theorem powerSeriesMomentCoeff_succ_recurrence {Z : PowerSeries R}
    (hZ : PowerSeries.constantCoeff Z = 1) (n : ℕ) :
    egfCoeff Z (n + 1) =
      ∑ k ∈ Finset.range (n + 1),
        (Nat.choose n k : R) * egfCoeff (PowerSeries.logOf Z) (k + 1) *
          egfCoeff Z (n - k) := by
  rw [← egfCoeff_derivative Z n, ← PowerSeries.derivative_logOf_mul hZ,
    egfCoeff_mul]
  simp only [egfCoeff_derivative]

end Combinatorics
