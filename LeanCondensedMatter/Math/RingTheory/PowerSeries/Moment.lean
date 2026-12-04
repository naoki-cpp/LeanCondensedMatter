import LeanCondensedMatter.Math.RingTheory.PowerSeries.Normalization
import LeanCondensedMatter.Math.RingTheory.PowerSeries.ExponentialGeneratingFunction
import LeanCondensedMatter.Math.Combinatorics.Cumulant.NormalizedCore

set_option linter.style.header false

/-!
# Factorial-normalized power-series moments

This module packages factorial-normalized power-series coefficients as finite-set moment data.
The moment interface is independent of set-partition inversion and applies to replica and
Möbius-inversion constructions. The triangular recurrence for the factorial-scaled formal
logarithm follows from the general coefficient multiplication and differentiation laws.
-/

namespace Combinatorics

open PowerSeries

/-- Factorial-normalized coefficients of a unit-constant power series, bundled as normalized
finite-set moment data. -/
noncomputable def powerSeriesMomentSetFunction
    {α R : Type*} [Semiring R] (Z : PowerSeries R)
    (hZ : PowerSeries.constantCoeff Z = 1) :
    NormalizedSetFunction α R where
  toFun := fun S => egfCoeff Z S.card
  map_empty := by
    simp [egfCoeff, PowerSeries.coeff_zero_eq_constantCoeff, hZ]

/-- Equality of the bundled power-series moment function with normalized finite-set moment data is
equivalent to equality of the factorial-normalized coefficients on every finite set. -/
theorem powerSeriesMomentSetFunction_eq_iff
    {α R : Type*} [Semiring R] (Z : PowerSeries R)
    (hZ : PowerSeries.constantCoeff Z = 1)
    (M : NormalizedSetFunction α R) :
    powerSeriesMomentSetFunction Z hZ = M ↔
      ∀ S : Finset α, egfCoeff Z S.card = M S := by
  constructor
  · rintro rfl S
    rfl
  · intro h
    exact NormalizedSetFunction.ext h

end Combinatorics

/-! ## Formal-log cumulant coefficients and moment recurrence -/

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
