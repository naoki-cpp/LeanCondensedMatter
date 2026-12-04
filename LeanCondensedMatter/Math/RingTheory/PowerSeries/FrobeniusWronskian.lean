import LeanCondensedMatter.Math.RingTheory.Derivation.FrobeniusWronskian
import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.Algebra.Module.Rat
import Mathlib.Tactic.Ring

set_option linter.style.header false

/-!
# Formal Frobenius Wronskian conservation

For two formal power series A and B over a commutative rational algebra satisfying

  (X A')' = A,
  (X B')' = B + A',

the polynomial first integral

  A² + 2X(A'B - AB')

is constant and equal to A(0)², independently of B(0). In particular, it is 1 when A(0) = 1.
The conserved expression is supplied by the general derivation theorem; the formal derivative
and constant coefficient determine its constant value.

Special-function applications, including Bessel J/Y coefficient sequences,
belong in their respective consumer modules.
-/

namespace FrobeniusWronskian

noncomputable section

open scoped PowerSeries

variable {R : Type*} [CommRing R]

/-- Coefficients of the formal Frobenius differential operator. -/
theorem coeff_derivative_X_mul_derivative (A : R⟦X⟧) (n : ℕ) :
    PowerSeries.coeff n (PowerSeries.derivative
      (PowerSeries.X * PowerSeries.derivative A)) =
        ((n + 1 : ℕ) : R) ^ 2 * PowerSeries.coeff (n + 1) A := by
  rw [PowerSeries.coeff_derivative, PowerSeries.coeff_succ_X_mul,
    PowerSeries.coeff_derivative]
  simp only [Nat.cast_add, Nat.cast_one]
  ring

/-- The first integral of the formal equations equals the square of the initial constant
coefficient. Here the kernel of the formal derivative consists of constant series. -/
theorem invariant_eq_C_square [Algebra ℚ R]
    (A B : R⟦X⟧)
    (hA : PowerSeries.derivative (PowerSeries.X * PowerSeries.derivative A) = A)
    (hB : PowerSeries.derivative (PowerSeries.X * PowerSeries.derivative B) =
        B + PowerSeries.derivative A) :
    invariant PowerSeries.derivative PowerSeries.X A B =
      PowerSeries.C ((PowerSeries.constantCoeff A) ^ 2) := by
  have hderiv := derivation_invariant_eq_zero PowerSeries.derivative PowerSeries.X A B hA hB
  have hconst :
      PowerSeries.constantCoeff (invariant PowerSeries.derivative PowerSeries.X A B) =
        PowerSeries.constantCoeff (PowerSeries.C ((PowerSeries.constantCoeff A) ^ 2)) := by
    simp [invariant, PowerSeries.constantCoeff_X, pow_two]
  letI : HasUniqueDiv R := .of_module_rat R
  exact PowerSeries.derivative.ext
    (by simpa only [PowerSeries.derivative_C] using hderiv) hconst

end

end FrobeniusWronskian
