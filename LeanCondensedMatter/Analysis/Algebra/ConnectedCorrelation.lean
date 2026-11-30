import Mathlib.Algebra.Ring.Defs

/-!
# Connected two-point product

The ordered connected subtraction is an algebraic expression for any function on a multiplicative
domain. It does not require linearity, normalization, or a Hilbert space.
-/

/-- The ordered second connected product associated with a function. -/
def connectedCorrelation {Obs R : Type*} [Mul Obs] [Mul R] [Sub R]
    (f : Obs → R) (A B : Obs) : R :=
  f (A * B) - f A * f B
