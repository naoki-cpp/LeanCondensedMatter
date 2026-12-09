import Mathlib.Algebra.Ring.Basic

/-!
# Connected two-point product

The ordered connected subtraction is an algebraic expression for any function on a multiplicative
domain. It does not require linearity, normalization, or a Hilbert space.
-/

/-- The ordered second connected product associated with a function. -/
def connectedCorrelation {Obs R : Type*} [Mul Obs] [Mul R] [Sub R]
    (f : Obs → R) (A B : Obs) : R :=
  f (A * B) - f A * f B

/-- A normalized function has vanishing connected correlation with the unit on the left. -/
theorem connectedCorrelation_one_left {Obs R : Type*} [MulOneClass Obs]
    [MulOneClass R] [AddGroup R] (f : Obs → R) (hf : f 1 = 1) (a : Obs) :
    connectedCorrelation f 1 a = 0 := by
  simp [connectedCorrelation, hf]

/-- A normalized function has vanishing connected correlation with the unit on the right. -/
theorem connectedCorrelation_one_right {Obs R : Type*} [MulOneClass Obs]
    [MulOneClass R] [AddGroup R] (f : Obs → R) (hf : f 1 = 1) (a : Obs) :
    connectedCorrelation f a 1 = 0 := by
  simp [connectedCorrelation, hf]
