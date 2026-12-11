import Mathlib.Algebra.Ring.Basic

/-!
# Ordered connected two-point correlation

The ordered connected subtraction is an algebraic expression for any function on a multiplicative
domain. It does not require linearity, normalization, or a Hilbert space.
For scalar-valued moments with a fixed operator order, this is the two-label partition-lattice
cumulant (the one-block moment minus the product of the two singleton moments). The elementary
formula has weaker algebraic assumptions than the general Möbius transform. See Kubo,
J. Phys. Soc. Jpn. 17, 1100–1120 (1962), and Speed, Aust. J. Stat. 25, 378–388 (1983).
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
