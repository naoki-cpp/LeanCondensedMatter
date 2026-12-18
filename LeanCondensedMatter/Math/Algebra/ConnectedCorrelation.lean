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

/-- Ordered law of total covariance. Apply the outer additive average only after
forming the inner connected product; connecting the averaged functions instead
adds the outer covariance of the two one-point families. No normalization,
multiplicativity, or commutation of either product is required. -/
theorem AddMonoidHom.map_connectedCorrelation {Ω Obs R : Type*}
    [Mul Obs] [AddGroup R] [Mul R] (avg : (Ω → R) →+ R)
    (f : Ω → Obs → R) (A B : Obs) :
    avg (fun ω => connectedCorrelation (f ω) A B) =
      connectedCorrelation (fun X => avg (fun ω => f ω X)) A B -
        connectedCorrelation avg (fun ω => f ω A) (fun ω => f ω B) := by
  change avg ((fun ω => f ω (A * B)) - fun ω => f ω A * f ω B) = _
  rw [map_sub]
  unfold connectedCorrelation
  rw [sub_sub_sub_cancel_right]
  rfl
