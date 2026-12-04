import Mathlib.RingTheory.Derivation.Basic
import Mathlib.Tactic.LinearCombination

set_option linter.style.header false

/-!
# Wronskian first integral for a derivation

The paired divergence-form equations yield a conserved algebraic expression over any
commutative ring equipped with a derivation. No coordinate normalization or assumptions on the
kernel of the derivation are needed.
-/

namespace FrobeniusWronskian

variable {R A : Type*} [CommSemiring R] [CommRing A] [Algebra R A]

/-- First integral of the paired homogeneous and inhomogeneous equations. -/
def invariant (D : Derivation R A A) (x a b : A) : A :=
  a * a + x * (D a * b - a * D b) + x * (D a * b - a * D b)

/-- The first integral lies in the kernel of the derivation. -/
theorem derivation_invariant_eq_zero (D : Derivation R A A) (x a b : A)
    (ha : D (x * D a) = a)
    (hb : D (x * D b) = b + D a) :
    D (invariant D x a b) = 0 := by
  unfold invariant
  simp only [map_add, map_sub, Derivation.leibniz, smul_eq_mul] at ha hb ⊢
  linear_combination (2 * b) * ha - (2 * a) * hb

end FrobeniusWronskian
