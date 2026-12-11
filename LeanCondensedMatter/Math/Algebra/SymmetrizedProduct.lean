import Mathlib.Algebra.Algebra.Bilinear
import Mathlib.Algebra.Lie.OfAssociative
import Mathlib.Basic.Complex.Basic
import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring

set_option linter.style.header false

/-!
# Symmetrized products in associative algebras

The bilinear product `(1 / 2) • (a * b + b * a)` is defined on arbitrary
associative ring algebras over a field. When two is invertible this is the Jordan
product, also used for the multiplication on Mathlib's `SymAlg` type. Here we
retain the original associative algebra and its bilinear map, without replacing
its multiplication or requiring invertibility of two for every identity.
Operator evaluation expresses its endomorphism representation.
-/

namespace LinearMap

variable {K : Type*} [Field K]

attribute [local instance 100] LieRing.ofAssociativeRing

/-- The symmetric product is half the sum of multiplication and flipped multiplication. -/
noncomputable def symmetrizedProduct {A : Type*} [Ring A] [Algebra K A] :
    A →ₗ[K] A →ₗ[K] A :=
  (1 / 2 : K) • (LinearMap.mul K A + (LinearMap.mul K A).flip)

theorem symmetrizedProduct_eq {A : Type*} [Ring A] [Algebra K A] (a b : A) :
    symmetrizedProduct (K := K) a b = (1 / 2 : K) • (a * b + b * a) :=
  rfl

theorem symmetrizedProduct_apply {W : Type*} [AddCommGroup W] [Module K W]
    (A B : W →ₗ[K] W) (v : W) :
    symmetrizedProduct (K := K) A B v = (1 / 2 : K) • (A (B v) + B (A v)) := by
  rw [symmetrizedProduct_eq]; rfl

section Algebra

variable {A : Type*} [Ring A] [Algebra K A]

/-- Symmetric multiplication is commutative. -/
theorem symmetrizedProduct_comm (a b : A) :
    symmetrizedProduct (K := K) a b = symmetrizedProduct (K := K) b a := by
  simp only [symmetrizedProduct_eq, add_comm]

/-- Reassociating symmetric multiplication produces a double commutator. -/
theorem symmetrizedProduct_nested (a v m : A) :
    symmetrizedProduct (K := K) (symmetrizedProduct (K := K) a v) m =
      symmetrizedProduct (K := K) a (symmetrizedProduct (K := K) v m) +
        (1 / 4 : K) • ⁅v, ⁅a, m⁆⁆ := by
  have hquarter : (1 / 4 : K) = (1 / 2 : K) * (1 / 2 : K) := by
    rw [show (4 : K) = (2 : K) ^ 2 by ring]
    simp only [one_div, pow_two, mul_inv_rev]
  rw [hquarter]
  simp only [symmetrizedProduct_eq, LieRing.of_associative_ring_bracket, mul_add,
    add_mul, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, smul_add,
    smul_sub, smul_smul, mul_assoc]
  module

/-- The commutator is a derivation of the symmetric product. -/
theorem lie_symmetrizedProduct (h a b : A) :
    ⁅h, symmetrizedProduct (K := K) a b⁆ =
      symmetrizedProduct (K := K) ⁅h, a⁆ b +
        symmetrizedProduct (K := K) a ⁅h, b⁆ := by
  simp only [symmetrizedProduct_eq, LieRing.of_associative_ring_bracket, mul_add,
    add_mul, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, smul_add,
    smul_sub, mul_assoc]
  module

end Algebra

section Half

variable [NeZero (2 : K)]

/-- Symmetric localization of a generator is left multiplication plus the half-commutator
correction (written with the localizer first in the bracket). For a first-order differential
generator this is the half-density divergence correction; for commuting internal generators
the correction vanishes. This is an algebraic identity, not an existence theorem for a flow. -/
theorem symmetrizedProduct_eq_mul_sub_half_lie {A : Type*} [Ring A] [Algebra K A]
    (a b : A) :
    symmetrizedProduct (K := K) a b = a * b - (1 / 2 : K) • ⁅a, b⁆ := by
  have hhalf : (1 / 2 : K) • (a * b + a * b) = a * b := by
    rw [← two_smul K (a * b), smul_smul, one_div,
      inv_mul_cancel₀ (NeZero.ne (2 : K)), one_smul]
  calc
    _ = (1 / 2 : K) • ((a * b + a * b) - (a * b - b * a)) := by
      rw [symmetrizedProduct_eq]
      congr 1
      abel
    _ = _ := by
      rw [smul_sub, hhalf, LieRing.of_associative_ring_bracket]

/-- Commuting algebra elements have symmetric product equal to their ordinary product. -/
theorem symmetrizedProduct_eq_mul_of_commutes {A : Type*} [Ring A] [Algebra K A]
    (a b : A) (hab : Commute a b) :
    symmetrizedProduct (K := K) a b = a * b := by
  rw [symmetrizedProduct_eq_mul_sub_half_lie,
    LieRing.of_associative_ring_bracket, hab.eq, sub_self, smul_zero, sub_zero]

/-- Symmetrization with the algebra unit leaves the other factor unchanged. -/
@[simp]
theorem symmetrizedProduct_one_right {A : Type*} [Ring A] [Algebra K A]
    (a : A) : symmetrizedProduct (K := K) a 1 = a := by
  rw [symmetrizedProduct_eq_mul_of_commutes a 1 (Commute.one_right a), mul_one]

end Half

end LinearMap
