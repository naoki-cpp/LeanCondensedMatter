import Mathlib.LinearAlgebra.AffineSpace.AffineEquiv
import Mathlib.Algebra.Group.Subgroup.Ker

set_option linter.style.header false

/-!
# Affine translations

Translations are exactly the kernel of the linear-part homomorphism of affine automorphisms,
independently of any metric.
-/

namespace AffineEquiv

variable {R V P : Type*} [Ring R] [AddCommGroup V] [Module R V] [AddTorsor V P]

/-- An affine automorphism with identity linear part is a constant translation. -/
theorem exists_eq_constVAdd_of_linear_eq_one
    (e : P ≃ᵃ[R] P) (h : e.linear = 1) :
    ∃ v : V, e = AffineEquiv.constVAdd R P v := by
  let p : P := Classical.arbitrary P
  refine ⟨e p -ᵥ p, ?_⟩
  ext x
  have hx := e.map_vadd p (x -ᵥ p)
  have hx' : e x = (x -ᵥ p) +ᵥ e p := by
    simpa [h] using hx
  rw [hx']
  apply vsub_left_cancel (p := p)
  change ((x -ᵥ p) +ᵥ e p) -ᵥ p = ((e p -ᵥ p) +ᵥ x) -ᵥ p
  rw [vadd_vsub_assoc, vadd_vsub_assoc, add_comm]

/-- The translation subgroup is the kernel of the linear-part homomorphism. -/
theorem constVAddHom_range_eq_ker_linearHom :
    (AffineEquiv.constVAddHom R P).range =
      (AffineEquiv.linearHom : (P ≃ᵃ[R] P) →* (V ≃ₗ[R] V)).ker := by
  apply le_antisymm
  · rintro e ⟨v, rfl⟩
    rw [MonoidHom.mem_ker]
    rfl
  · intro e he
    rw [MonoidHom.mem_ker] at he
    obtain ⟨v, hv⟩ := exists_eq_constVAdd_of_linear_eq_one e he
    exact ⟨Multiplicative.ofAdd v, hv.symm⟩

end AffineEquiv
