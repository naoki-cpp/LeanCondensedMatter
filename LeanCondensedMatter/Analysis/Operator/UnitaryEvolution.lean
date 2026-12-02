import LeanCondensedMatter.Algebra.Star.UnitaryEvolution
import Mathlib.Analysis.CStarAlgebra.Basic

set_option linter.style.header false

/-!
# Norm preservation under unitary conjugation
-/

noncomputable section

section Normed

variable {G R : Type*} [AddGroup G] [NormedRing R] [StarRing R] [Algebra ℂ R] [CStarRing R]
variable (U : Multiplicative G →* unitary R)

/-- Unitary conjugation preserves the norm in any complex C-star ring. -/
@[simp]
theorem norm_heisenbergEvolution (A : R) (t : G) :
    ‖UnitaryEvolution.conjugation U t A‖ = ‖A‖ := by
  rw [heisenbergEvolution_apply, ← Unitary.coe_star,
    CStarRing.norm_mul_coe_unitary, CStarRing.norm_coe_unitary_mul]

end Normed

end
