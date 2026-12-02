import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.CStarAlgebra.Basic
import Mathlib.Algebra.Star.UnitaryStarAlgAut
import Mathlib.Algebra.Group.TypeTags.Basic
import Mathlib.Algebra.Lie.OfAssociative

/-!
# Hilbert-space Heisenberg evolution

The bounded quantum dynamics specialize Mathlib's unitary conjugation automorphisms to
a real-parameter unitary group. The inverse action implements Heisenberg evolution.
-/

namespace QuantumTheory.LinearResponse

attribute [local instance 100] LieRing.ofAssociativeRing

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable (U : Multiplicative ℝ →* unitary (H →L[ℂ] H))

/-- Heisenberg evolution as the inverse of the Schrödinger conjugation automorphism. -/
noncomputable abbrev heisenbergEvolution (t : ℝ) :
    (H →L[ℂ] H) ≃⋆ₐ[ℂ] (H →L[ℂ] H) :=
  Unitary.conjStarAlgAut ℂ (H →L[ℂ] H) (star (U (Multiplicative.ofAdd t)))

theorem heisenbergEvolution_apply (t : ℝ) (A : H →L[ℂ] H) :
    heisenbergEvolution U t A =
      star (U (Multiplicative.ofAdd t) : H →L[ℂ] H) * A *
        (U (Multiplicative.ofAdd t) : H →L[ℂ] H) :=
  Unitary.conjStarAlgAut_star_apply (U (Multiplicative.ofAdd t)) A

@[simp]
theorem heisenbergEvolution_zero (A : H →L[ℂ] H) :
    heisenbergEvolution U 0 A = A := by
  simp [heisenbergEvolution]

@[simp]
theorem heisenbergEvolution_heisenbergEvolution (A : H →L[ℂ] H) (t s : ℝ) :
    heisenbergEvolution U s (heisenbergEvolution U t A) =
      heisenbergEvolution U (t + s) A := by
  have htime := U.map_mul (Multiplicative.ofAdd t) (Multiplicative.ofAdd s)
  change U (Multiplicative.ofAdd (t + s)) =
    U (Multiplicative.ofAdd t) * U (Multiplicative.ofAdd s) at htime
  unfold heisenbergEvolution
  rw [← Unitary.conjStarAlgAut_mul_apply, ← star_mul, ← htime]

theorem lie_heisenbergEvolution_eq_relativeTime (A B : H →L[ℂ] H) (t s : ℝ) :
    ⁅heisenbergEvolution U t A, heisenbergEvolution U s B⁆ =
      heisenbergEvolution U s ⁅heisenbergEvolution U (t - s) A, B⁆ := by
  simp only [LieRing.of_associative_ring_bracket, map_sub, map_mul,
    heisenbergEvolution_heisenbergEvolution, sub_add_cancel]

@[simp]
theorem norm_heisenbergEvolution (A : H →L[ℂ] H) (t : ℝ) :
    ‖heisenbergEvolution U t A‖ = ‖A‖ := by
  rw [heisenbergEvolution_apply, ← Unitary.coe_star,
    CStarRing.norm_mul_coe_unitary, CStarRing.norm_coe_unitary_mul]

end QuantumTheory.LinearResponse
