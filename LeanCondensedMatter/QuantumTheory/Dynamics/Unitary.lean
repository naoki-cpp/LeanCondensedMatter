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

/-- Operator-norm bounds control the ordinary commutator, without requiring self-adjointness
or an evolution. -/
theorem norm_lie_le_of_le {𝕜 E : Type*} [NontriviallyNormedField 𝕜]
    [SeminormedAddCommGroup E] [NormedSpace 𝕜 E] (A B : E →L[𝕜] E)
    {M N : ℝ} (hA : ‖A‖ ≤ M) (hB : ‖B‖ ≤ N) :
    ‖⁅A, B⁆‖ ≤ 2 * M * N := by
  change ‖A * B - B * A‖ ≤ _
  calc
    _ ≤ ‖A‖ * ‖B‖ + ‖B‖ * ‖A‖ :=
      (norm_sub_le _ _).trans (add_le_add (norm_mul_le _ _) (norm_mul_le _ _))
    _ = 2 * (‖A‖ * ‖B‖) := by rw [mul_comm ‖B‖ ‖A‖, two_mul]
    _ ≤ _ := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (mul_le_mul hA hB (norm_nonneg _) (norm_nonneg A |>.trans hA))
        zero_le_two

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable (U : Multiplicative ℝ →* unitary (H →L[ℂ] H))

/-- Heisenberg evolution as the inverse of the Schrödinger conjugation automorphism. -/
noncomputable abbrev heisenbergEvolution (t : ℝ) :
    (H →L[ℂ] H) ≃⋆ₐ[ℂ] (H →L[ℂ] H) :=
  Unitary.conjStarAlgAut ℂ (H →L[ℂ] H) (star (U (Multiplicative.ofAdd t)))

theorem heisenbergEvolution_zero (A : H →L[ℂ] H) :
    heisenbergEvolution U 0 A = A := by
  simp [heisenbergEvolution]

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

theorem norm_heisenbergEvolution (A : H →L[ℂ] H) (t : ℝ) :
    ‖heisenbergEvolution U t A‖ = ‖A‖ := by
  rw [Unitary.conjStarAlgAut_star_apply, ← Unitary.coe_star,
    CStarRing.norm_mul_coe_unitary, CStarRing.norm_coe_unitary_mul]

/-- Unitary Heisenberg orbits give a uniform operator-norm commutator bound. -/
theorem norm_lie_heisenbergEvolution_le (A B : H →L[ℂ] H) (t s : ℝ) :
    ‖⁅heisenbergEvolution U t A, heisenbergEvolution U s B⁆‖ ≤ 2 * ‖A‖ * ‖B‖ :=
  norm_lie_le_of_le _ _ (norm_heisenbergEvolution U A t).le (norm_heisenbergEvolution U B s).le

end QuantumTheory.LinearResponse
