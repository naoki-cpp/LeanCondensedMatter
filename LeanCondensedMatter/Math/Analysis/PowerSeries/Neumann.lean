import Mathlib.Analysis.Normed.Algebra.Spectrum
import Mathlib.Analysis.Normed.Operator.Mul
import Mathlib.Analysis.Complex.Basic

set_option linter.style.header false

/-!
# Neumann expansion of an affine inverse

Factoring the unperturbed operator on the right fixes the order of the coefficients,
including when the perturbation does not commute with it.
-/

namespace spectrum

/-- Local power series of the inverse of an affine family in a complex Banach algebra.
Only the value at the center needs an invertibility hypothesis. -/
theorem hasFPowerSeriesAt_inverse_affine {A : Type*} [NormedRing A] [NormedAlgebra ℂ A]
    [CompleteSpace A] (S D : A) (hS : IsUnit S) :
    ∃ p : FormalMultilinearSeries ℂ ℂ A,
      HasFPowerSeriesAt (fun t : ℂ => Ring.inverse (S - t • D)) p 0 ∧
      ∀ n, p.coeff n = Ring.inverse S * (D * Ring.inverse S) ^ n := by
  let R := Ring.inverse S
  let M := ContinuousLinearMap.mul ℂ A R
  have hgeo := (M.comp_hasFPowerSeriesOnBall
    (hasFPowerSeriesOnBall_inverse_one_sub_smul ℂ (D * R))).hasFPowerSeriesAt
  refine ⟨_, hgeo.congr (.of_forall fun t => ?_), fun n => ?_⟩
  · have hfactor : S - t • D = (1 - t • (D * R)) * S := by
      rw [sub_mul, one_mul, smul_mul_assoc, Ring.inverse_mul_cancel_right _ _ hS]
    change R * Ring.inverse (1 - t • (D * R)) = Ring.inverse (S - t • D)
    rw [hfactor, Ring.inverse_mul (.inr hS)]
  · change R * (ContinuousMultilinearMap.mkPiRing ℂ (Fin n) ((D * R) ^ n) (fun _ => 1)) = _
    simp only [ContinuousMultilinearMap.mkPiRing_apply, Finset.prod_const_one, one_smul]
    rfl

end spectrum
