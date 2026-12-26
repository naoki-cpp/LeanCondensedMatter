import LeanCondensedMatter.Math.RingTheory.HarmonicPolynomial
import LeanCondensedMatter.Math.LinearAlgebra.Matrix.CartesianRotation
import LeanCondensedMatter.Math.RingTheory.HarmonicRotation
import LeanCondensedMatter.Math.LinearAlgebra.Matrix.SpatialRotation
import LeanCondensedMatter.QuantumTheory.Dynamics.OrbitDerivative
import Mathlib.Analysis.CStarAlgebra.Matrix

/-! # Angular momentum on solid harmonics of arbitrary degree

Differentiate the inverse pullback after evaluation at a fixed point.
This avoids choosing a norm or a basis for the polynomial space.
-/

namespace QuantumTheory

open MvPolynomial Matrix
open scoped Matrix

private theorem hasDerivAt_eval_curve (p : MvPolynomial (Fin 3) ℂ)
    (y : ℝ → Fin 3 → ℂ) (v : Fin 3 → ℂ)
    (h : ∀ i, HasDerivAt (fun t => y t i) (v i) 0) :
    HasDerivAt (fun t => eval (y t) p)
      (∑ i, eval (y 0) (pderiv i p) * v i) 0 := by
  induction p using MvPolynomial.induction_on with
  | C c => simpa using (hasDerivAt_const (0 : ℝ) c)
  | add p q hp hq => simpa [add_mul, Finset.sum_add_distrib] using! hp.add hq
  | mul_X p j hp =>
    simp only [map_mul, eval_X, pderiv_mul, map_add, add_mul, Finset.sum_add_distrib]
    simpa [pderiv_X, Pi.single_apply, apply_ite (eval (y 0)), Finset.sum_mul, Finset.mul_sum,
      mul_comm, mul_left_comm, mul_assoc, add_comm] using! hp.mul (h j)

variable {l : ℕ}

open scoped Matrix.Norms.L2Operator in
theorem hasDerivAt_harmonicRotation (axis : Fin 3)
    (p : harmonicHomogeneous (Fin 3) ℂ l) (x : Fin 3 → ℂ) :
    HasDerivAt (fun t : ℝ => eval x
      (((harmonicRepresentation (Fin 3) l).comp (spatialRotation axis))
        (Multiplicative.ofAdd t) • p).val)
      ((fun i => eval x (pderiv i p.val)) ⬝ᵥ
        (cartesianRotationGenerator (R := ℂ) axis)ᵀ *ᵥ x) 0 := by
  let y := fun t => (cartesianRotation axis t)ᵀ *ᵥ x
  have hy : y 0 = x := by simp [y, cartesianRotation]
  have hv (i : Fin 3) : HasDerivAt (fun t => y t i)
      (((cartesianRotationGenerator (R := ℂ) axis)ᵀ *ᵥ x) i) 0 := by
    let e := ((Matrix.mulVecBilin ℂ ℂ).flip x).comp
      (transposeLinearEquiv (Fin 3) (Fin 3) ℂ ℂ).toLinearMap
    simp only [y, cartesianRotation_eq_exponential]
    exact (((LinearMap.proj i).comp e).toContinuousLinearMap.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt
      0 (hasDerivAt_exp_orbit_zero (cartesianRotationGenerator (R := ℂ) axis))
  have h := hasDerivAt_eval_curve p.val y _ hv
  rw [hy] at h
  change HasDerivAt (fun t : ℝ => eval x
    (harmonicRepresentation (Fin 3) l (spatialRotation axis (Multiplicative.ofAdd t)) p).val) _ _
  simp only [eval_harmonicRepresentation, complexify_spatialRotation]
  exact h

/-- Pointwise physical generator of the degree-l rotation representation. -/
noncomputable def harmonicAngularMomentum (ℏ : ℝ) (axis : Fin 3)
    (p : harmonicHomogeneous (Fin 3) ℂ l) (x : Fin 3 → ℂ) : ℂ :=
  physicalGenerator ℏ ((harmonicRepresentation (Fin 3) l).comp (spatialRotation axis))
    (fun q : harmonicHomogeneous (Fin 3) ℂ l => eval x q.val) p (by
      exact (hasDerivAt_harmonicRotation axis p x).differentiableAt)

/-- The inverse substitution differentiates to the transposed rotation generator. -/
theorem harmonicAngularMomentum_eq (ℏ : ℝ) (axis : Fin 3)
    (p : harmonicHomogeneous (Fin 3) ℂ l) (x : Fin 3 → ℂ) :
    harmonicAngularMomentum ℏ axis p x = (Complex.I * (ℏ : ℂ)) •
      (x ⬝ᵥ cartesianRotationGenerator (R := ℂ) axis *ᵥ
        (fun i => eval x (pderiv i p.val))) := by
  unfold harmonicAngularMomentum physicalGenerator MonoidHom.infinitesimalGenerator
  rw [(hasDerivAt_harmonicRotation axis p x).deriv, dotProduct_transpose_mulVec]

theorem harmonicAngularMomentum_eq_deriv (ℏ : ℝ) (axis : Fin 3)
    (p : harmonicHomogeneous (Fin 3) ℂ l) (x : Fin 3 → ℂ) :
    harmonicAngularMomentum ℏ axis p x = (Complex.I * (ℏ : ℂ)) •
      deriv (fun t => eval ((cartesianRotation axis (-t)) *ᵥ x) p.val) 0 := by
  unfold harmonicAngularMomentum physicalGenerator MonoidHom.infinitesimalGenerator
  congr 2
  funext t
  change eval x (harmonicRepresentation (Fin 3) l
    (spatialRotation axis (Multiplicative.ofAdd t)) p).val = _
  rw [eval_harmonicRepresentation, complexify_spatialRotation, cartesianRotation_transpose]

end QuantumTheory
