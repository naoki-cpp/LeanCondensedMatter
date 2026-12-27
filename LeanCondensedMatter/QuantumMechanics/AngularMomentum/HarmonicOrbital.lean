import LeanCondensedMatter.Math.RingTheory.HarmonicGenerator
import LeanCondensedMatter.QuantumMechanics.AngularMomentum.LieRepresentation
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import LeanCondensedMatter.Math.RingTheory.HarmonicPolynomial
import LeanCondensedMatter.Math.LinearAlgebra.Matrix.CartesianRotation
import LeanCondensedMatter.Math.RingTheory.HarmonicRotation
import LeanCondensedMatter.Math.LinearAlgebra.Matrix.SpatialRotation
import LeanCondensedMatter.QuantumTheory.Dynamics.OrbitDerivative
import Mathlib.Analysis.CStarAlgebra.Matrix

/-! # Angular momentum on solid harmonics of arbitrary degree

The polynomial generators preserve degree and harmonicity. Evaluating at
each point identifies these endomorphisms with the derivatives of the
inverse rotation action without a norm on the polynomial ring.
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

attribute [local instance 100] LieRing.ofAssociativeRing

/-- The differential of the rotation action in degree l. -/
noncomputable def harmonicLieRepresentation (l : ℕ) :
    LieAlgebra.Orthogonal.so (Fin 3) ℝ →ₗ⁅ℝ⁆ Module.End ℂ (harmonicHomogeneous (Fin 3) ℂ l) :=
  rotationLieHom (harmonicRotationGenerator (K := ℂ) l) (harmonicRotationGenerator_lie l)

/-- Physical angular momentum on the same space of solid harmonics.
The evaluation theorem below identifies it with the derivative of the orbit. -/
noncomputable def harmonicAngularMomentum (l : ℕ) (ℏ : ℝ) (axis : Fin 3) :
    Module.End ℂ (harmonicHomogeneous (Fin 3) ℂ l) :=
  (Complex.I * (ℏ : ℂ)) • harmonicRotationGenerator l axis

theorem harmonicAngularMomentum_eq_lieRepresentation (l : ℕ) (ℏ : ℝ) (axis : Fin 3) :
    harmonicAngularMomentum l ℏ axis = (Complex.I * (ℏ : ℂ)) •
      harmonicLieRepresentation l (infinitesimalRotation (Pi.single axis 1)) := by
  rw [harmonicLieRepresentation, rotationLieHom_single]
  rfl

theorem harmonicAngularMomentum_commutator (l : ℕ) (ℏ : ℝ) (i : Fin 3) :
    ⁅harmonicAngularMomentum l ℏ i, harmonicAngularMomentum l ℏ (i + 1)⁆ =
      (Complex.I * (ℏ : ℂ)) • harmonicAngularMomentum l ℏ (i + 2) := by
  have h := angularMomentum_commutator (harmonicLieRepresentation l) ℏ
    (Pi.single i 1) (Pi.single (i + 1) 1)
  rw [crossProduct_single_cyclic] at h
  simp only [harmonicAngularMomentum_eq_lieRepresentation]
  exact h

theorem harmonicAngularMomentum_casimir (ℏ : ℝ) (p : harmonicHomogeneous (Fin 3) ℂ l) :
    (∑ i, harmonicAngularMomentum l ℏ i (harmonicAngularMomentum l ℏ i p)) =
      ((l : ℂ) * (l + 1) * (ℏ : ℂ) ^ 2) • p := by
  simp only [harmonicAngularMomentum, LinearMap.smul_apply, map_smul, ← Finset.smul_sum,
    harmonicRotationGenerator_casimir, ← Nat.cast_smul_eq_nsmul ℂ, Nat.cast_mul,
    Nat.cast_add, Nat.cast_one, smul_neg, smul_smul]
  rw [← neg_smul]
  congr 1
  linear_combination -((l : ℂ) * (l + 1) * (ℏ : ℂ) ^ 2) * Complex.I_sq

theorem harmonicAngularMomentum_eq (ℏ : ℝ) (axis : Fin 3)
    (p : harmonicHomogeneous (Fin 3) ℂ l) (x : Fin 3 → ℂ) :
    eval x (harmonicAngularMomentum l ℏ axis p).val = (Complex.I * (ℏ : ℂ)) •
      (x ⬝ᵥ cartesianRotationGenerator (R := ℂ) axis *ᵥ
        (fun i => eval x (pderiv i p.val))) := by
  simp only [harmonicAngularMomentum, LinearMap.smul_apply, Submodule.coe_smul,
    harmonicRotationGenerator_apply, smul_eq_C_mul, map_mul, eval_C, map_sub, eval_X,
    cartesianRotationGenerator, LinearMap.toMatrix'_mulVec]
  rw [smul_eq_mul]
  congr 1
  fin_cases axis <;> simp [cross_apply, dotProduct, Fin.sum_univ_three] <;> ring

theorem harmonicAngularMomentum_eq_physicalGenerator (ℏ : ℝ) (axis : Fin 3)
    (p : harmonicHomogeneous (Fin 3) ℂ l) (x : Fin 3 → ℂ) :
    eval x (harmonicAngularMomentum l ℏ axis p).val =
      physicalGenerator ℏ ((harmonicRepresentation (Fin 3) l).comp (spatialRotation axis))
        (fun q : harmonicHomogeneous (Fin 3) ℂ l => eval x q.val) p (by
          exact (hasDerivAt_harmonicRotation axis p x).differentiableAt) := by
  unfold physicalGenerator MonoidHom.infinitesimalGenerator
  rw [(hasDerivAt_harmonicRotation axis p x).deriv, dotProduct_transpose_mulVec,
    harmonicAngularMomentum_eq]

theorem harmonicAngularMomentum_eq_deriv (ℏ : ℝ) (axis : Fin 3)
    (p : harmonicHomogeneous (Fin 3) ℂ l) (x : Fin 3 → ℂ) :
    eval x (harmonicAngularMomentum l ℏ axis p).val = (Complex.I * (ℏ : ℂ)) •
      deriv (fun t => eval ((cartesianRotation axis (-t)) *ᵥ x) p.val) 0 := by
  rw [harmonicAngularMomentum_eq_physicalGenerator]
  unfold physicalGenerator MonoidHom.infinitesimalGenerator
  congr 2
  funext t
  change eval x (harmonicRepresentation (Fin 3) l
    (spatialRotation axis (Multiplicative.ofAdd t)) p).val = _
  rw [eval_harmonicRepresentation, complexify_spatialRotation, cartesianRotation_transpose]

end QuantumTheory
