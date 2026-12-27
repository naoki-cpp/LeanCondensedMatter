import LeanCondensedMatter.Math.RingTheory.HarmonicQuadratic
import LeanCondensedMatter.Math.RingTheory.HarmonicRotation
import LeanCondensedMatter.Math.LinearAlgebra.Matrix.SymmetricTraceFree
import LeanCondensedMatter.Math.LinearAlgebra.Matrix.CartesianRotation
import LeanCondensedMatter.QuantumMechanics.AngularMomentum.CartesianOrbital
import LeanCondensedMatter.QuantumMechanics.AngularMomentum.HarmonicOrbital
import Mathlib.RepresentationTheory.Basic
import Mathlib.Tactic.NormNum

/-! # The d shell as symmetric trace-free tensors

The coefficients of xᵀ Q x rotate by conjugation. Differentiate this action
along the same one-parameter subgroups as for the Cartesian p shell.
-/

namespace QuantumTheory

open Matrix MvPolynomial
open scoped Matrix

noncomputable section

attribute [local instance 100] LieRing.ofAssociativeRing

/-- Spatial rotations on complex d-orbital coefficients. -/
def dOrbitalRepresentation :
    Representation ℂ (specialOrthogonalGroup (Fin 3) ℝ) (symmetricTraceFree ℂ) :=
  (LinearEquiv.conjAlgEquiv ℂ quadraticHarmonicEquiv.symm).toAlgHom.toMonoidHom.comp
    (harmonicRepresentation (Fin 3) 2)

/-- Rotating coefficients implements inverse substitution in the quadratic. -/
theorem dOrbitalRepresentation_pullback (g : specialOrthogonalGroup (Fin 3) ℝ)
    (Q : symmetricTraceFree ℂ) (x : Fin 3 → ℂ) :
    let R := Complex.ofRealHom.mapMatrix g.val
    x ⬝ᵥ (dOrbitalRepresentation g Q).val *ᵥ x =
      (Rᵀ *ᵥ x) ⬝ᵥ Q.val *ᵥ (Rᵀ *ᵥ x) := by
  intro R
  rw [← eval_quadraticPolynomial, ← eval_quadraticPolynomial]
  change eval x (quadraticHarmonicEquiv (quadraticHarmonicEquiv.symm
    (harmonicRepresentation (Fin 3) 2 g (quadraticHarmonicEquiv Q)))).val =
    eval (Rᵀ *ᵥ x) (quadraticHarmonicEquiv Q).val
  rw [LinearEquiv.apply_symm_apply, eval_harmonicRepresentation]

/-- Restrict the adjoint action of the Cartesian rotation generator to the d shell. -/
def dOrbitalAngularMomentum (ℏ : ℝ) (axis : Fin 3) : Module.End ℂ (symmetricTraceFree ℂ) :=
  (LieAlgebra.ad ℂ _ (cartesianAngularMomentum ℏ axis)).restrict (by
    intro Q hQ
    rw [LieAlgebra.ad_apply, Ring.lie_def, mem_symmetricTraceFree]
    rw [mem_symmetricTraceFree] at hQ
    have hs : (cartesianAngularMomentum ℏ axis)ᵀ = -cartesianAngularMomentum ℏ axis := by
      rw [cartesianAngularMomentum_eq, transpose_smul, cartesianRotationGenerator,
        crossProduct_matrix_transpose, smul_neg]
    constructor
    · rw [transpose_sub, transpose_mul, transpose_mul, hs, hQ.1, mul_neg, neg_mul, neg_sub_neg]
    · rw [trace_sub, trace_mul_comm, sub_self])

theorem dOrbitalAngularMomentum_apply (ℏ : ℝ) (axis : Fin 3) (Q : symmetricTraceFree ℂ) :
    (dOrbitalAngularMomentum ℏ axis Q).val = ⁅cartesianAngularMomentum ℏ axis, Q.val⁆ := rfl

/-- The commutator computes the degree-two physical generator at every point. -/
theorem dOrbitalAngularMomentum_eq_physicalGenerator (ℏ : ℝ) (axis : Fin 3)
    (Q : symmetricTraceFree ℂ) (x : Fin 3 → ℂ) :
    x ⬝ᵥ (dOrbitalAngularMomentum ℏ axis Q).val *ᵥ x =
      eval x (harmonicAngularMomentum 2 ℏ axis (quadraticHarmonicEquiv Q)).val := by
  have hs := ((mem_symmetricTraceFree ℂ).mp Q.property).1
  let G := cartesianRotationGenerator (R := ℂ) axis
  have h : x ⬝ᵥ (Q.val * G) *ᵥ x = -(x ⬝ᵥ (G * Q.val) *ᵥ x) := by
    rw [← dotProduct_transpose_mulVec, transpose_mul, hs,
      show Gᵀ = -G from crossProduct_matrix_transpose _, neg_mul, neg_mulVec, dotProduct_neg]
  have hg : (fun i => eval x (pderiv i (quadraticHarmonicEquiv Q).val)) =
      Q.val *ᵥ x + Q.val *ᵥ x := by
    funext i
    change eval x (pderiv i (quadraticPolynomial Q.val)) = _
    simp [pderiv_quadraticPolynomial hs, two_mul, eval_linearForm, mulVec]
  rw [harmonicAngularMomentum_eq, hg, dOrbitalAngularMomentum_apply, cartesianAngularMomentum_eq,
    smul_lie, smul_mulVec, dotProduct_smul, Ring.lie_def, sub_mulVec, dotProduct_sub,
    h, sub_neg_eq_add, mulVec_add, dotProduct_add, mulVec_mulVec]

/-- The Cartesian coefficient equivalence intertwines the two operators. -/
theorem quadraticHarmonicEquiv_angularMomentum (ℏ : ℝ) (axis : Fin 3)
    (Q : symmetricTraceFree ℂ) :
    quadraticHarmonicEquiv (dOrbitalAngularMomentum ℏ axis Q) =
      harmonicAngularMomentum 2 ℏ axis (quadraticHarmonicEquiv Q) := by
  apply harmonic_ext
  intro x
  rw [← dOrbitalAngularMomentum_eq_physicalGenerator, ← eval_quadraticPolynomial]
  rfl

theorem dOrbitalAngularMomentum_commutator (ℏ : ℝ) (i : Fin 3) :
    ⁅dOrbitalAngularMomentum ℏ i, dOrbitalAngularMomentum ℏ (i + 1)⁆ =
      (Complex.I * (ℏ : ℂ)) • dOrbitalAngularMomentum ℏ (i + 2) := by
  refine LinearMap.ext fun Q => quadraticHarmonicEquiv.injective ?_
  let J := dOrbitalAngularMomentum ℏ
  change quadraticHarmonicEquiv (J i (J (i + 1) Q) - J (i + 1) (J i Q)) = _
  simp only [J, map_sub, LinearMap.smul_apply, map_smul, quadraticHarmonicEquiv_angularMomentum]
  exact DFunLike.congr_fun (harmonicAngularMomentum_commutator 2 ℏ i) (quadraticHarmonicEquiv Q)

theorem dOrbitalAngularMomentum_casimir (ℏ : ℝ) (Q : symmetricTraceFree ℂ) :
    (∑ i, dOrbitalAngularMomentum ℏ i (dOrbitalAngularMomentum ℏ i Q)) =
      (6 * (ℏ : ℂ) ^ 2) • Q := by
  apply quadraticHarmonicEquiv.injective
  rw [map_sum, map_smul]
  simp only [quadraticHarmonicEquiv_angularMomentum, harmonicAngularMomentum_casimir]
  norm_num

end

end QuantumTheory
