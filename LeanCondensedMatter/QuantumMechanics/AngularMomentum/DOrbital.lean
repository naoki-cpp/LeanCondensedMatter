import LeanCondensedMatter.Math.LinearAlgebra.Matrix.SymmetricTraceFree
import LeanCondensedMatter.Math.LinearAlgebra.Matrix.SpatialRotation
import LeanCondensedMatter.QuantumMechanics.AngularMomentum.CartesianOrbital
import LeanCondensedMatter.QuantumTheory.Dynamics.OrbitDerivative
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.RepresentationTheory.Basic
import Mathlib.Tactic.Module

/-! # The d shell as symmetric trace-free tensors

The coefficients of xᵀ Q x rotate by conjugation. Differentiate this action
along the same one-parameter subgroups as for the Cartesian p shell.
-/

namespace QuantumTheory

open Matrix
open scoped Matrix Matrix.Norms.L2Operator

noncomputable section

attribute [local instance 100] LieRing.ofAssociativeRing

/-- Spatial rotations on complex d-orbital coefficients. -/
def dOrbitalRepresentation :
    Representation ℂ (specialOrthogonalGroup (Fin 3) ℝ) (symmetricTraceFree ℂ) where
  toFun g :=
    let R := Complex.ofRealHom.mapMatrix g.val
    (LinearMap.mulLeftRight ℂ (R, Rᵀ)).restrict (by
      intro Q hQ
      have hR : Rᵀ * R = 1 := by
        change Complex.ofRealHom.mapMatrix g.valᵀ * Complex.ofRealHom.mapMatrix g.val = _
        rw [← map_mul, (mem_orthogonalGroup_iff' (Fin 3) ℝ).mp g.property.1, map_one]
      rw [LinearMap.mulLeftRight_apply, mem_symmetricTraceFree]
      rw [mem_symmetricTraceFree] at hQ
      constructor
      · rw [transpose_mul, transpose_mul, transpose_transpose, hQ.1, mul_assoc]
      · rw [trace_mul_cycle, hR, one_mul, hQ.2])
  map_one' := by
    refine LinearMap.ext fun Q => Subtype.ext ?_
    simp [LinearMap.restrict_apply]
  map_mul' g h := by
    refine LinearMap.ext fun Q => Subtype.ext ?_
    simp [LinearMap.restrict_apply, transpose_mul, mul_assoc]

/-- Rotating coefficients implements inverse substitution in the quadratic. -/
theorem dOrbitalRepresentation_pullback (g : specialOrthogonalGroup (Fin 3) ℝ)
    (Q : symmetricTraceFree ℂ) (x : Fin 3 → ℂ) :
    let R := Complex.ofRealHom.mapMatrix g.val
    x ⬝ᵥ (dOrbitalRepresentation g Q).val *ᵥ x =
      (Rᵀ *ᵥ x) ⬝ᵥ Q.val *ᵥ (Rᵀ *ᵥ x) := by
  intro R
  change x ⬝ᵥ (R * Q.val * Rᵀ) *ᵥ x = _
  rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, mulVec_transpose]

theorem hasDerivAt_dOrbitalRotation (axis : Fin 3) (Q : symmetricTraceFree ℂ) :
    HasDerivAt (fun t : ℝ =>
      ((dOrbitalRepresentation.comp (spatialRotation axis)) (Multiplicative.ofAdd t) • Q).val)
      ⁅cartesianRotationGenerator (R := ℂ) axis, Q.val⁆ 0 := by
  have h : HasDerivAt (cartesianRotation axis) (cartesianRotationGenerator (R := ℂ) axis) 0 := by
    simp only [funext (cartesianRotation_eq_exponential axis)]
    exact hasDerivAt_exp_orbit_zero _
  have hn : HasDerivAt (fun t : ℝ => cartesianRotation axis (-t))
      (-cartesianRotationGenerator (R := ℂ) axis) 0 := by
    simpa using! (show HasDerivAt (cartesianRotation axis) _ (-(0 : ℝ)) by
      rw [neg_zero]; exact h).scomp 0 (hasDerivAt_id' (0 : ℝ)).neg
  have h0 : cartesianRotation axis 0 = 1 := by simp [cartesianRotation]
  change HasDerivAt (fun t : ℝ =>
    let R := Complex.ofRealHom.mapMatrix (spatialRotation axis (Multiplicative.ofAdd t)).val
    R * Q.val * Rᵀ) _ _
  simp only [complexify_spatialRotation, cartesianRotation_transpose]
  simpa [h0, Ring.lie_def, sub_eq_add_neg] using! (h.mul_const Q.val).mul hn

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

/-- The restriction is the physical generator of the actual rotation orbit. -/
theorem dOrbitalAngularMomentum_eq_physicalGenerator (ℏ : ℝ) (axis : Fin 3)
    (Q : symmetricTraceFree ℂ) :
    (dOrbitalAngularMomentum ℏ axis Q).val =
      physicalGenerator ℏ (dOrbitalRepresentation.comp (spatialRotation axis))
        (fun A => A.val) Q (hasDerivAt_dOrbitalRotation axis Q).differentiableAt := by
  unfold physicalGenerator MonoidHom.infinitesimalGenerator
  rw [(hasDerivAt_dOrbitalRotation axis Q).deriv, dOrbitalAngularMomentum_apply,
    cartesianAngularMomentum_eq, smul_lie]

theorem dOrbitalAngularMomentum_commutator (ℏ : ℝ) (i : Fin 3) :
    ⁅dOrbitalAngularMomentum ℏ i, dOrbitalAngularMomentum ℏ (i + 1)⁆ =
      (Complex.I * (ℏ : ℂ)) • dOrbitalAngularMomentum ℏ (i + 2) := by
  refine LinearMap.ext fun Q => Subtype.ext ?_
  change (dOrbitalAngularMomentum ℏ i (dOrbitalAngularMomentum ℏ (i + 1) Q)).val -
    (dOrbitalAngularMomentum ℏ (i + 1) (dOrbitalAngularMomentum ℏ i Q)).val = _
  simp only [LinearMap.smul_apply, Submodule.coe_smul, dOrbitalAngularMomentum_apply]
  rw [← lie_lie, Ring.lie_def (cartesianAngularMomentum ℏ i),
    cartesianAngularMomentum_commutator, smul_lie]

theorem dOrbitalAngularMomentum_casimir (ℏ : ℝ) (Q : symmetricTraceFree ℂ) :
    (∑ i, dOrbitalAngularMomentum ℏ i (dOrbitalAngularMomentum ℏ i Q)) =
      (6 * (ℏ : ℂ) ^ 2) • Q := by
  apply Subtype.ext
  obtain ⟨hs, ht⟩ := (mem_symmetricTraceFree ℂ).mp Q.property
  simp only [Submodule.coe_sum, Submodule.coe_smul, dOrbitalAngularMomentum_apply,
    cartesianAngularMomentum_eq, smul_lie, lie_smul, ← Finset.smul_sum,
    cartesianRotationGenerator_casimir, hs, ht, mul_zero, zero_smul]
  rw [smul_smul, mul_mul_mul_comm, Complex.I_mul_I]
  module

end

end QuantumTheory
