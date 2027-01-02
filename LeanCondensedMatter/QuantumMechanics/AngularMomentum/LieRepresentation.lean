import Mathlib.Tactic.Module
import LeanCondensedMatter.Math.LinearAlgebra.Matrix.SpatialRotation
import Mathlib.Algebra.Lie.Classical
import Mathlib.LinearAlgebra.CrossProduct

/-!
# Angular momentum in a representation of the rotation Lie algebra

Three generators satisfying the cyclic bracket relations define a real Lie
algebra homomorphism ρ from so(3). For a complex target, multiplying the image
of each infinitesimal rotation by iℏ gives the angular momentum components
with commutator [J(u), J(v)] = iℏ J(u × v).
-/

namespace QuantumTheory

open Matrix

attribute [local instance 100] LieRing.ofAssociativeRing

/-- In any complex Lie algebra receiving a real representation of so(3),
the physical components have the cross-product commutator. -/
theorem angularMomentum_commutator {L : Type*} [LieRing L] [LieAlgebra ℝ L] [LieAlgebra ℂ L]
    (ρ : LieAlgebra.Orthogonal.so (Fin 3) ℝ →ₗ⁅ℝ⁆ L) (ℏ : ℝ) (u v : Fin 3 → ℝ) :
    let J := fun w => (Complex.I * (ℏ : ℂ)) • ρ (infinitesimalRotation w)
    ⁅J u, J v⁆ = (Complex.I * (ℏ : ℂ)) • J (crossProduct u v) := by
  dsimp only
  rw [smul_lie, lie_smul, ← ρ.map_lie, lie_infinitesimalRotation]

/-- Three cyclic brackets determine a representation on arbitrary rotation axes. -/
noncomputable def rotationLieHom {L : Type*} [LieRing L] [LieAlgebra ℝ L]
    (D : Fin 3 → L) (h : ∀ i, ⁅D i, D (i + 1)⁆ = D (i + 2)) :
    LieAlgebra.Orthogonal.so (Fin 3) ℝ →ₗ⁅ℝ⁆ L where
  toFun A := ∑ i, infinitesimalRotation.symm A i • D i
  map_add' A B := by simp [add_smul, Finset.sum_add_distrib]
  map_smul' a A := by simp [Finset.smul_sum, mul_smul]
  map_lie' := by
    intro A B
    obtain ⟨u, rfl⟩ := infinitesimalRotation.surjective A
    obtain ⟨v, rfl⟩ := infinitesimalRotation.surjective B
    have h01 : ⁅D 0, D 1⁆ = D 2 := h 0
    have h12 : ⁅D 1, D 2⁆ = D 0 := h 1
    have h20 : ⁅D 2, D 0⁆ = D 1 := h 2
    simp only [lie_infinitesimalRotation, LinearEquiv.symm_apply_apply, Fin.sum_univ_three,
      lie_add, add_lie, smul_lie, lie_smul, lie_self, ← lie_skew (D 1) (D 0),
      ← lie_skew (D 2) (D 1), ← lie_skew (D 0) (D 2), h01, h12, h20]
    simp [cross_apply]
    module

theorem rotationLieHom_single {L : Type*} [LieRing L] [LieAlgebra ℝ L]
    (D : Fin 3 → L) (h : ∀ i, ⁅D i, D (i + 1)⁆ = D (i + 2)) (i : Fin 3) :
    rotationLieHom D h (infinitesimalRotation (Pi.single i 1)) = D i := by
  simp [rotationLieHom, Pi.single_apply]

end QuantumTheory
