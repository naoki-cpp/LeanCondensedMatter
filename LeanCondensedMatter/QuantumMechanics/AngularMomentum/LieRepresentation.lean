import LeanCondensedMatter.Math.LinearAlgebra.Matrix.SpatialRotation
import Mathlib.Algebra.Lie.Classical
import Mathlib.LinearAlgebra.CrossProduct

/-! # Angular momentum in a representation of the rotation Lie algebra -/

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

end QuantumTheory
