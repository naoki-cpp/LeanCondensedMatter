import Mathlib.Algebra.GroupWithZero.Units.Lemmas
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Topology.Instances.Matrix

set_option linter.style.header false

/-!
# Inverse matrices acting on finite families

The algebra equivalence preserves totalized inversion. Only a unit determinant
justifies solving the corresponding affine equation by this inverse.
-/

namespace Matrix

open Filter
noncomputable section

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The shifted inverse solves an affine equation for any source. -/
theorem inv_one_sub_mulVec_eq_add {R : Type*} [CommRing R]
    (M : Matrix n n R) (b : n → R) (hu : IsUnit (1 - M).det) :
    (1 - M)⁻¹ *ᵥ b = b + M *ᵥ ((1 - M)⁻¹ *ᵥ b) := by
  apply sub_eq_iff_eq_add.mp
  simpa only [sub_mulVec, one_mulVec] using
    (show (1 - M) *ᵥ ((1 - M)⁻¹ *ᵥ b) = b by
      rw [mulVec_mulVec, mul_nonsing_inv _ hu, one_mulVec])

/-- Observations annihilating the source agree before and after the action,
including at singular shifts where the totalized inverse is zero. -/
theorem map_mulVec_inv_one_sub_of_map_eq_zero {R V : Type*} [CommRing R]
    [AddCommGroup V] [Module R V] (M : Matrix n n R) (b : n → R)
    (p : (n → R) →ₗ[R] V) (hp : p b = 0) :
    p (M *ᵥ ((1 - M)⁻¹ *ᵥ b)) = p ((1 - M)⁻¹ *ᵥ b) := by
  by_cases h : IsUnit (1 - M).det
  · simpa only [map_add, hp, zero_add] using congrArg p (inv_one_sub_mulVec_eq_add M b h).symm
  · simp only [nonsing_inv_apply_not_isUnit _ h, zero_mulVec, mulVec_zero]

variable {K : Type*} [NontriviallyNormedField K]

/-- Joint convergence of inverse actions with varying matrix and source. -/
theorem tendsto_inv_mulVec {ι : Type*} {l : Filter ι} {M : ι → Matrix n n K}
    {A : Matrix n n K} {v : ι → n → K} {b : n → K}
    (hm : Tendsto M l (nhds A)) (hv : Tendsto v l (nhds b)) (hd : A.det ≠ 0) :
    Tendsto (fun i => (M i)⁻¹ *ᵥ v i) l (nhds (A⁻¹ *ᵥ b)) := by
  have hi := continuousAt_matrix_inv A (by
    rw [Ring.inverse_eq_inv']; exact continuousAt_inv₀ hd)
  have hc : Continuous (fun p : Matrix n n K × (n → K) => p.1 *ᵥ p.2) :=
    continuous_fst.matrix_mulVec continuous_snd
  exact (hc.tendsto (A⁻¹, b)).comp ((hi.tendsto.comp hm).prodMk_nhds hv)

variable [CompleteSpace K]

variable (K n) in
/-- Square matrices acting as continuous endomorphisms of finite families. -/
def toCLMAlgEquiv : Matrix n n K ≃ₐ[K] ((n → K) →L[K] (n → K)) :=
  toLinAlgEquiv'.trans (Module.End.toContinuousLinearMap (n → K))

@[simp] theorem toCLMAlgEquiv_apply (M : Matrix n n K) (b : n → K) :
    toCLMAlgEquiv n K M b = M *ᵥ b := rfl

/-- Both inverses act by zero at singular matrices. -/
theorem inv_mulVec_eq_ringInverse_apply (M : Matrix n n K) (b : n → K) :
    M⁻¹ *ᵥ b = Ring.inverse (toCLMAlgEquiv n K M) b := by
  rw [← map_ringInverse, ← nonsing_inv_eq_ringInverse, toCLMAlgEquiv_apply]

end

end Matrix
