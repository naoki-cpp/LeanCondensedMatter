import Mathlib.LinearAlgebra.Eigenspace.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank

set_option linter.style.header false

/-!
# Eigenspaces under linear equivalence
-/

namespace Module.End

variable {K V W : Type*} [Field K] [AddCommGroup V] [Module K V]
  [AddCommGroup W] [Module K W]

/-- Conjugation by a linear equivalence transports eigenspaces. -/
theorem eigenspace_conj (e : V ≃ₗ[K] W) (T : Module.End K V) (μ : K) :
    eigenspace (e.conj T) μ = Submodule.map e.toLinearMap (eigenspace T μ) := by
  ext x
  rw [Submodule.mem_map_equiv, mem_eigenspace_iff, mem_eigenspace_iff,
    LinearEquiv.conj_apply_apply]
  calc
    e (T (e.symm x)) = μ • x ↔ e (T (e.symm x)) = e (μ • e.symm x) := by
      rw [map_smul, e.apply_symm_apply]
    _ ↔ T (e.symm x) = μ • e.symm x := e.injective.eq_iff

/-- Finite multiplicity is preserved under a change of coordinates. -/
theorem finite_eigenspace_conj (e : V ≃ₗ[K] W) (T : Module.End K V) (μ : K)
    [Module.Finite K (eigenspace T μ)] :
    Module.Finite K (eigenspace (e.conj T) μ) := by
  rw [eigenspace_conj]
  infer_instance

/-- Conjugate endomorphisms have eigenspaces of equal dimension. -/
theorem finrank_eigenspace_conj (e : V ≃ₗ[K] W) (T : Module.End K V) (μ : K)
    [_hfin : Module.Finite K (eigenspace T μ)] :
    Module.finrank K (eigenspace (e.conj T) μ) =
      Module.finrank K (eigenspace T μ) := by
  letI := finite_eigenspace_conj e T μ
  rw [eigenspace_conj]
  exact e.finrank_map_eq _

end Module.End
