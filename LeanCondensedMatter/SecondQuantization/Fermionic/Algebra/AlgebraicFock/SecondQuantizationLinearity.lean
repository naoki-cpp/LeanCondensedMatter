import Mathlib.Algebra.Algebra.Equiv
import LeanCondensedMatter.SecondQuantization.Fermionic.Algebra.AlgebraicFock.SecondQuantization

set_option linter.style.header false

/-!
# Linearity of fermionic second quantization

The recursive characterization of `dGamma` determines it uniquely on the exterior algebra and makes
the assignment

```text
T ↦ dGamma T
```

complex-linear and natural under linear changes of one-particle coordinates. The proofs use
basis-independent induction on the exterior algebra generators.
-/

namespace SecondQuantization
namespace Fermionic
namespace AlgebraicFock

variable (𝓗₁ : Type*) [AddCommGroup 𝓗₁] [Module ℂ 𝓗₁]

/-- Second quantization is additive in the one-particle operator. -/
private theorem dGamma_add (S T : 𝓗₁ →ₗ[ℂ] 𝓗₁) :
    dGamma 𝓗₁ (S + T) = dGamma 𝓗₁ S + dGamma 𝓗₁ T := by
  apply LinearMap.ext
  intro Ψ
  change dGamma 𝓗₁ (S + T) Ψ = dGamma 𝓗₁ S Ψ + dGamma 𝓗₁ T Ψ
  induction Ψ using CliffordAlgebra.left_induction with
  | algebraMap c => simp
  | add x y hx hy =>
      simp only [map_add]
      rw [hx, hy]
      abel
  | ι_mul x f hx =>
      change dGamma 𝓗₁ (S + T) (oneParticle 𝓗₁ f * x) =
        dGamma 𝓗₁ S (oneParticle 𝓗₁ f * x) +
          dGamma 𝓗₁ T (oneParticle 𝓗₁ f * x)
      rw [dGamma_oneParticle_mul, dGamma_oneParticle_mul, dGamma_oneParticle_mul]
      simp only [LinearMap.add_apply, map_add, add_mul, mul_add, hx]
      abel

/-- Second quantization commutes with complex scalar multiplication. -/
private theorem dGamma_smul (c : ℂ) (T : 𝓗₁ →ₗ[ℂ] 𝓗₁) :
    dGamma 𝓗₁ (c • T) = c • dGamma 𝓗₁ T := by
  apply LinearMap.ext
  intro Ψ
  change dGamma 𝓗₁ (c • T) Ψ = c • dGamma 𝓗₁ T Ψ
  induction Ψ using CliffordAlgebra.left_induction with
  | algebraMap r => simp
  | add x y hx hy => simp [map_add, hx, hy, smul_add]
  | ι_mul x f hx =>
      change dGamma 𝓗₁ (c • T) (oneParticle 𝓗₁ f * x) =
        c • dGamma 𝓗₁ T (oneParticle 𝓗₁ f * x)
      rw [dGamma_oneParticle_mul, dGamma_oneParticle_mul]
      simp [hx, smul_add]

/-- The basis-independent second-quantization construction as a linear map between endomorphism
spaces. -/
noncomputable def dGammaLinear :
    (𝓗₁ →ₗ[ℂ] 𝓗₁) →ₗ[ℂ]
      (AlgebraicFock 𝓗₁ →ₗ[ℂ] AlgebraicFock 𝓗₁) where
  toFun := dGamma 𝓗₁
  map_add' := dGamma_add 𝓗₁
  map_smul' := dGamma_smul 𝓗₁

@[simp]
theorem dGammaLinear_apply (T : 𝓗₁ →ₗ[ℂ] 𝓗₁) :
    dGammaLinear 𝓗₁ T = dGamma 𝓗₁ T :=
  rfl


/-! ## Naturality under one-particle linear maps -/

variable {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]

/-- A one-particle intertwiner lifts through the exterior algebra to an intertwiner of the
second-quantized operators, without finite-dimensionality or invertibility assumptions. -/
theorem map_dGamma (f : V →ₗ[ℂ] W) (T : V →ₗ[ℂ] V) (S : W →ₗ[ℂ] W)
    (h : ∀ v, f (T v) = S (f v)) (Ψ : AlgebraicFock V) :
    ExteriorAlgebra.map f (dGamma V T Ψ) = dGamma W S (ExteriorAlgebra.map f Ψ) := by
  induction Ψ using CliffordAlgebra.left_induction with
  | algebraMap c => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | ι_mul x v hx =>
      change ExteriorAlgebra.map f (dGamma V T (oneParticle V v * x)) =
        dGamma W S (ExteriorAlgebra.map f (oneParticle V v * x))
      simp [dGamma_oneParticle_mul, oneParticle, h, hx]

/-- Changing one-particle coordinates before second quantization agrees with changing the
exterior-Fock coordinates after second quantization. The inverse maps are the existing
`ExteriorAlgebra.map` applied to the two directions of the linear equivalence. -/
theorem map_dGamma_conj (e : V ≃ₗ[ℂ] W) (T : V →ₗ[ℂ] V) (Ψ : AlgebraicFock W) :
    ExteriorAlgebra.map e.toLinearMap
        (dGamma V T (ExteriorAlgebra.map e.symm.toLinearMap Ψ)) =
      dGamma W (e.conjAlgEquiv ℂ T) Ψ := by
  have hcomp : e.toLinearMap.comp e.symm.toLinearMap = LinearMap.id := by
    ext w
    exact e.apply_symm_apply w
  have hcancel : ExteriorAlgebra.map e.toLinearMap
      (ExteriorAlgebra.map e.symm.toLinearMap Ψ) = Ψ := by
    have hmap := congrArg (fun F : AlgebraicFock W →ₐ[ℂ] AlgebraicFock W => F Ψ)
      (ExteriorAlgebra.map_comp_map e.symm.toLinearMap e.toLinearMap)
    simpa only [AlgHom.comp_apply, hcomp, ExteriorAlgebra.map_id, AlgHom.id_apply] using hmap
  have hintertwine (v : V) : e.toLinearMap (T v) = (e.conjAlgEquiv ℂ T) (e.toLinearMap v) := by
    change e (T v) = e (T (e.symm (e v)))
    rw [e.symm_apply_apply]
  have h := map_dGamma e.toLinearMap T (e.conjAlgEquiv ℂ T) hintertwine
    (ExteriorAlgebra.map e.symm.toLinearMap Ψ)
  rw [hcancel] at h
  exact h

end AlgebraicFock
end Fermionic
end SecondQuantization
