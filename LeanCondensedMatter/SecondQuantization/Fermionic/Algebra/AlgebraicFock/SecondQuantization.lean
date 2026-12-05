import LeanCondensedMatter.SecondQuantization.Fermionic.Algebra.AlgebraicFock.Creation
import Mathlib.LinearAlgebra.CliffordAlgebra.Fold
import Mathlib.Algebra.Algebra.Equiv
import Mathlib.Algebra.Lie.OfAssociative
import Mathlib.Tactic.Abel

set_option linter.style.header false

/-!
# Basis-independent fermionic second quantization

A one-particle linear operator `T : 𝓗₁ →ₗ[ℂ] 𝓗₁` induces the degree-preserving operator `dΓ(T)`
on the algebraic finite-particle Fock space. It is characterized recursively by

```text
dΓ(T) 1 = 0,
dΓ(T) (f ∧ Ψ) = Tf ∧ Ψ + f ∧ dΓ(T) Ψ.
```

The construction uses `CliffordAlgebra.foldr'` at the zero quadratic form, so it is independent of
a basis and requires no finite-dimensionality, inner product, completion, or boundedness assumption.
The construction is complex-linear, natural under one-particle intertwiners, and preserves the Lie
bracket of endomorphisms.
-/

namespace SecondQuantization
namespace Fermionic
namespace AlgebraicFock

variable (𝓗₁ : Type*) [AddCommGroup 𝓗₁] [Module ℂ 𝓗₁]

/-- The bilinear recursion step used to extend a one-particle operator to the exterior algebra. -/
private noncomputable def secondQuantizationStep (T : 𝓗₁ →ₗ[ℂ] 𝓗₁) :
    𝓗₁ →ₗ[ℂ]
      (AlgebraicFock 𝓗₁ × AlgebraicFock 𝓗₁ →ₗ[ℂ] AlgebraicFock 𝓗₁) where
  toFun f :=
    { toFun := fun xdx =>
        oneParticle 𝓗₁ (T f) * xdx.1 + oneParticle 𝓗₁ f * xdx.2
      map_add' := by
        intro x y
        change
          oneParticle 𝓗₁ (T f) * (x.1 + y.1) +
              oneParticle 𝓗₁ f * (x.2 + y.2) =
            (oneParticle 𝓗₁ (T f) * x.1 + oneParticle 𝓗₁ f * x.2) +
              (oneParticle 𝓗₁ (T f) * y.1 + oneParticle 𝓗₁ f * y.2)
        simp only [mul_add]
        abel
      map_smul' := by
        intro c x
        change
          oneParticle 𝓗₁ (T f) * (c • x.1) + oneParticle 𝓗₁ f * (c • x.2) =
            c • (oneParticle 𝓗₁ (T f) * x.1 + oneParticle 𝓗₁ f * x.2)
        simp [smul_add] }
  map_add' := by
    intro f g
    apply LinearMap.ext
    intro xdx
    change
      oneParticle 𝓗₁ (T (f + g)) * xdx.1 + oneParticle 𝓗₁ (f + g) * xdx.2 =
        (oneParticle 𝓗₁ (T f) * xdx.1 + oneParticle 𝓗₁ f * xdx.2) +
          (oneParticle 𝓗₁ (T g) * xdx.1 + oneParticle 𝓗₁ g * xdx.2)
    simp only [map_add, add_mul]
    abel
  map_smul' := by
    intro c f
    apply LinearMap.ext
    intro xdx
    change
      oneParticle 𝓗₁ (T (c • f)) * xdx.1 + oneParticle 𝓗₁ (c • f) * xdx.2 =
        c • (oneParticle 𝓗₁ (T f) * xdx.1 + oneParticle 𝓗₁ f * xdx.2)
    simp [smul_add]

@[simp]
private theorem secondQuantizationStep_apply (T : 𝓗₁ →ₗ[ℂ] 𝓗₁) (f : 𝓗₁)
    (x dx : AlgebraicFock 𝓗₁) :
    secondQuantizationStep 𝓗₁ T f (x, dx) =
      oneParticle 𝓗₁ (T f) * x + oneParticle 𝓗₁ f * dx :=
  rfl

/-- The recursion step respects the exterior relation `f ∧ f = 0`. -/
private theorem secondQuantizationStep_square (T : 𝓗₁ →ₗ[ℂ] 𝓗₁) (f : 𝓗₁)
    (x dx : AlgebraicFock 𝓗₁) :
    secondQuantizationStep 𝓗₁ T f
        (oneParticle 𝓗₁ f * x, secondQuantizationStep 𝓗₁ T f (x, dx)) = 0 := by
  simp only [secondQuantizationStep_apply, mul_add, ← mul_assoc]
  have hcar :
      oneParticle 𝓗₁ (T f) * oneParticle 𝓗₁ f +
        oneParticle 𝓗₁ f * oneParticle 𝓗₁ (T f) = 0 := by
    simpa only [oneParticle] using
      (ExteriorAlgebra.ι_add_mul_swap (R := ℂ) (T f) f)
  rw [← add_assoc, ← add_mul, hcar, zero_mul]
  simp [oneParticle]

/-- The exact compatibility condition required by `CliffordAlgebra.foldr'` at the zero quadratic
form. -/
private theorem secondQuantizationStep_fold_condition (T : 𝓗₁ →ₗ[ℂ] 𝓗₁) (f : 𝓗₁)
    (x dx : AlgebraicFock 𝓗₁) :
    secondQuantizationStep 𝓗₁ T f
        (CliffordAlgebra.ι (0 : QuadraticForm ℂ 𝓗₁) f * x,
          secondQuantizationStep 𝓗₁ T f (x, dx)) =
      (0 : QuadraticForm ℂ 𝓗₁) f • dx := by
  simpa [oneParticle] using secondQuantizationStep_square 𝓗₁ T f x dx

/-- The algebraic second quantization `dΓ(T)` of a one-particle linear operator `T`.

It acts on each finite wedge by applying `T` in every slot and summing the results. -/
noncomputable def dGamma (T : 𝓗₁ →ₗ[ℂ] 𝓗₁) :
    AlgebraicFock 𝓗₁ →ₗ[ℂ] AlgebraicFock 𝓗₁ :=
  CliffordAlgebra.foldr' (0 : QuadraticForm ℂ 𝓗₁)
    (secondQuantizationStep 𝓗₁ T) (secondQuantizationStep_fold_condition 𝓗₁ T)
    (0 : AlgebraicFock 𝓗₁)

/-- Second quantization vanishes on every scalar (zero-particle) state. -/
@[simp]
theorem dGamma_algebraMap (T : 𝓗₁ →ₗ[ℂ] 𝓗₁) (c : ℂ) :
    dGamma 𝓗₁ T (algebraMap ℂ (AlgebraicFock 𝓗₁) c) = 0 := by
  simpa [dGamma] using
    (CliffordAlgebra.foldr'_algebraMap
      (Q := (0 : QuadraticForm ℂ 𝓗₁))
      (secondQuantizationStep 𝓗₁ T) (secondQuantizationStep_fold_condition 𝓗₁ T)
      (0 : AlgebraicFock 𝓗₁) c)

/-- Second quantization kills the vacuum. -/
@[simp]
theorem dGamma_vacuum (T : 𝓗₁ →ₗ[ℂ] 𝓗₁) :
    dGamma 𝓗₁ T (vacuum 𝓗₁) = 0 := by
  simpa only [vacuum, map_one] using dGamma_algebraMap 𝓗₁ T 1

/-- On a one-particle state, `dΓ(T)` agrees with `T`. -/
@[simp]
theorem dGamma_oneParticle (T : 𝓗₁ →ₗ[ℂ] 𝓗₁) (f : 𝓗₁) :
    dGamma 𝓗₁ T (oneParticle 𝓗₁ f) = oneParticle 𝓗₁ (T f) := by
  simpa [dGamma, oneParticle, secondQuantizationStep] using
    (CliffordAlgebra.foldr'_ι
      (Q := (0 : QuadraticForm ℂ 𝓗₁))
      (secondQuantizationStep 𝓗₁ T) (secondQuantizationStep_fold_condition 𝓗₁ T)
      (0 : AlgebraicFock 𝓗₁) f)

/-- The defining Leibniz rule of `dΓ(T)` on a left one-particle wedge. -/
theorem dGamma_oneParticle_mul (T : 𝓗₁ →ₗ[ℂ] 𝓗₁) (f : 𝓗₁)
    (Ψ : AlgebraicFock 𝓗₁) :
    dGamma 𝓗₁ T (oneParticle 𝓗₁ f * Ψ) =
      oneParticle 𝓗₁ (T f) * Ψ + oneParticle 𝓗₁ f * dGamma 𝓗₁ T Ψ := by
  simpa [dGamma, oneParticle, secondQuantizationStep] using
    (CliffordAlgebra.foldr'_ι_mul
      (Q := (0 : QuadraticForm ℂ 𝓗₁))
      (secondQuantizationStep 𝓗₁ T) (secondQuantizationStep_fold_condition 𝓗₁ T)
      (0 : AlgebraicFock 𝓗₁) f Ψ)

/-! ## Linearity and naturality -/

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

/-! ## Lie algebra functoriality -/

section Lie

attribute [local instance 100] LieRing.ofAssociativeRing

private theorem dGamma_lie_raw (S T : 𝓗₁ →ₗ[ℂ] 𝓗₁) :
    ⁅dGamma 𝓗₁ S, dGamma 𝓗₁ T⁆ =
      dGamma 𝓗₁ (⁅S, T⁆) := by
  apply LinearMap.ext
  intro Ψ
  change
    dGamma 𝓗₁ S (dGamma 𝓗₁ T Ψ) - dGamma 𝓗₁ T (dGamma 𝓗₁ S Ψ) =
      dGamma 𝓗₁ (⁅S, T⁆) Ψ
  induction Ψ using CliffordAlgebra.left_induction with
  | algebraMap c => simp
  | add x y hx hy =>
      simp only [map_add]
      calc
        dGamma 𝓗₁ S (dGamma 𝓗₁ T x) + dGamma 𝓗₁ S (dGamma 𝓗₁ T y) -
              (dGamma 𝓗₁ T (dGamma 𝓗₁ S x) + dGamma 𝓗₁ T (dGamma 𝓗₁ S y)) =
            (dGamma 𝓗₁ S (dGamma 𝓗₁ T x) - dGamma 𝓗₁ T (dGamma 𝓗₁ S x)) +
              (dGamma 𝓗₁ S (dGamma 𝓗₁ T y) - dGamma 𝓗₁ T (dGamma 𝓗₁ S y)) := by
          abel
        _ = dGamma 𝓗₁ (⁅S, T⁆) x +
              dGamma 𝓗₁ (⁅S, T⁆) y := by
          rw [hx, hy]
  | ι_mul x f hx =>
      change
        dGamma 𝓗₁ S (dGamma 𝓗₁ T (oneParticle 𝓗₁ f * x)) -
            dGamma 𝓗₁ T (dGamma 𝓗₁ S (oneParticle 𝓗₁ f * x)) =
          dGamma 𝓗₁ (⁅S, T⁆) (oneParticle 𝓗₁ f * x)
      calc
        dGamma 𝓗₁ S (dGamma 𝓗₁ T (oneParticle 𝓗₁ f * x)) -
              dGamma 𝓗₁ T (dGamma 𝓗₁ S (oneParticle 𝓗₁ f * x)) =
            (oneParticle 𝓗₁ (S (T f)) * x +
                oneParticle 𝓗₁ (T f) * dGamma 𝓗₁ S x +
              (oneParticle 𝓗₁ (S f) * dGamma 𝓗₁ T x +
                oneParticle 𝓗₁ f * dGamma 𝓗₁ S (dGamma 𝓗₁ T x))) -
            (oneParticle 𝓗₁ (T (S f)) * x +
                oneParticle 𝓗₁ (S f) * dGamma 𝓗₁ T x +
              (oneParticle 𝓗₁ (T f) * dGamma 𝓗₁ S x +
                oneParticle 𝓗₁ f * dGamma 𝓗₁ T (dGamma 𝓗₁ S x))) := by
          rw [dGamma_oneParticle_mul, dGamma_oneParticle_mul]
          rw [map_add, map_add]
          rw [dGamma_oneParticle_mul, dGamma_oneParticle_mul,
            dGamma_oneParticle_mul, dGamma_oneParticle_mul]
        _ = oneParticle 𝓗₁ (S (T f) - T (S f)) * x +
              oneParticle 𝓗₁ f *
                (dGamma 𝓗₁ S (dGamma 𝓗₁ T x) -
                  dGamma 𝓗₁ T (dGamma 𝓗₁ S x)) := by
          rw [map_sub, sub_mul, mul_sub]
          abel
        _ = oneParticle 𝓗₁ (S (T f) - T (S f)) * x +
              oneParticle 𝓗₁ f * dGamma 𝓗₁ (⁅S, T⁆) x := by
          rw [hx]
        _ = dGamma 𝓗₁ (⁅S, T⁆) (oneParticle 𝓗₁ f * x) := by
          rw [dGamma_oneParticle_mul]
          simp [LieRing.of_associative_ring_bracket, Module.End.mul_apply]

/-- Fermionic second quantization as a Lie algebra homomorphism between endomorphism algebras. -/
noncomputable def dGammaLieHom :
    (𝓗₁ →ₗ[ℂ] 𝓗₁) →ₗ⁅ℂ⁆
      (AlgebraicFock 𝓗₁ →ₗ[ℂ] AlgebraicFock 𝓗₁) where
  toLinearMap := dGammaLinear 𝓗₁
  map_lie' := by
    intro S T
    simpa [LieRing.of_associative_ring_bracket, Module.End.mul_eq_comp] using
      (dGamma_lie_raw 𝓗₁ S T).symm

@[simp]
theorem dGammaLieHom_apply (T : 𝓗₁ →ₗ[ℂ] 𝓗₁) :
    dGammaLieHom 𝓗₁ T = dGamma 𝓗₁ T :=
  rfl

/-- Second quantization preserves ordinary commutators. -/
theorem dGamma_lie (S T : 𝓗₁ →ₗ[ℂ] 𝓗₁) :
    ⁅dGamma 𝓗₁ S, dGamma 𝓗₁ T⁆ =
      dGamma 𝓗₁ (⁅S, T⁆) := by
  simpa [LieRing.of_associative_ring_bracket, Module.End.mul_eq_comp] using
    (LieHom.map_lie (dGammaLieHom 𝓗₁) S T).symm

/-- The algebraic total particle-number operator, identified as `dGamma id`.

On the completed full Fock space this operator is generally unbounded; here it is only an
algebraic endomorphism of the finite-particle exterior algebra. -/
noncomputable def totalNumberOperator :
    AlgebraicFock 𝓗₁ →ₗ[ℂ] AlgebraicFock 𝓗₁ :=
  dGamma 𝓗₁ LinearMap.id

@[simp]
theorem totalNumberOperator_vacuum :
    totalNumberOperator 𝓗₁ (vacuum 𝓗₁) = 0 := by
  simp [totalNumberOperator]

@[simp]
theorem totalNumberOperator_oneParticle (f : 𝓗₁) :
    totalNumberOperator 𝓗₁ (oneParticle 𝓗₁ f) = oneParticle 𝓗₁ f := by
  simp [totalNumberOperator]

/-- Every second-quantized one-particle operator commutes with total particle number. -/
theorem totalNumberOperator_commutes_dGamma (T : 𝓗₁ →ₗ[ℂ] 𝓗₁) :
    ⁅totalNumberOperator 𝓗₁, dGamma 𝓗₁ T⁆ = 0 := by
  rw [totalNumberOperator, dGamma_lie]
  have h : ⁅(LinearMap.id : 𝓗₁ →ₗ[ℂ] 𝓗₁), T⁆ = 0 := by
    apply LinearMap.ext
    intro f
    simp [LieRing.of_associative_ring_bracket, Module.End.mul_eq_comp]
  rw [h]
  exact (dGammaLinear 𝓗₁).map_zero

end Lie

end AlgebraicFock
end Fermionic
end SecondQuantization
