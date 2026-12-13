import LeanCondensedMatter.SecondQuantization.Fermionic.Algebra.AlgebraicFock.Creation
import Mathlib.LinearAlgebra.CliffordAlgebra.Fold
import Mathlib.LinearAlgebra.ExteriorAlgebra.Basis
import Mathlib.LinearAlgebra.Eigenspace.Basic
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
bracket of endomorphisms. The recursion uses the existing linear creation field, precomposed with
standard product projections. It implements the additive second quantization acting as the sum of
one-particle operators on each particle sector; compare *Effective Dynamics of Extended Fermi
Gases in the High-Density Regime*, https://doi.org/10.1007/s00220-023-04677-x. This is not the
multiplicative lift `ExteriorAlgebra.map`.
-/

namespace SecondQuantization
namespace Fermionic
namespace AlgebraicFock

variable (𝓗₁ : Type*) [AddCommGroup 𝓗₁] [Module ℂ 𝓗₁]

/-- The bilinear recursion step used to extend a one-particle operator to the exterior algebra. -/
private noncomputable def secondQuantizationStep (T : 𝓗₁ →ₗ[ℂ] 𝓗₁) :
    𝓗₁ →ₗ[ℂ]
      (AlgebraicFock 𝓗₁ × AlgebraicFock 𝓗₁ →ₗ[ℂ] AlgebraicFock 𝓗₁) :=
  let F := AlgebraicFock 𝓗₁
  let precomp := LinearMap.llcomp ℂ (F × F) F F
  ((precomp.flip (LinearMap.fst ℂ F F)).comp ((create 𝓗₁).comp T)) +
    (precomp.flip (LinearMap.snd ℂ F F)).comp (create 𝓗₁)

@[simp]
private theorem secondQuantizationStep_apply (T : 𝓗₁ →ₗ[ℂ] 𝓗₁) (f : 𝓗₁)
    (x dx : AlgebraicFock 𝓗₁) :
    secondQuantizationStep 𝓗₁ T f (x, dx) =
      oneParticle 𝓗₁ (T f) * x + oneParticle 𝓗₁ f * dx :=
  rfl

/-- The recursion step respects the exterior relation, as required by `CliffordAlgebra.foldr'`. -/
private theorem secondQuantizationStep_fold_condition (T : 𝓗₁ →ₗ[ℂ] 𝓗₁) (f : 𝓗₁)
    (x dx : AlgebraicFock 𝓗₁) :
    secondQuantizationStep 𝓗₁ T f
        (CliffordAlgebra.ι (0 : QuadraticForm ℂ 𝓗₁) f * x,
          secondQuantizationStep 𝓗₁ T f (x, dx)) =
      (0 : QuadraticForm ℂ 𝓗₁) f • dx := by
  have hzero : (0 : QuadraticForm ℂ 𝓗₁) f • dx = 0 := by simp
  rw [hzero]
  change secondQuantizationStep 𝓗₁ T f
    (oneParticle 𝓗₁ f * x, secondQuantizationStep 𝓗₁ T f (x, dx)) = 0
  simp only [secondQuantizationStep_apply, mul_add, ← mul_assoc]
  have hcar :
      oneParticle 𝓗₁ (T f) * oneParticle 𝓗₁ f +
        oneParticle 𝓗₁ f * oneParticle 𝓗₁ (T f) = 0 := by
    simpa only [oneParticle] using
      (ExteriorAlgebra.ι_add_mul_swap (R := ℂ) (T f) f)
  rw [← add_assoc, ← add_mul, hcar, zero_mul]
  simp [oneParticle]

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
  simpa [dGamma, oneParticle] using
    (CliffordAlgebra.foldr'_ι
      (Q := (0 : QuadraticForm ℂ 𝓗₁))
      (secondQuantizationStep 𝓗₁ T) (secondQuantizationStep_fold_condition 𝓗₁ T)
      (0 : AlgebraicFock 𝓗₁) f)

/-- The defining Leibniz rule of `dΓ(T)` on a left one-particle wedge. -/
theorem dGamma_oneParticle_mul (T : 𝓗₁ →ₗ[ℂ] 𝓗₁) (f : 𝓗₁)
    (Ψ : AlgebraicFock 𝓗₁) :
    dGamma 𝓗₁ T (oneParticle 𝓗₁ f * Ψ) =
      oneParticle 𝓗₁ (T f) * Ψ + oneParticle 𝓗₁ f * dGamma 𝓗₁ T Ψ := by
  simpa [dGamma, oneParticle] using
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
      simp only [map_add, ← hx, ← hy]
      abel
  | ι_mul x f hx =>
      change
        dGamma 𝓗₁ S (dGamma 𝓗₁ T (oneParticle 𝓗₁ f * x)) -
            dGamma 𝓗₁ T (dGamma 𝓗₁ S (oneParticle 𝓗₁ f * x)) =
          dGamma 𝓗₁ (⁅S, T⁆) (oneParticle 𝓗₁ f * x)
      simp only [dGamma_oneParticle_mul, map_add, ← hx]
      simp only [LieRing.of_associative_ring_bracket, Module.End.mul_eq_comp,
        LinearMap.sub_apply, LinearMap.comp_apply, map_sub, sub_mul, mul_sub]
      abel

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

/-- On a homogeneous exterior power, the total number operator acts by its degree. -/
theorem exteriorPower_le_eigenspace_totalNumberOperator (n : ℕ) :
    (⋀[ℂ]^n 𝓗₁) ≤ Module.End.eigenspace (totalNumberOperator 𝓗₁) (n : ℂ) := by
  rw [← ExteriorAlgebra.ιMulti_span_fixedDegree]
  apply Submodule.span_le.mpr
  rintro _ ⟨v, rfl⟩
  rw [Module.End.mem_eigenspace_iff]
  induction n with
  | zero =>
      rw [ExteriorAlgebra.ιMulti_zero_apply]
      simpa [vacuum] using totalNumberOperator_vacuum 𝓗₁
  | succ n ih =>
      rw [ExteriorAlgebra.ιMulti_succ_apply]
      change dGamma 𝓗₁ LinearMap.id
          (oneParticle 𝓗₁ (v 0) * ExteriorAlgebra.ιMulti ℂ n (Matrix.vecTail v)) = _
      rw [dGamma_oneParticle_mul, LinearMap.id_apply]
      change oneParticle 𝓗₁ (v 0) * ExteriorAlgebra.ιMulti ℂ n (Matrix.vecTail v) +
        oneParticle 𝓗₁ (v 0) *
          totalNumberOperator 𝓗₁ (ExteriorAlgebra.ιMulti ℂ n (Matrix.vecTail v)) = _
      rw [ih (Matrix.vecTail v), mul_smul_comm, Nat.cast_succ, add_smul, one_smul, add_comm]

/-- The homogeneous exterior power is exactly the number-operator eigenspace at its degree.
The proof uses the native graded direct sum; no choice of mode basis or finite-dimensionality
assumption is needed. -/
theorem eigenspace_totalNumberOperator_eq_exteriorPower (n : ℕ) :
    Module.End.eigenspace (totalNumberOperator 𝓗₁) (n : ℂ) = ⋀[ℂ]^n 𝓗₁ := by
  classical
  let G : ℕ → Submodule ℂ (AlgebraicFock 𝓗₁) := fun k => ⋀[ℂ]^k 𝓗₁
  change Module.End.eigenspace (totalNumberOperator 𝓗₁) (n : ℂ) = G n
  have hgrade (k : ℕ) (y : G k) :
      totalNumberOperator 𝓗₁ (y : AlgebraicFock 𝓗₁) =
        (k : ℂ) • (y : AlgebraicFock 𝓗₁) :=
    Module.End.mem_eigenspace_iff.mp
      (exteriorPower_le_eigenspace_totalNumberOperator 𝓗₁ k y.property)
  have hcomponent (y : AlgebraicFock 𝓗₁) (k : ℕ) :
      (DirectSum.decompose G (totalNumberOperator 𝓗₁ y) k : AlgebraicFock 𝓗₁) =
        (k : ℂ) • (DirectSum.decompose G y k : AlgebraicFock 𝓗₁) := by
    induction y using DirectSum.Decomposition.inductionOn G with
    | zero => simp
    | add x y hx hy =>
        simp only [map_add, DirectSum.decompose_add, DFinsupp.add_apply,
          Submodule.coe_add, smul_add, hx, hy]
    | @homogeneous j y =>
        rw [hgrade j y, DirectSum.decompose_smul, DirectSum.smul_apply,
          Submodule.coe_smul]
        by_cases hj : j = k
        · subst j
          rfl
        · rw [DirectSum.decompose_of_mem_ne G y.property hj]
          simp
  apply le_antisymm _ (exteriorPower_le_eigenspace_totalNumberOperator 𝓗₁ n)
  intro x hx
  rw [Module.End.mem_eigenspace_iff] at hx
  have hzero (k : ℕ) (hk : k ≠ n) :
      (DirectSum.decompose G x k : AlgebraicFock 𝓗₁) = 0 := by
    have hc := hcomponent x k
    rw [hx, DirectSum.decompose_smul, DirectSum.smul_apply, Submodule.coe_smul] at hc
    have hkn : (k : ℂ) ≠ (n : ℂ) := by exact_mod_cast hk
    have hz : ((k : ℂ) - (n : ℂ)) •
        (DirectSum.decompose G x k : AlgebraicFock 𝓗₁) = 0 := by
      rw [sub_smul, hc, sub_self]
    exact (smul_eq_zero.mp hz).resolve_left (sub_ne_zero.mpr hkn)
  rw [← DirectSum.sum_support_decompose G x]
  apply Submodule.sum_mem
  intro k _
  by_cases hk : k = n
  · subst k
    exact (DirectSum.decompose G x n).property
  · rw [hzero k hk]
    exact Submodule.zero_mem _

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
