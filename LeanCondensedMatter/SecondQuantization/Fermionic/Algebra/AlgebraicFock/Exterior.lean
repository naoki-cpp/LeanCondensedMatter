import Mathlib.Basic.Complex.Basic
import Mathlib.LinearAlgebra.ExteriorAlgebra.Basic
import Mathlib.Algebra.Algebra.Bilinear

set_option linter.style.header false

/-!
# Algebraic exterior Fock space and fermionic creation

The fermionic algebraic Fock space over a complex vector space is its exterior algebra.
Its scalar unit is the vacuum, the canonical degree-one embedding supplies one-particle states,
and creation by a vector is left exterior multiplication. The exterior relations give the
creation-creation CAR without choosing a basis.

Compare Dereziński, arXiv:math-ph/0511030, §§5.3–5.4 and §5.7 Theorem 17(2) for the
finite-particle exterior product and its CAR. The construction here does not require a Hilbert
space or finite dimension, and does not identify the algebraic sum with its Hilbert completion.
-/

namespace SecondQuantization
namespace Fermionic

variable (𝓗₁ : Type*) [AddCommGroup 𝓗₁] [Module ℂ 𝓗₁]

/-- The basis-independent algebraic fermionic Fock space over the one-particle space `𝓗₁`.

Every element is a finite algebraic combination of finite wedge products. This is not the completed
Hilbert direct sum and carries no claim that general second-quantized Hamiltonians are bounded. -/
abbrev AlgebraicFock := ExteriorAlgebra ℂ 𝓗₁

namespace AlgebraicFock

/-- The Fock vacuum, represented by the multiplicative unit of the exterior algebra. -/
def vacuum : AlgebraicFock 𝓗₁ := 1

/-- The canonical basis-independent embedding of one-particle states into Fock space. -/
abbrev oneParticle : 𝓗₁ →ₗ[ℂ] AlgebraicFock 𝓗₁ :=
  ExteriorAlgebra.ι ℂ

/-- The smeared fermionic creation field, bundled as the canonical complex-linear map from
one-particle vectors to left-multiplication endomorphisms of algebraic Fock space. -/
noncomputable def create :
    𝓗₁ →ₗ[ℂ] (AlgebraicFock 𝓗₁ →ₗ[ℂ] AlgebraicFock 𝓗₁) :=
  (Algebra.lmul ℂ (AlgebraicFock 𝓗₁)).toLinearMap.comp (oneParticle 𝓗₁)

@[simp]
theorem create_apply (f : 𝓗₁) (Ψ : AlgebraicFock 𝓗₁) :
    create 𝓗₁ f Ψ = oneParticle 𝓗₁ f * Ψ :=
  rfl

/-- Exterior transport intertwines creation for any one-particle linear map. -/
theorem map_create_apply
    {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    (f : V →ₗ[ℂ] W) (v : V) (x : AlgebraicFock V) :
    ExteriorAlgebra.map f (create V v x) =
      create W (f v) (ExteriorAlgebra.map f x) := by
  simp only [create_apply, oneParticle, map_mul, ExteriorAlgebra.map_apply_ι]

/-- Two smeared creation operators satisfy the creation-creation CAR. -/
theorem create_comp_add_swap (f g : 𝓗₁) :
    create 𝓗₁ f * create 𝓗₁ g +
      create 𝓗₁ g * create 𝓗₁ f = 0 := by
  simpa only [create, LinearMap.comp_apply, AlgHom.toLinearMap_apply,
    oneParticle, map_add, map_mul, map_zero, Module.End.mul_eq_comp] using
    congrArg (Algebra.lmul ℂ (AlgebraicFock 𝓗₁))
      (ExteriorAlgebra.ι_add_mul_swap (R := ℂ) f g)

/-- Creating twice in the same one-particle state gives zero. -/
@[simp]
theorem create_comp_self (f : 𝓗₁) :
    create 𝓗₁ f * create 𝓗₁ f = 0 := by
  simpa only [create, LinearMap.comp_apply, AlgHom.toLinearMap_apply] using
    ExteriorAlgebra.comp_ι_sq_zero (Algebra.lmul ℂ (AlgebraicFock 𝓗₁)) f

end AlgebraicFock
end Fermionic
end SecondQuantization
