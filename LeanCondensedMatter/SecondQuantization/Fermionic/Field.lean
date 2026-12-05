import LeanCondensedMatter.SecondQuantization.Fermionic.Algebra.AlgebraicFock.SecondQuantization
import LeanCondensedMatter.Math.OperatorTheory.FunctionSpace.L2Multiplication

set_option linter.style.header false

/-!
# Fermionic charge density

A linear family of one-particle observables `M` determines the smeared charge density
`ρ(f) = q dΓ(M f)` on algebraic Fock space. The general construction requires no concrete
position-space representation. Bounded multipliers on complex `L²(μ)` provide the continuum
realization, with smearing functions in `L∞(μ, ℂ)`.
-/

namespace SecondQuantization
namespace Fermionic
namespace Field

variable {Test : Type*} [AddCommGroup Test] [Module ℂ Test]
variable (𝓗₁ : Type*) [AddCommGroup 𝓗₁] [Module ℂ 𝓗₁]

/-- The smeared many-particle charge density induced by a linear family `M` of one-particle density
observables.

The result is linear in the smearing observable. -/
noncomputable def chargeDensity (q : ℂ)
    (M : Test →ₗ[ℂ] (𝓗₁ →ₗ[ℂ] 𝓗₁)) :
    Test →ₗ[ℂ]
      (AlgebraicFock 𝓗₁ →ₗ[ℂ] AlgebraicFock 𝓗₁) :=
  q • (AlgebraicFock.dGammaLinear 𝓗₁).comp M

@[simp]
theorem chargeDensity_apply (q : ℂ)
    (M : Test →ₗ[ℂ] (𝓗₁ →ₗ[ℂ] 𝓗₁)) (f : Test) :
    chargeDensity 𝓗₁ q M f = q • AlgebraicFock.dGamma 𝓗₁ (M f) :=
  rfl

end Field
end Fermionic
end SecondQuantization

namespace SecondQuantization
namespace Fermionic
namespace Field

noncomputable section

open MeasureTheory

variable {α : Type*} [MeasurableSpace α]

/-- Fermionic charge density induced by canonical bounded multiplication on complex `L²(μ)`. -/
noncomputable def l2ChargeDensity (μ : Measure α) (q : ℂ) :
    L2Multiplication.ComplexLInf μ →ₗ[ℂ]
      (AlgebraicFock (L2Multiplication.ComplexL2 μ) →ₗ[ℂ]
        AlgebraicFock (L2Multiplication.ComplexL2 μ)) :=
  chargeDensity (L2Multiplication.ComplexL2 μ) q
    (L2Multiplication.multiplicationLinear μ)

@[simp]
theorem l2ChargeDensity_apply
    (μ : Measure α) (q : ℂ) (f : L2Multiplication.ComplexLInf μ) :
    l2ChargeDensity μ q f =
      q • AlgebraicFock.dGamma (L2Multiplication.ComplexL2 μ)
        (L2Multiplication.multiplicationOperator μ f).toLinearMap :=
  rfl

/-- On the one-particle sector, the second-quantized `L²` charge density is exactly the
charge-scaled canonical bounded multiplication operator. -/
theorem l2ChargeDensity_oneParticle
    (μ : Measure α) (q : ℂ) (f : L2Multiplication.ComplexLInf μ)
    (ψ : L2Multiplication.ComplexL2 μ) :
    l2ChargeDensity μ q f
        (AlgebraicFock.oneParticle (L2Multiplication.ComplexL2 μ) ψ) =
      AlgebraicFock.oneParticle (L2Multiplication.ComplexL2 μ)
        (q • L2Multiplication.multiplicationOperator μ f ψ) := by
  rw [l2ChargeDensity_apply]
  simp only [LinearMap.smul_apply, AlgebraicFock.dGamma_oneParticle]
  rw [← map_smul]
  rfl

end
end Field
end Fermionic
end SecondQuantization
