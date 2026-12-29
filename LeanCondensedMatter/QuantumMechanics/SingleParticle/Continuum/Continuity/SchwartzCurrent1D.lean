import LeanCondensedMatter.Math.OperatorTheory.FunctionSpace.Schwartz1D
import LeanCondensedMatter.QuantumMechanics.SingleParticle.Continuum.SchwartzSchrodinger1D
import LeanCondensedMatter.QuantumTheory.Dynamics.ConservationLaw
import Mathlib.Algebra.Lie.OfAssociative

set_option linter.style.header false

/-!
# Operator current representations for the one-dimensional Schwartz Schrödinger model

This module connects the Schwartz localization identity, specialized to a one-particle Schrödinger
Hamiltonian, to the generalized one-body transport API. For

```text
H = -κ D² + M_V,
M_f ψ = f ψ,
v = -2 i κ D / ℏ,
```

the Schrödinger operator module proves

```text
(i/ℏ) [H, M_f] = 1/2 {M_(D f), v}.
```

For any transported operator commuting with the scalar multiplication localizers, the
transport functional is the pairing of the existing conventional current with the differentiated
test function by `ConservationLaw.localizedQuantityFunctional_eq_symmetrizedCurrentFlux_comp`.
The scalar localization identity lifts componentwise and is unchanged by any additional
operator commuting with scalar localization, including spatially varying internal couplings.
The source term need not vanish.
-/

namespace QuantumMechanics
namespace SingleParticle
namespace Continuum

attribute [local instance 100] LieRing.ofAssociativeRing

open QuantumTheory.ConservationLaw

noncomputable section

/-- The velocity-generated localization flux is a differential current for the concrete Schwartz
Schrödinger localization transport. -/
theorem schwartzVelocityLocalizationFlux_eq_comp1D
    (ℏ κ : ℝ) (hℏ : ℏ ≠ 0) (potential : ℝ → ℂ) (hpotential : potential.HasTemperateGrowth) :
    ((heisenbergDerivation (_hbar_ne := ⟨hℏ⟩) ℏ (SchwartzSchrodinger1D.schrodingerOperator κ potential hpotential)).comp
        SchwartzKinetic1D.multiplicationLinear) =
      (_root_.ConservationLaw.localizedQuantityFunctional
        SchwartzKinetic1D.multiplicationLinear
        (SchwartzSchrodinger1D.velocityOperator ℏ κ hℏ)).comp
          (SchwartzMap.derivCLM ℂ ℂ).toLinearMap := by
  apply LinearMap.ext
  intro f
  simp only [LinearMap.comp_apply, heisenbergDerivation_apply,
    _root_.ConservationLaw.localizedQuantityFunctional_apply]
  apply LinearMap.ext
  intro ψ
  have h := congrArg
    (fun T : SchwartzKinetic1D.Space →ₗ[ℂ] SchwartzKinetic1D.Space => T ψ)
    (SchwartzSchrodinger1D.heisenberg_localization_eq_symmetrized_velocity
      ℏ κ hℏ potential hpotential f)
  simpa [SchwartzKinetic1D.multiplicationLinear,
    heisenbergScale,
    LieRing.of_associative_ring_bracket, Module.End.mul_eq_comp,
    _root_.LinearMap.symmetrizedProduct_apply] using h

/-- Lift the scalar localization identity to componentwise states. An arbitrary local
perturbation may mix internal components and depend on position; only its commutation
with scalar localization matters. No separate component Hamiltonian is required. -/
theorem schwartzComponentVelocityLocalizationFlux_eq_comp1D
    {ι : Type*} (ℏ κ : ℝ) (hℏ : ℏ ≠ 0) (potential : ℝ → ℂ)
    (hpotential : potential.HasTemperateGrowth)
    (W : SchwartzComponents1D.State ι →ₗ[ℂ] SchwartzComponents1D.State ι)
    (hW : ∀ f, ⁅W, SchwartzComponents1D.multiplicationLinear (ι := ι) f⁆ = 0) :
    ((heisenbergDerivation (_hbar_ne := ⟨hℏ⟩) ℏ
      ((SchwartzSchrodinger1D.schrodingerOperator κ potential hpotential).compLeft ι + W)).comp
        (SchwartzComponents1D.multiplicationLinear (ι := ι))) =
      (_root_.ConservationLaw.localizedQuantityFunctional
        (SchwartzComponents1D.multiplicationLinear (ι := ι))
        ((SchwartzSchrodinger1D.velocityOperator ℏ κ hℏ).compLeft ι)).comp
          (SchwartzMap.derivCLM ℂ ℂ).toLinearMap := by
  apply LinearMap.ext
  intro f
  simp only [LinearMap.comp_apply, heisenbergDerivation_apply, add_lie, hW, add_zero,
    _root_.ConservationLaw.localizedQuantityFunctional_apply]
  apply LinearMap.ext
  intro ψ
  funext a
  have h := congrArg
    (fun T : SchwartzKinetic1D.Space →ₗ[ℂ]
      (SchwartzKinetic1D.Space →ₗ[ℂ] SchwartzKinetic1D.Space) => T f (ψ a))
    (schwartzVelocityLocalizationFlux_eq_comp1D ℏ κ hℏ potential hpotential)
  simp only [LinearMap.comp_apply, heisenbergDerivation_apply,
    _root_.ConservationLaw.localizedQuantityFunctional_apply] at h
  exact h

end
end Continuum
end SingleParticle
end QuantumMechanics
