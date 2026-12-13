import LeanCondensedMatter.Math.OperatorTheory.FunctionSpace.Schwartz1D
import LeanCondensedMatter.QuantumMechanics.SingleParticle.Continuum.SchwartzSchrodinger1D
import LeanCondensedMatter.QuantumTheory.ConservationLaw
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
test function. Probability and charge correspond to the identity and a scalar multiple of it;
no separate current-density definitions are required.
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
    (ℏ κ : ℝ) (potential : SchwartzKinetic1D.Space) :
    ((heisenbergDerivation ℏ (SchwartzSchrodinger1D.schrodingerOperator κ potential)).comp
        SchwartzKinetic1D.multiplicationLinear) =
      (_root_.ConservationLaw.localizedQuantityFunctional
        SchwartzKinetic1D.multiplicationLinear
        (SchwartzSchrodinger1D.velocityOperator ℏ κ)).comp SchwartzKinetic1D.derivative := by
  apply LinearMap.ext
  intro f
  simp only [LinearMap.comp_apply, heisenbergDerivation_apply,
    _root_.ConservationLaw.localizedQuantityFunctional_apply]
  apply LinearMap.ext
  intro ψ
  have h := congrArg
    (fun T : SchwartzKinetic1D.Space →ₗ[ℂ] SchwartzKinetic1D.Space => T ψ)
    (SchwartzSchrodinger1D.heisenberg_localization_eq_symmetrized_velocity ℏ κ potential f)
  simpa [SchwartzKinetic1D.multiplicationLinear,
    SchwartzKinetic1D.multiplicationOperator, heisenbergScale,
    LieRing.of_associative_ring_bracket, Module.End.mul_eq_comp,
    _root_.LinearMap.symmetrizedProduct_apply] using h

/-- The conventional current represents the localized Schrödinger transport of any operator
commuting with the scalar multiplication localizers. This identifies the transport term,
not the full evolution of a nonconserved quantity. -/
theorem schwartzTransport_eq_current_of_commutes
    (ℏ κ : ℝ) (potential : SchwartzKinetic1D.Space)
    (m : SchwartzKinetic1D.Space →ₗ[ℂ] SchwartzKinetic1D.Space)
    (hcomm : ∀ f, ⁅SchwartzKinetic1D.multiplicationLinear f, m⁆ = 0) :
    heisenbergTransportFunctional ℏ
        (SchwartzSchrodinger1D.schrodingerOperator κ potential)
        SchwartzKinetic1D.multiplicationLinear m =
      (_root_.ConservationLaw.localizedQuantityFunctional
        SchwartzKinetic1D.multiplicationLinear
        (conventionalCurrent (SchwartzSchrodinger1D.velocityOperator ℏ κ) m)).comp
          SchwartzKinetic1D.derivative :=
  (_root_.ConservationLaw.symmetrizedVelocityCurrentRepresentation
    ((heisenbergDerivation ℏ (SchwartzSchrodinger1D.schrodingerOperator κ potential)).comp
      SchwartzKinetic1D.multiplicationLinear)
    m (SchwartzSchrodinger1D.velocityOperator ℏ κ)
    SchwartzKinetic1D.derivative SchwartzKinetic1D.multiplicationLinear
    (schwartzVelocityLocalizationFlux_eq_comp1D ℏ κ potential) hcomm).property

end
end Continuum
end SingleParticle
end QuantumMechanics
