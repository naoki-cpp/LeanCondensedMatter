import LeanCondensedMatter.Math.OperatorTheory.FunctionSpace.Schwartz1D
import LeanCondensedMatter.QuantumMechanics.SingleParticle.Continuum.SchwartzSchrodinger1D
import LeanCondensedMatter.QuantumMechanics.SingleParticle.Continuum.SchwartzComponentSchrodinger1D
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
no separate current-density definitions are required. Finite-component states use the same
construction with a constant internal matrix. The spin-1/2 case is obtained by supplying the
existing spin matrix; the source is governed by the internal Hamiltonian commutator.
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

/-- The componentwise velocity-generated flux is a differential current for the finite-component Schrödinger
localization transport. -/
theorem schwartzComponentVelocityLocalizationFlux_eq_comp1D
    {ι : Type*} [Fintype ι] (ℏ κ : ℝ) (potential : SchwartzComponents1D.Spatial)
    (internalH : Matrix ι ι ℂ) :
    ((heisenbergDerivation ℏ (SchwartzComponentSchrodinger1D.hamiltonian κ potential internalH)).comp
        (SchwartzComponents1D.multiplicationLinear (ι := ι))) =
      (_root_.ConservationLaw.localizedQuantityFunctional
        (SchwartzComponents1D.multiplicationLinear (ι := ι))
        (SchwartzComponentSchrodinger1D.velocityOperator (ι := ι) ℏ κ)).comp SchwartzKinetic1D.derivative := by
  apply LinearMap.ext
  intro f
  simp only [LinearMap.comp_apply, heisenbergDerivation_apply,
    _root_.ConservationLaw.localizedQuantityFunctional_apply]
  apply LinearMap.ext
  intro ψ
  have h := congrArg
    (fun T : SchwartzComponents1D.State ι →ₗ[ℂ] SchwartzComponents1D.State ι => T ψ)
    (SchwartzComponentSchrodinger1D.heisenberg_localization_eq_symmetrized_velocity
      ℏ κ potential internalH f)
  have hmul (g : SchwartzComponents1D.Spatial) :
      SchwartzComponents1D.multiplicationLinear (ι := ι) g =
        SchwartzComponents1D.multiplicationOperator (ι := ι) g := rfl
  simpa [heisenbergScale, _root_.LinearMap.symmetrizedProduct_apply, hmul] using h

/-- The conventional current represents the transport of an arbitrary constant internal matrix.
The scalar localizer commutes with the internal action, while the Hamiltonian need not.
This is a transport identity, not a source-free conservation claim. -/
theorem schwartzComponentTransport_eq_current
    {ι : Type*} [Fintype ι] (ℏ κ : ℝ) (potential : SchwartzComponents1D.Spatial)
    (internalH Q : Matrix ι ι ℂ) :
    heisenbergTransportFunctional ℏ
        (SchwartzComponentSchrodinger1D.hamiltonian κ potential internalH)
        (SchwartzComponents1D.multiplicationLinear (ι := ι))
        (FiniteComponents.internalOperator (M := SchwartzComponents1D.Spatial) Q) =
      (_root_.ConservationLaw.localizedQuantityFunctional
        (SchwartzComponents1D.multiplicationLinear (ι := ι))
        (conventionalCurrent (SchwartzComponentSchrodinger1D.velocityOperator (ι := ι) ℏ κ)
          (FiniteComponents.internalOperator (M := SchwartzComponents1D.Spatial) Q))).comp
            SchwartzKinetic1D.derivative := by
  have hcomm (α : SchwartzComponents1D.Spatial) :
      ⁅SchwartzComponents1D.multiplicationLinear (ι := ι) α,
        FiniteComponents.internalOperator (M := SchwartzComponents1D.Spatial) Q⁆ = 0 :=
    FiniteComponents.lie_compLeft_internalOperator_eq_zero
      (SchwartzKinetic1D.multiplicationOperator α) Q
  unfold heisenbergTransportFunctional
  rw [_root_.ConservationLaw.nestedSymmetrizedCurrentFlux_eq_comp _ _ _ _ _
      (schwartzComponentVelocityLocalizationFlux_eq_comp1D ℏ κ potential internalH),
    _root_.ConservationLaw.nestedSymmetrizedCurrentFlux_eq_symmetrized_add_correction,
    _root_.ConservationLaw.localizationCorrectionCurrentFlux_eq_zero_of_commutes _ _ _ hcomm,
    add_zero]

/-- For this separable Hamiltonian the conventional current of an internal matrix simplifies
to the ordinary velocity–observable product. -/
theorem schwartzComponentCurrent_eq_velocity_comp_internalOperator
    {ι : Type*} [Fintype ι] (ℏ κ : ℝ) (Q : Matrix ι ι ℂ) :
    conventionalCurrent (SchwartzComponentSchrodinger1D.velocityOperator (ι := ι) ℏ κ)
        (FiniteComponents.internalOperator (M := SchwartzComponents1D.Spatial) Q) =
      (SchwartzComponentSchrodinger1D.velocityOperator (ι := ι) ℏ κ).comp
        (FiniteComponents.internalOperator (M := SchwartzComponents1D.Spatial) Q) := by
  apply _root_.LinearMap.symmetrizedProduct_eq_mul_of_commutes
  change _ * _ = _ * _
  apply sub_eq_zero.mp
  change
    ⁅(SchwartzSchrodinger1D.velocityOperator ℏ κ).compLeft ι,
      FiniteComponents.internalOperator (M := SchwartzComponents1D.Spatial) Q⁆ = 0
  exact FiniteComponents.lie_compLeft_internalOperator_eq_zero
    (SchwartzSchrodinger1D.velocityOperator ℏ κ) Q

end
end Continuum
end SingleParticle
end QuantumMechanics
