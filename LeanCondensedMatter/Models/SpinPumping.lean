import LeanCondensedMatter.QuantumMechanics.SingleParticle.Continuum.Continuity.SchwartzSpinCurrent1D
import LeanCondensedMatter.SecondQuantization.Fermionic.Algebra.AlgebraicFock.SecondQuantization

set_option linter.style.header false

/-!
# Continuum exchange-driven spin transport

Chen and Zhang, Phys. Rev. Lett. 114, 126602 (2015), supplement (S1)–(S4):
the exchange vertex is multiplication by `Jex m(z)·σ`; the Hamiltonian
contains its negative. For a layered geometry, this realization uses the
existing Schwartz spinors in the continuous normal coordinate and the
basis-independent algebraic exterior-Fock lift. The sum over Pauli
components is not a spatial discretization.

The smooth exchange profiles are Schwartz functions, complexified for
linearity (physical magnetization profiles are real). The proofs concern
operators preserving this common domain, not self-adjoint closures,
discontinuous half-space potentials, or finite-temperature dynamics on
an infinite-volume Hilbert Fock space.
-/

namespace QuantumTheory.Models.SpinPumping

open QuantumMechanics.SingleParticle.Continuum
open QuantumTheory.ConservationLaw
open SecondQuantization.Fermionic.AlgebraicFock

noncomputable section

attribute [local instance 100] LieRing.ofAssociativeRing

/-- Site-independent spin normalization from the existing spin matrix,
combined with a continuously varying scalar multiplier in each Pauli
component. The positive vertex is subtracted in the Hamiltonian. -/
noncomputable def exchangeCoupling (Jex : ℝ) :
    (InternalSpace.PauliAxis → SchwartzComponents1D.Spatial) →ₗ[ℂ]
      (SchwartzSpinorOneParticle1D →ₗ[ℂ] SchwartzSpinorOneParticle1D) where
  toFun m := ∑ a : InternalSpace.PauliAxis,
    SchwartzComponents1D.multiplicationLinear (ι := Fin 2) (m a) *
      schwartzSpinOperatorLinear (2 * Jex) (SpinHalf.cartesianBasisVector a)
  map_add' m n := by
    simp only [Pi.add_apply, map_add, add_mul, Finset.sum_add_distrib]
  map_smul' c m := by
    simp only [Pi.smul_apply, map_smul, smul_mul_assoc, Finset.smul_sum,
      RingHom.id_apply]

private theorem exchangeCoupling_apply (Jex : ℝ)
    (m : InternalSpace.PauliAxis → SchwartzComponents1D.Spatial) :
    exchangeCoupling Jex m = ∑ a : InternalSpace.PauliAxis,
      SchwartzComponents1D.multiplicationOperator (ι := Fin 2) (m a) *
        schwartzSpinOperatorLinear (2 * Jex) (SpinHalf.cartesianBasisVector a) :=
  rfl

/-- Scalar localization commutes with a spatially varying exchange matrix.
This is a multiplication-operator identity on the common continuum domain;
it does not require constant magnetization or a finite number of modes. -/
theorem exchangeCoupling_lie_localization_eq_zero
    (Jex : ℝ) (m : InternalSpace.PauliAxis → SchwartzComponents1D.Spatial)
    (f : SchwartzComponents1D.Spatial) :
    ⁅exchangeCoupling Jex m, SchwartzComponents1D.multiplicationOperator (ι := Fin 2) f⁆ =
      0 := by
  let M (g : SchwartzComponents1D.Spatial) :
      SchwartzSpinorOneParticle1D →ₗ[ℂ] SchwartzSpinorOneParticle1D :=
    SchwartzComponents1D.multiplicationOperator g
  let S (a : InternalSpace.PauliAxis) :=
    schwartzSpinOperatorLinear (2 * Jex) (SpinHalf.cartesianBasisVector a)
  have hm (g : SchwartzComponents1D.Spatial) : M g * M f = M f * M g := by
    apply LinearMap.ext
    intro ψ
    funext a
    ext z
    change g z * (f z * ψ a z) = f z * (g z * ψ a z)
    ring
  have hs (a : InternalSpace.PauliAxis) : S a * M f = M f * S a := by
    have h := FiniteComponents.lie_compLeft_internalOperator_eq_zero
      (SchwartzKinetic1D.multiplicationOperator f)
      (SpinHalf.spinMatrix (2 * Jex) (SpinHalf.cartesianBasisVector a))
    change ⁅M f, S a⁆ = 0 at h
    exact (sub_eq_zero.mp h).symm
  rw [exchangeCoupling_apply, LieRing.of_associative_ring_bracket, sub_eq_zero]
  change (∑ a : InternalSpace.PauliAxis, M (m a) * S a) * M f =
    M f * (∑ a : InternalSpace.PauliAxis, M (m a) * S a)
  rw [Finset.sum_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  calc
    (M (m a) * S a) * M f = M (m a) * (S a * M f) := mul_assoc _ _ _
    _ = M (m a) * (M f * S a) := by rw [hs]
    _ = (M (m a) * M f) * S a := (mul_assoc _ _ _).symm
    _ = (M f * M (m a)) * S a := by rw [hm]
    _ = M f * (M (m a) * S a) := mul_assoc _ _ _

/-- The signed perturbation of (S1) lifts by linearity of the existing
algebraic second quantization, with no boundedness or dimension hypothesis
on its one-particle domain. No separate Fock Hamiltonian wrapper is needed. -/
theorem dGamma_exchangeHamiltonian_add_smul
    (kinetic : SchwartzSpinorOneParticle1D →ₗ[ℂ] SchwartzSpinorOneParticle1D)
    (Jex : ℝ) (m₀ δm : InternalSpace.PauliAxis → SchwartzComponents1D.Spatial)
    (c : ℂ) :
    dGamma SchwartzSpinorOneParticle1D
        (kinetic - exchangeCoupling Jex (m₀ + c • δm)) =
      dGamma SchwartzSpinorOneParticle1D (kinetic - exchangeCoupling Jex m₀) -
        c • dGamma SchwartzSpinorOneParticle1D (exchangeCoupling Jex δm) := by
  change dGammaLinear SchwartzSpinorOneParticle1D
      (kinetic - exchangeCoupling Jex (m₀ + c • δm)) =
    dGammaLinear SchwartzSpinorOneParticle1D (kinetic - exchangeCoupling Jex m₀) -
      c • dGammaLinear SchwartzSpinorOneParticle1D (exchangeCoupling Jex δm)
  simp only [map_add, map_sub, map_smul]
  abel

/-- The intrinsic localized transport, not the entire spin evolution,
is unchanged by the local exchange field. The exchange torque may remain.
The result applies to arbitrary kinetic operators on the common domain. -/
theorem exchange_heisenbergTransportFunctional_eq
    (kinetic : SchwartzSpinorOneParticle1D →ₗ[ℂ] SchwartzSpinorOneParticle1D)
    (ℏ Jex : ℝ) (m : InternalSpace.PauliAxis → SchwartzComponents1D.Spatial)
    (component : SpinHalf.SpinSpace) :
    heisenbergTransportFunctional ℏ (kinetic - exchangeCoupling Jex m)
        (SchwartzComponents1D.multiplicationLinear (ι := Fin 2))
        (schwartzSpinOperatorLinear ℏ component) =
      heisenbergTransportFunctional ℏ kinetic
        (SchwartzComponents1D.multiplicationLinear (ι := Fin 2))
        (schwartzSpinOperatorLinear ℏ component) := by
  apply LinearMap.ext
  intro f
  have hloc : ⁅exchangeCoupling Jex m,
      SchwartzComponents1D.multiplicationLinear (ι := Fin 2) f⁆ = 0 :=
    exchangeCoupling_lie_localization_eq_zero Jex m f
  simp only [heisenbergTransportFunctional_apply, heisenbergDerivation_apply,
    sub_lie, hloc, sub_zero]

/-- The existing continuum spin-current representation also represents the
transport of the exchange Hamiltonian. Its smeared current on exact
differentials is lifted to the full algebraic Fock space by the existing
linear second quantization. No new spin-current density is introduced. -/
theorem dGamma_exchangeTransport_eq_spinCurrent
    (ℏ κ Jex : ℝ) (potential : SchwartzComponents1D.Spatial)
    (internalH : InternalSpace.PauliMatrix)
    (m : InternalSpace.PauliAxis → SchwartzComponents1D.Spatial)
    (component : SpinHalf.SpinSpace) (f : SchwartzComponents1D.Spatial) :
    dGamma SchwartzSpinorOneParticle1D
      (heisenbergTransportFunctional ℏ
        (SchwartzTwoLevelSchrodinger1D.hamiltonian κ potential internalH -
          exchangeCoupling Jex m)
        (SchwartzComponents1D.multiplicationLinear (ι := Fin 2))
        (schwartzSpinOperatorLinear ℏ component) f) =
    dGamma SchwartzSpinorOneParticle1D
      (_root_.ConservationLaw.localizedQuantityFunctional
        (SchwartzComponents1D.multiplicationLinear (ι := Fin 2))
        (conventionalCurrent (SchwartzTwoLevelSchrodinger1D.velocityOperator ℏ κ)
          (schwartzSpinOperatorLinear ℏ component)) (SchwartzKinetic1D.derivative f)) := by
  rw [exchange_heisenbergTransportFunctional_eq]
  let R := schwartzSpinCurrentRepresentation1D ℏ κ potential internalH component
  have h := congrArg
    (fun L : SchwartzComponents1D.Spatial →ₗ[ℂ]
      (SchwartzSpinorOneParticle1D →ₗ[ℂ] SchwartzSpinorOneParticle1D) => L f)
    R.property
  change heisenbergTransportFunctional ℏ
      (SchwartzTwoLevelSchrodinger1D.hamiltonian κ potential internalH)
      (SchwartzComponents1D.multiplicationLinear (ι := Fin 2))
      (schwartzSpinOperatorLinear ℏ component) f =
    _root_.ConservationLaw.localizedQuantityFunctional
      (SchwartzComponents1D.multiplicationLinear (ι := Fin 2)) R.val
      (SchwartzKinetic1D.derivative f) at h
  rw [show R.val = conventionalCurrent
      (SchwartzTwoLevelSchrodinger1D.velocityOperator ℏ κ)
      (schwartzSpinOperatorLinear ℏ component) from rfl] at h
  exact congrArg (dGamma SchwartzSpinorOneParticle1D) h

end
end QuantumTheory.Models.SpinPumping
