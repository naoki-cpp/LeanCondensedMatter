import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Ring.Commute
import Mathlib.Tactic.Module
import LeanCondensedMatter.Models.SpinPumping.Interface
import LeanCondensedMatter.QuantumMechanics.SingleParticle.Continuum.Continuity.SchwartzCurrent1D
import LeanCondensedMatter.QuantumMechanics.AngularMomentum.SpinHalf
import LeanCondensedMatter.SecondQuantization.Fermionic.Algebra.AlgebraicFock.SecondQuantization

set_option linter.style.header false

/-!
# Continuum exchange-driven spin transport

Chen and Zhang, Phys. Rev. Lett. 114, 126602 (2015), before Eq. (2)
and supplement (S1)–(S4): the exchange interaction is `−Jex m·σ`.
For a layered geometry, this realization uses the
existing Schwartz spinors in the continuous normal coordinate and the
basis-independent algebraic exterior-Fock lift. The sum over Pauli
components is not a spatial discretization.

The smooth exchange profiles are Schwartz functions, complexified for
linearity (physical magnetization profiles are real). The proofs concern
operators preserving this common domain, not self-adjoint closures or
finite-temperature dynamics on an infinite-volume Hilbert Fock space.
The separate collinear step-interface realization uses the Sobolev domain
in `Models.SpinPumping.Interface`.
-/

namespace QuantumTheory.Models.SpinPumping

open QuantumMechanics.SingleParticle.Continuum
open QuantumTheory.ConservationLaw
open SecondQuantization.Fermionic.AlgebraicFock

noncomputable section

attribute [local instance 100] LieRing.ofAssociativeRing

/-- `spinMatrix (2 * Jex)` gives `Jex σ` on each Cartesian axis.
The Hamiltonian subtracts this exchange vertex; no operator positivity is assumed. -/
noncomputable def exchangeCoupling (Jex : ℝ) :
    (InternalSpace.PauliAxis → SchwartzComponents1D.Spatial) →ₗ[ℂ]
      (SchwartzComponents1D.State (Fin 2) →ₗ[ℂ] SchwartzComponents1D.State (Fin 2)) where
  toFun m := ∑ a : InternalSpace.PauliAxis,
    SchwartzComponents1D.multiplicationLinear (ι := Fin 2) (m a) *
      FiniteComponents.internalOperatorLinear (M := SchwartzComponents1D.Spatial)
        (SpinHalf.spinMatrix (2 * Jex) (SpinHalf.cartesianBasisVector a))
  map_add' m n := by
    simp only [Pi.add_apply, map_add, add_mul, Finset.sum_add_distrib]
  map_smul' c m := by
    simp only [Pi.smul_apply, map_smul, smul_mul_assoc, Finset.smul_sum,
      RingHom.id_apply]

/-- Exchange commutes with scalar localization even for nonuniform profiles.
It need not commute with the measured spin: this removes a direct velocity
contribution, not the exchange torque. -/
theorem exchangeCoupling_lie_localization_eq_zero
    (Jex : ℝ) (m : InternalSpace.PauliAxis → SchwartzComponents1D.Spatial)
    (f : SchwartzComponents1D.Spatial) :
    ⁅exchangeCoupling Jex m, SchwartzComponents1D.multiplicationLinear (ι := Fin 2) f⁆ =
      0 := by
  let M := SchwartzComponents1D.multiplicationLinear (ι := Fin 2)
  let S (a : InternalSpace.PauliAxis) :=
    FiniteComponents.internalOperatorLinear (M := SchwartzComponents1D.Spatial)
      (SpinHalf.spinMatrix (2 * Jex) (SpinHalf.cartesianBasisVector a))
  apply Commute.lie_eq
  change Commute (∑ a, M (m a) * S a) (M f)
  apply Commute.sum_left
  intro a _
  apply Commute.mul_left
  · apply LinearMap.ext
    intro ψ
    funext b
    ext z
    exact mul_left_comm (m a z) (f z) (ψ b z)
  · exact (FiniteComponents.compLeft_commute_internalOperatorLinear
      (SchwartzKinetic1D.multiplicationLinear f) _).symm

/-- The signed perturbation of (S1) lifts by linearity of the existing
algebraic second quantization, with no boundedness or dimension hypothesis
on its one-particle domain. No separate Fock Hamiltonian wrapper is needed. -/
theorem dGamma_exchangeHamiltonian_add_smul
    (kinetic : SchwartzComponents1D.State (Fin 2) →ₗ[ℂ] SchwartzComponents1D.State (Fin 2))
    (Jex : ℝ) (m₀ δm : InternalSpace.PauliAxis → SchwartzComponents1D.Spatial)
    (c : ℂ) :
    dGamma (SchwartzComponents1D.State (Fin 2))
        (kinetic - exchangeCoupling Jex (m₀ + c • δm)) =
      dGamma (SchwartzComponents1D.State (Fin 2)) (kinetic - exchangeCoupling Jex m₀) -
        c • dGamma (SchwartzComponents1D.State (Fin 2)) (exchangeCoupling Jex δm) := by
  simp only [← dGammaLinear_apply, map_add, map_sub, map_smul, sub_add_eq_sub_sub]

/-- Harmonics of the signed exchange drive on algebraic Fock space. Compare
arXiv:2112.14685, Eq. (1) and the FM precession profile following Eq. (2):
`φ = ω₀t`, with the cone factors absorbed into the three spatial profiles.
Here we use continuum profiles rather than the paper's tight-binding sites.
With the exp(−inφ) convention below Eq. (8), the first rotating term
is n = −1 and the second is n = +1.
The two rotating terms describe the drive only, not a truncation of the
Floquet scattering matrix or of the harmonics of the pumped current. -/
theorem dGamma_exchangeHamiltonian_harmonics
    (kinetic : SchwartzComponents1D.State (Fin 2) →ₗ[ℂ] SchwartzComponents1D.State (Fin 2))
    (Jex : ℝ) (m₀ x y : InternalSpace.PauliAxis → SchwartzComponents1D.Spatial)
    (φ : ℝ) :
    dGamma (SchwartzComponents1D.State (Fin 2))
        (kinetic - exchangeCoupling Jex
          (m₀ + (Real.cos φ : ℂ) • x + (Real.sin φ : ℂ) • y)) =
      dGamma (SchwartzComponents1D.State (Fin 2)) (kinetic - exchangeCoupling Jex m₀) -
        (Complex.exp (φ * Complex.I) / 2) •
          dGamma (SchwartzComponents1D.State (Fin 2)) (exchangeCoupling Jex (x - Complex.I • y)) -
        (Complex.exp (-(φ : ℂ) * Complex.I) / 2) •
          dGamma (SchwartzComponents1D.State (Fin 2)) (exchangeCoupling Jex (x + Complex.I • y)) := by
  have h : m₀ + (Real.cos φ : ℂ) • x + (Real.sin φ : ℂ) • y =
      m₀ + (Complex.exp (φ * Complex.I) / 2) • (x - Complex.I • y) +
        (Complex.exp (-(φ : ℂ) * Complex.I) / 2) • (x + Complex.I • y) := by
    rw [Complex.ofReal_cos, Complex.ofReal_sin, Complex.cos, Complex.sin]
    module
  rw [h, dGamma_exchangeHamiltonian_add_smul, dGamma_exchangeHamiltonian_add_smul]

/-- The transport part on exact differentials lifts the conventional
`{v, S}/2` to algebraic Fock space. It neither identifies that term with
the full spin-displacement derivative (Shi et al., arXiv:cond-mat/0503505,
Eqs. (1), (4)–(5)) nor computes the pumped response. -/
theorem dGamma_exchangeTransport_eq_spinCurrent
    (ℏ κ Jex : ℝ) (potential : ℝ → ℂ) (hpotential : potential.HasTemperateGrowth)
    (internalH : InternalSpace.PauliMatrix)
    (m : InternalSpace.PauliAxis → SchwartzComponents1D.Spatial)
    (component : SpinHalf.SpinSpace) (f : SchwartzComponents1D.Spatial) :
    dGamma (SchwartzComponents1D.State (Fin 2))
      (heisenbergTransportFunctional ℏ
        ((SchwartzSchrodinger1D.schrodingerOperator κ potential hpotential).compLeft (Fin 2) +
          (FiniteComponents.internalOperatorLinear (M := SchwartzComponents1D.Spatial) internalH -
            exchangeCoupling Jex m))
        (SchwartzComponents1D.multiplicationLinear (ι := Fin 2))
        (FiniteComponents.internalOperatorLinear (M := SchwartzComponents1D.Spatial) (SpinHalf.spinMatrix ℏ component)) f) =
    dGamma (SchwartzComponents1D.State (Fin 2))
      (_root_.ConservationLaw.localizedQuantityFunctional
        (SchwartzComponents1D.multiplicationLinear (ι := Fin 2))
        (conventionalCurrent ((SchwartzSchrodinger1D.velocityOperator ℏ κ).compLeft (Fin 2))
          (FiniteComponents.internalOperatorLinear (M := SchwartzComponents1D.Spatial) (SpinHalf.spinMatrix ℏ component))) (SchwartzMap.derivCLM ℂ ℂ f)) := by
  have hW (g : SchwartzComponents1D.Spatial) :
      ⁅FiniteComponents.internalOperatorLinear (M := SchwartzComponents1D.Spatial) internalH -
        exchangeCoupling Jex m, SchwartzComponents1D.multiplicationLinear (ι := Fin 2) g⁆ = 0 := by
    rw [sub_lie, exchangeCoupling_lie_localization_eq_zero, sub_zero]
    exact (FiniteComponents.compLeft_commute_internalOperatorLinear
      (SchwartzKinetic1D.multiplicationLinear g) internalH).symm.lie_eq
  unfold heisenbergTransportFunctional
  rw [_root_.ConservationLaw.localizedQuantityFunctional_eq_symmetrizedCurrentFlux_comp
    _ _ _ _ _ (schwartzComponentVelocityLocalizationFlux_eq_comp1D ℏ κ potential hpotential _ hW)
    (fun g => (FiniteComponents.compLeft_commute_internalOperatorLinear
      (SchwartzKinetic1D.multiplicationLinear g) (SpinHalf.spinMatrix ℏ component)).lie_eq),
    LinearMap.comp_apply]
  rfl

end
end QuantumTheory.Models.SpinPumping
