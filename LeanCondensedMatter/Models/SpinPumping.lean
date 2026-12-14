import Mathlib.Tactic.Module
import LeanCondensedMatter.Models.SpinPumping.Interface
import LeanCondensedMatter.QuantumMechanics.SingleParticle.Continuum.Continuity.SchwartzCurrent1D
import LeanCondensedMatter.QuantumTheory.SpinHalf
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

/-- Site-independent spin normalization from the existing spin matrix,
combined with a continuously varying scalar multiplier in each Pauli
component. The positive vertex is subtracted in the Hamiltonian. -/
noncomputable def exchangeCoupling (Jex : ℝ) :
    (InternalSpace.PauliAxis → SchwartzComponents1D.Spatial) →ₗ[ℂ]
      (SchwartzComponents1D.State (Fin 2) →ₗ[ℂ] SchwartzComponents1D.State (Fin 2)) where
  toFun m := ∑ a : InternalSpace.PauliAxis,
    SchwartzComponents1D.multiplicationLinear (ι := Fin 2) (m a) *
      FiniteComponents.internalOperator (M := SchwartzComponents1D.Spatial)
        (SpinHalf.spinMatrix (2 * Jex) (SpinHalf.cartesianBasisVector a))
  map_add' m n := by
    simp only [Pi.add_apply, map_add, add_mul, Finset.sum_add_distrib]
  map_smul' c m := by
    simp only [Pi.smul_apply, map_smul, smul_mul_assoc, Finset.smul_sum,
      RingHom.id_apply]

private theorem exchangeCoupling_apply (Jex : ℝ)
    (m : InternalSpace.PauliAxis → SchwartzComponents1D.Spatial) :
    exchangeCoupling Jex m = ∑ a : InternalSpace.PauliAxis,
      SchwartzComponents1D.multiplicationLinear (ι := Fin 2) (m a) *
        FiniteComponents.internalOperator (M := SchwartzComponents1D.Spatial)
        (SpinHalf.spinMatrix (2 * Jex) (SpinHalf.cartesianBasisVector a)) :=
  rfl

private theorem sum_mul_commutes {ι A : Type*} [Fintype ι] [Ring A]
    (X Y : ι → A) (Z : A) (hX : ∀ a, X a * Z = Z * X a)
    (hY : ∀ a, Y a * Z = Z * Y a) :
    (∑ a, X a * Y a) * Z = Z * (∑ a, X a * Y a) := by
  rw [Finset.sum_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  rw [mul_assoc, hY a, ← mul_assoc, hX a, mul_assoc]

/-- Scalar localization commutes with a spatially varying exchange matrix.
This is a multiplication-operator identity on the common continuum domain;
it does not require constant magnetization or a finite number of modes. -/
theorem exchangeCoupling_lie_localization_eq_zero
    (Jex : ℝ) (m : InternalSpace.PauliAxis → SchwartzComponents1D.Spatial)
    (f : SchwartzComponents1D.Spatial) :
    ⁅exchangeCoupling Jex m, SchwartzComponents1D.multiplicationLinear (ι := Fin 2) f⁆ =
      0 := by
  let M (g : SchwartzComponents1D.Spatial) :
      SchwartzComponents1D.State (Fin 2) →ₗ[ℂ] SchwartzComponents1D.State (Fin 2) :=
    SchwartzComponents1D.multiplicationLinear g
  let S (a : InternalSpace.PauliAxis) :=
    FiniteComponents.internalOperator (M := SchwartzComponents1D.Spatial)
        (SpinHalf.spinMatrix (2 * Jex) (SpinHalf.cartesianBasisVector a))
  have hm (g : SchwartzComponents1D.Spatial) : M g * M f = M f * M g := by
    apply LinearMap.ext
    intro ψ
    funext a
    ext z
    change g z * (f z * ψ a z) = f z * (g z * ψ a z)
    ring
  have hs (a : InternalSpace.PauliAxis) : S a * M f = M f * S a := by
    have h := FiniteComponents.lie_compLeft_internalOperator_eq_zero
      (SchwartzKinetic1D.multiplicationLinear f)
      (SpinHalf.spinMatrix (2 * Jex) (SpinHalf.cartesianBasisVector a))
    change ⁅M f, S a⁆ = 0 at h
    rw [LieRing.of_associative_ring_bracket, sub_eq_zero] at h
    exact h.symm
  rw [exchangeCoupling_apply]
  rw [LieRing.of_associative_ring_bracket, sub_eq_zero]
  change (∑ a : InternalSpace.PauliAxis, M (m a) * S a) * M f =
    M f * (∑ a : InternalSpace.PauliAxis, M (m a) * S a)
  exact sum_mul_commutes (fun a => M (m a)) S (M f)
    (fun a => hm (m a)) hs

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
  change dGammaLinear (SchwartzComponents1D.State (Fin 2))
      (kinetic - exchangeCoupling Jex (m₀ + c • δm)) =
    dGammaLinear (SchwartzComponents1D.State (Fin 2)) (kinetic - exchangeCoupling Jex m₀) -
      c • dGammaLinear (SchwartzComponents1D.State (Fin 2)) (exchangeCoupling Jex δm)
  simp only [map_add, map_sub, map_smul]
  abel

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

/-- The direct continuum spin-transport identity also holds for the
exchange Hamiltonian. Its smeared current on exact
differentials is lifted to the full algebraic Fock space by the existing
linear second quantization. No new spin-current density is introduced. -/
theorem dGamma_exchangeTransport_eq_spinCurrent
    (ℏ κ Jex : ℝ) (potential : ℝ → ℂ) (hpotential : potential.HasTemperateGrowth)
    (internalH : InternalSpace.PauliMatrix)
    (m : InternalSpace.PauliAxis → SchwartzComponents1D.Spatial)
    (component : SpinHalf.SpinSpace) (f : SchwartzComponents1D.Spatial) :
    dGamma (SchwartzComponents1D.State (Fin 2))
      (heisenbergTransportFunctional ℏ
        ((SchwartzSchrodinger1D.schrodingerOperator κ potential hpotential).compLeft (Fin 2) +
          (FiniteComponents.internalOperator (M := SchwartzComponents1D.Spatial) internalH -
            exchangeCoupling Jex m))
        (SchwartzComponents1D.multiplicationLinear (ι := Fin 2))
        (FiniteComponents.internalOperator (M := SchwartzComponents1D.Spatial) (SpinHalf.spinMatrix ℏ component)) f) =
    dGamma (SchwartzComponents1D.State (Fin 2))
      (_root_.ConservationLaw.localizedQuantityFunctional
        (SchwartzComponents1D.multiplicationLinear (ι := Fin 2))
        (conventionalCurrent ((SchwartzSchrodinger1D.velocityOperator ℏ κ).compLeft (Fin 2))
          (FiniteComponents.internalOperator (M := SchwartzComponents1D.Spatial) (SpinHalf.spinMatrix ℏ component))) (SchwartzMap.derivCLM ℂ ℂ f)) := by
  have hW (g : SchwartzComponents1D.Spatial) :
      ⁅FiniteComponents.internalOperator (M := SchwartzComponents1D.Spatial) internalH -
        exchangeCoupling Jex m, SchwartzComponents1D.multiplicationLinear (ι := Fin 2) g⁆ = 0 := by
    rw [sub_lie, exchangeCoupling_lie_localization_eq_zero, sub_zero]
    have h := FiniteComponents.lie_compLeft_internalOperator_eq_zero
      (SchwartzKinetic1D.multiplicationLinear g) internalH
    change ⁅SchwartzComponents1D.multiplicationLinear (ι := Fin 2) g,
      FiniteComponents.internalOperator (M := SchwartzComponents1D.Spatial) internalH⁆ = 0 at h
    simp only [LieRing.of_associative_ring_bracket, sub_eq_zero] at h ⊢
    exact h.symm
  have hQ (g : SchwartzComponents1D.Spatial) :
      ⁅SchwartzComponents1D.multiplicationLinear (ι := Fin 2) g,
        FiniteComponents.internalOperator (M := SchwartzComponents1D.Spatial)
          (SpinHalf.spinMatrix ℏ component)⁆ = 0 :=
    FiniteComponents.lie_compLeft_internalOperator_eq_zero
      (SchwartzKinetic1D.multiplicationLinear g) (SpinHalf.spinMatrix ℏ component)
  unfold heisenbergTransportFunctional
  rw [_root_.ConservationLaw.localizedQuantityFunctional_eq_symmetrizedCurrentFlux_comp
    _ _ _ _ _ (schwartzComponentVelocityLocalizationFlux_eq_comp1D ℏ κ potential hpotential _ hW) hQ,
    LinearMap.comp_apply]
  rfl

end
end QuantumTheory.Models.SpinPumping
