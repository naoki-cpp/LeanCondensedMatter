import LeanCondensedMatter.QuantumTheory.Dynamics.ConservationLaw
import LeanCondensedMatter.QuantumTheory.LinearResponse.Response.RetardedSusceptibility

set_option linter.style.header false

/-!
# Localized flux and proper current response

An arbitrary complex-linear realization of an algebra-valued current into bounded observables
lifts both decompositions into retarded response. The realization may be the identity or a
bounded one-body Fock lift; neither multiplicativity nor preservation of commutators is required.

The nested-flux decomposition concerns exact differentials, not arbitrary extensions.
Its localization correction is distinct from the torque dipole of a proper current.
-/

namespace QuantumTheory
namespace LinearResponse

attribute [local instance 100] LieRing.ofAssociativeRing

noncomputable section

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {A : Type*} [Ring A] [Algebra ℂ A]
variable {Test OneForm : Type*}
variable [AddCommGroup Test] [Module ℂ Test]
variable [AddCommGroup OneForm] [Module ℂ OneForm]

variable (U : Multiplicative ℝ →* unitary (H →L[ℂ] H)) (hbar : ℝ)
variable (realize : A →ₗ[ℂ] (H →L[ℂ] H))

/-- The retarded response of a dipole derivative splits into transport and source-moment
terms. For spin and orbital displacements these are the conventional current and torque
dipole, with velocity given by the Heisenberg derivative of position. See Shi et al.
(https://doi.org/10.1103/PhysRevLett.96.076604), Eq. (5), and Go et al.
(https://arxiv.org/abs/2407.00517), Eqs. (3)–(5). No local source-free representation
is assumed or derived. The identity does not include contact variation. -/
theorem retardedSusceptibility_dipoleDerivative_eq_transport_add_sourceMoment
    (expectation : NormalizedFunctional (H →L[ℂ] H)) (source : H →L[ℂ] H)
    (h X m : A) (t s : ℝ) :
    retardedSusceptibility U hbar expectation
      (realize (QuantumTheory.ConservationLaw.dipoleDerivative hbar h X m)) source t s =
      retardedSusceptibility U hbar expectation
        (realize (QuantumTheory.ConservationLaw.conventionalCurrent
          (QuantumTheory.ConservationLaw.heisenbergDerivation hbar h X) m)) source t s +
      retardedSusceptibility U hbar expectation
        (realize (LinearMap.symmetrizedProduct (K := ℂ) X
          (QuantumTheory.ConservationLaw.heisenbergDerivation hbar h m))) source t s :=
  QuantumTheory.ConservationLaw.map_heisenbergDerivation_symmetrizedProduct
    (((retardedSusceptibilityBilinearMap U hbar expectation t s).flip source).comp realize)
    hbar h X m

/-- Retarded response of a realized flux, linear in the test object. -/
def fluxRetardedResponse
    (expectation : NormalizedFunctional (H →L[ℂ] H)) (source : H →L[ℂ] H)
    (Φ : Test →ₗ[ℂ] A) (t s : ℝ) : Test →ₗ[ℂ] ℂ :=
  ((retardedSusceptibilityBilinearMap U hbar expectation t s).flip source).comp
    (realize.comp Φ)

/-- On exact differentials the retarded flux response splits into symmetric and correction
contributions for any linear realization of the current. -/
theorem fluxRetardedResponse_eq_symmetrized_add_correction
    (expectation : NormalizedFunctional (H →L[ℂ] H)) (source : H →L[ℂ] H)
    (d : Test →ₗ[ℂ] OneForm) (Φ : Test →ₗ[ℂ] A)
    (velocity m : A) (N : OneForm →ₗ[ℂ] A)
    (hΦ : Φ = (_root_.ConservationLaw.nestedSymmetrizedCurrentFlux velocity m N).comp d)
    (t s : ℝ) :
    fluxRetardedResponse U hbar realize expectation source Φ t s =
      (fluxRetardedResponse U hbar realize expectation source
        (_root_.ConservationLaw.symmetrizedCurrentFlux velocity m N) t s).comp d +
      (fluxRetardedResponse U hbar realize expectation source
        (_root_.ConservationLaw.localizationCorrectionCurrentFlux velocity m N) t s).comp d := by
  rw [hΦ, _root_.ConservationLaw.nestedSymmetrizedCurrentFlux_eq_symmetrized_add_correction]
  ext f
  simp only [fluxRetardedResponse, LinearMap.comp_apply, LinearMap.add_apply, map_add]

/-- Commutation on exact differentials removes the nesting correction, not the torque
dipole (Go et al., https://arxiv.org/abs/2407.00517, Eq. (5) and text after Eq. (12)). -/
theorem fluxRetardedResponse_eq_symmetrized_of_commutes
    (expectation : NormalizedFunctional (H →L[ℂ] H)) (source : H →L[ℂ] H)
    (d : Test →ₗ[ℂ] OneForm) (Φ : Test →ₗ[ℂ] A)
    (velocity m : A) (N : OneForm →ₗ[ℂ] A)
    (hΦ : Φ = (_root_.ConservationLaw.nestedSymmetrizedCurrentFlux velocity m N).comp d)
    (hcomm : ∀ f, ⁅N (d f), m⁆ = 0) (t s : ℝ) :
    fluxRetardedResponse U hbar realize expectation source Φ t s =
      (fluxRetardedResponse U hbar realize expectation source
        (_root_.ConservationLaw.symmetrizedCurrentFlux velocity m N) t s).comp d := by
  rw [fluxRetardedResponse_eq_symmetrized_add_correction
    U hbar realize expectation source d Φ velocity m N hΦ t s]
  ext f
  simp [fluxRetardedResponse, hcomm]

/-- Scalar transported quantities have no localization-correction response. -/
theorem fluxRetardedResponse_eq_symmetrized_smul_one
    (expectation : NormalizedFunctional (H →L[ℂ] H)) (source : H →L[ℂ] H)
    (d : Test →ₗ[ℂ] OneForm) (Φ : Test →ₗ[ℂ] A)
    (velocity : A) (N : OneForm →ₗ[ℂ] A) (q : ℂ)
    (hΦ : Φ = (_root_.ConservationLaw.nestedSymmetrizedCurrentFlux velocity (q • 1) N).comp d)
    (t s : ℝ) :
    fluxRetardedResponse U hbar realize expectation source Φ t s =
      (fluxRetardedResponse U hbar realize expectation source
        (_root_.ConservationLaw.symmetrizedCurrentFlux velocity (q • 1) N) t s).comp d :=
  fluxRetardedResponse_eq_symmetrized_of_commutes U hbar realize expectation source d Φ
    velocity (q • 1) N hΦ (by simp [LieRing.of_associative_ring_bracket]) t s

end
end LinearResponse
end QuantumTheory
