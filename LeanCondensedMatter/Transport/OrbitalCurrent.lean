import LeanCondensedMatter.Math.Analysis.ConservationLaw.SymmetricLocalizationAlgebra
import LeanCondensedMatter.QuantumMechanics.AngularMomentum.Orbital
import Mathlib.Algebra.Lie.OfAssociative
import Mathlib.Data.Fin.VecNotation

set_option linter.style.header false

/-!
# Localized orbital angular momentum current

For the position-momentum wedge on a common invariant domain, a position localizer
can commute with both position components while failing to commute with
the wedge. Its interpretation as orbital angular momentum requires the
rotation-generator identity in the chosen representation. The flux correction tests the resulting commutator
against the velocity. The weak transport criterion concerns exact differentials.
-/

namespace QuantumTheory.Transport

open QuantumMechanics.SingleParticle
open _root_.ConservationLaw

attribute [local instance 100] LieRing.ofAssociativeRing

variable {E V : Type*}
variable [AddCommGroup E] [Module ℂ E]
variable [AddCommGroup V] [Module ℂ V]

open scoped Matrix

variable {Test OneForm : Type*}
variable [AddCommGroup Test] [Module ℂ Test] [AddCommGroup OneForm] [Module ℂ OneForm]
variable (X P : E →ₗ[ℂ] (V →ₗ[ℂ] V)) (u v : E) (ℏ : ℝ)

/-- The derivative-localizer contribution to orbital current flux.
A nonzero inner commutator need not survive the outer velocity commutator. -/
theorem localizationCorrectionCurrentFlux_positionMomentumWedge
    (velocity : V →ₗ[ℂ] V) (N : OneForm →ₗ[ℂ] (V →ₗ[ℂ] V)) (α : OneForm)
    (Du Dv : V →ₗ[ℂ] V) (hXu : ⁅N α, X u⁆ = 0) (hXv : ⁅N α, X v⁆ = 0)
    (hPu : ⁅N α, P u⁆ = (Complex.I * (ℏ : ℂ)) • Du)
    (hPv : ⁅N α, P v⁆ = (Complex.I * (ℏ : ℂ)) • Dv) :
    localizationCorrectionCurrentFlux velocity (positionMomentumWedge X P ![u, v]) N α =
      ((1 / 4 : ℂ) * (Complex.I * (ℏ : ℂ))) • ⁅velocity, (X u).comp Dv - (X v).comp Du⁆ := by
  rw [localizationCorrectionCurrentFlux_apply,
    lie_positionMomentumWedge_of_derivative_localizers X P u v ℏ (N α) Du Dv hXu hXv hPu hPv,
    lie_smul, smul_smul]

/-- For nonzero `ℏ`, the conventional representative agrees with canonical weak
transport exactly when velocity commutes with the angular derivative on every
*exact differential*. Taking `L = δₕ ∘ M` gives the Heisenberg transport
functional. This does not select a unique current on all one-forms. -/
theorem orbitalTransport_eq_symmetrizedCurrentFlux_comp_iff
    (hℏ : ℏ ≠ 0) (velocity : V →ₗ[ℂ] V) (L : Test →ₗ[ℂ] (V →ₗ[ℂ] V))
    (d : Test →ₗ[ℂ] OneForm) (N : OneForm →ₗ[ℂ] (V →ₗ[ℂ] V))
    (hvelocity : L = (localizedQuantityFunctional N velocity).comp d)
    (Du Dv : Test → (V →ₗ[ℂ] V))
    (hXu : ∀ f, ⁅N (d f), X u⁆ = 0) (hXv : ∀ f, ⁅N (d f), X v⁆ = 0)
    (hPu : ∀ f, ⁅N (d f), P u⁆ = (Complex.I * (ℏ : ℂ)) • Du f)
    (hPv : ∀ f, ⁅N (d f), P v⁆ = (Complex.I * (ℏ : ℂ)) • Dv f) :
    localizedQuantityFunctional L (positionMomentumWedge X P ![u, v]) =
        (symmetrizedCurrentFlux velocity (positionMomentumWedge X P ![u, v]) N).comp d ↔
      ∀ f, ⁅velocity, (X u).comp (Dv f) - (X v).comp (Du f)⁆ = 0 := by
  rw [nestedSymmetrizedCurrentFlux_eq_comp L _ velocity d N hvelocity,
    nestedSymmetrizedCurrentFlux_eq_symmetrized_add_correction, LinearMap.ext_iff]
  simp only [LinearMap.comp_apply, LinearMap.add_apply, add_eq_left,
    fun f => localizationCorrectionCurrentFlux_positionMomentumWedge X P u v ℏ velocity N
      (d f) (Du f) (Dv f) (hXu f) (hXv f) (hPu f) (hPv f)]
  simp [hℏ]

end QuantumTheory.Transport
