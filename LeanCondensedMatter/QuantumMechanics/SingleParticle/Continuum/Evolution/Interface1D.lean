import LeanCondensedMatter.Math.Analysis.Calculus.InfinitesimalGenerator
import LeanCondensedMatter.QuantumMechanics.SingleParticle.Continuum.Hamiltonian.Basic1D
import LeanCondensedMatter.QuantumTheory.Dynamics.OrbitDerivative
import Mathlib.Analysis.Calculus.Deriv.Basic

set_option linter.style.header false

/-!
# Abstract Schrödinger evolution for the one-dimensional continuum Hamiltonian

This module is the stable physical interface between the concrete continuum Hamiltonian and any
construction of its time evolution.  It records exactly the data used downstream:

* a one-parameter group of bounded propagators on physical `L²(ℝ, ℂ)`;
* adjoint equals negative-time evolution, hence norm preservation;
* invariance of the explicit `H²(ℝ)` Hamiltonian domain;
* differentiability on that domain with generator `-(i/ℏ) H`.

The interface deliberately depends only on the domain-carrying Hamiltonian definition, not on a
particular self-adjointness proof or Stone construction.  `Evolution/Stone1D` supplies the current
implementation from the self-adjoint Hamiltonian.
-/

namespace QuantumMechanics
namespace SingleParticle
namespace Continuum

noncomputable section

open MeasureTheory
open scoped ENNReal MeasureTheory InnerProductSpace

/-- Evolution data for the one-dimensional Schrödinger Hamiltonian
`H = -κ Δ + V` on `H²(ℝ)`.

The structure is an interface: existence is established separately by the Stone construction. -/
structure ContinuumSchrodingerEvolution1D
    (κ : ℝ) (potential : ℝ → ℝ)
    (hpotential : MemLp (fun x => (potential x : ℂ)) ∞ (volume : Measure ℝ)) where
  /-- Reduced Planck constant. -/
  hbar : ℝ
  hbar_pos : 0 < hbar
  /-- Bounded time-evolution operator on physical `L²`. -/
  propagator : ℝ → ContinuumL2Wavefunction1D →L[ℂ] ContinuumL2Wavefunction1D
  propagator_zero : propagator 0 = 1
  propagator_add : ∀ t s, propagator (t + s) = propagator t * propagator s
  propagator_star : ∀ t, star (propagator t) = propagator (-t)
  /-- The generated evolution leaves the unbounded Hamiltonian domain invariant. -/
  preserves_domain : ∀ t (ψ : continuumH2Domain1D),
    propagator t (ψ : ContinuumL2Wavefunction1D) ∈ continuumH2Domain1D
  /-- On `H²`, the strong derivative is the Schrödinger generator `-(i/ℏ) H`. -/
  hasDerivAt_propagator_apply : ∀ t (ψ : continuumH2Domain1D),
    HasDerivAt
      (fun τ : ℝ => propagator τ (ψ : ContinuumL2Wavefunction1D))
      (-(Complex.I / (hbar : ℂ)) •
        continuumRealPotentialSchrodingerHamiltonian1D κ potential hpotential
          ⟨propagator t (ψ : ContinuumL2Wavefunction1D), preserves_domain t ψ⟩)
      t

variable {κ : ℝ} {potential : ℝ → ℝ}
variable {hpotential : MemLp (fun x => (potential x : ℂ)) ∞ (volume : Measure ℝ)}
variable (evolution : ContinuumSchrodingerEvolution1D κ potential hpotential)

/-- Positivity of `ℏ` implies the nonzero hypothesis used by Schrödinger scaling. -/
theorem ContinuumSchrodingerEvolution1D.hbar_ne_zero : evolution.hbar ≠ 0 :=
  ne_of_gt evolution.hbar_pos

/-- Bundle the existing propagation laws into a unitary time action on L². -/
noncomputable def ContinuumSchrodingerEvolution1D.propagatorGroup :
    Multiplicative ℝ →* unitary (ContinuumL2Wavefunction1D →L[ℂ] ContinuumL2Wavefunction1D) where
  toFun t := ⟨evolution.propagator t.toAdd, by
    rw [Unitary.mem_iff, evolution.propagator_star, ← evolution.propagator_add,
      ← evolution.propagator_add]
    simp [evolution.propagator_zero]⟩
  map_one' := Subtype.ext evolution.propagator_zero
  map_mul' t s := Subtype.ext (evolution.propagator_add t.toAdd s.toAdd)

/-- On the Hamiltonian domain, the unbounded Hamiltonian is the same physical
infinitesimal generator of time translations as in bounded quantum theory. -/
theorem ContinuumSchrodingerEvolution1D.hamiltonian_eq_timeGenerator
    (ψ : continuumH2Domain1D) :
    continuumRealPotentialSchrodingerHamiltonian1D κ potential hpotential ψ =
      (Complex.I * (evolution.hbar : ℂ)) •
        evolution.propagatorGroup.infinitesimalGenerator id (ψ : ContinuumL2Wavefunction1D)
          (evolution.hasDerivAt_propagator_apply 0 ψ).differentiableAt := by
  unfold MonoidHom.infinitesimalGenerator
  symm
  apply QuantumTheory.smul_deriv_eq_of_schrodingerDerivative
    evolution.hbar evolution.hbar_ne_zero
  let H := continuumRealPotentialSchrodingerHamiltonian1D κ potential hpotential
  have hψ : (⟨evolution.propagator 0 (ψ : ContinuumL2Wavefunction1D),
      evolution.preserves_domain 0 ψ⟩ : H.domain) = (show H.domain from ψ) := by
    apply Subtype.ext
    change evolution.propagator 0 (ψ : ContinuumL2Wavefunction1D) = ψ.val
    rw [evolution.propagator_zero, one_apply_eq_self]
  have h := evolution.hasDerivAt_propagator_apply 0 ψ
  have he := congrArg (fun z : H.domain => (-(Complex.I / (evolution.hbar : ℂ))) • H z) hψ
  exact HasDerivAt.congr_deriv h he

/-- The abstract Schrödinger propagator preserves the physical `L²` norm. -/
@[simp]
theorem ContinuumSchrodingerEvolution1D.norm_propagator_apply
    (t : ℝ) (ψ : ContinuumL2Wavefunction1D) :
    ‖evolution.propagator t ψ‖ = ‖ψ‖ := by
  apply ContinuousLinearMap.norm_map_of_mem_unitary
  exact (evolution.propagatorGroup (Multiplicative.ofAdd t)).property

end
end Continuum
end SingleParticle
end QuantumMechanics
