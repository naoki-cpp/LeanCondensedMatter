import LeanCondensedMatter.QuantumTheory.Dynamics.Eigenstate
import LeanCondensedMatter.QuantumTheory.LinearResponse.Lehmann.Eigenbasis.Dynamics
import LeanCondensedMatter.QuantumTheory.LinearResponse.Response.RetardedSusceptibility
import Mathlib.Algebra.Lie.OfAssociative

set_option linter.style.header false

/-!
# Time-domain eigenbasis Lehmann representation

The time and frequency representations use the same ordered transitions.
Absolute summability follows from bounded observables and normalized nonnegative
probabilities. Stationarity of a diagonal state reduces the two-time kernel to a lag;
no assumption of equal populations at degeneracy is needed.

On the causal half-line the result is

`χᴿ_AB(τ) = ∑' (m,n), Wₘₙ exp (i (Eₘ - Eₙ) τ / ℏ)`,

where

`Wₘₙ = (i / ℏ) (pₘ - pₙ) Aₘₙ Bₙₘ`.

Rostami et al., arXiv:2102.04425, Eqs. (5), (7), (12), (39)–(41), use `+F B`.
Here `−F B` reverses the overall sign, not the order of the matrix elements.
-/

namespace QuantumTheory
namespace LinearResponse

attribute [local instance 100] LieRing.ofAssociativeRing

noncomputable section

open scoped InnerProduct

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {ι : Type*}
variable (system : BoundedFreeSystem H)

/-- One physical time-domain Lehmann transition, evaluated from the canonical transition
record. -/
noncomputable def eigenbasisTimeDomainTerm
    (data : EnergyEigenbasisLehmannData system ι)
    (A B : H →L[ℂ] H) (τ : ℝ) (mn : ι × ι) : ℂ :=
  (eigenbasisTransitionData system data A B mn).timeTerm τ

/-- The countable time-domain eigenbasis Lehmann series. -/
noncomputable def eigenbasisTimeDomainSeries
    (data : EnergyEigenbasisLehmannData system ι)
    (A B : H →L[ℂ] H) (τ : ℝ) : ℂ :=
  have _hs : Summable (eigenbasisTimeDomainTerm system data A B τ) := by
    apply Summable.of_norm
    simpa only [eigenbasisTimeDomainTerm, LehmannTransitionData.norm_timeTerm] using
      summable_norm_eigenbasisTransitionWeight system data A B
  ∑' mn : ι × ι, eigenbasisTimeDomainTerm system data A B τ mn

/-- The physical commutator susceptibility equals the countable time-domain Lehmann series. -/
theorem commutatorSusceptibility_eigenbasis_eq_timeDomainSeries
    (data : EnergyEigenbasisLehmannData system ι)
    (A B : H →L[ℂ] H) (τ : ℝ) :
    commutatorSusceptibility (freePropagatorGroup system) system.hbar
        ((eigenbasisDensityOperator system data).expectation) A B τ 0 =
      eigenbasisTimeDomainSeries system data A B τ := by
  have _hhbar := system.hbar_pos.ne'
  rw [commutatorSusceptibility, eigenbasisTimeDomainSeries]
  simp only [heisenbergEvolution_zero, LieRing.of_associative_ring_bracket]
  refine (hasSum_eigenbasisTransitionWeight system data
    (heisenbergEvolution (freePropagatorGroup system) τ A) B).tsum_eq.symm.trans ?_
  apply tsum_congr
  intro mn
  simp only [eigenbasisTimeDomainTerm, LehmannTransitionData.timeTerm, eigenbasisTransitionData,
    orderedLehmannTransitionData_energyGap, orderedLehmannEnergyGap,
    orderedLehmannTransitionData_weight, orderedLehmannTransitionWeight,
    inner_heisenbergEvolution_of_eigenvectors system
      (data.basis mn.2) (data.basis mn.1) (data.energy mn.2) (data.energy mn.1)
      (data.hamiltonian_apply_basis mn.2) (data.hamiltonian_apply_basis mn.1) A τ]
  ac_rfl

/-- In a stationary diagonal ensemble the retarded susceptibility at two
ordered times has the Lehmann expansion at their difference. -/
theorem retardedSusceptibility_eigenbasis_eq_timeDomainSeries_of_le
    (data : EnergyEigenbasisLehmannData system ι)
    (A B : H →L[ℂ] H) {t s : ℝ} (hst : s ≤ t) :
    retardedSusceptibility (freePropagatorGroup system) system.hbar
        ((eigenbasisDensityOperator system data).expectation) A B t s =
      eigenbasisTimeDomainSeries system data A B (t - s) := by
  rw [retardedSusceptibility_eq_timeDifference_of_stationary _ _ _
      (isStationary_eigenbasisDensityOperator system data),
    retardedSusceptibility_eq_commutatorSusceptibility_of_le _ _ _ _ _ (sub_nonneg.mpr hst)]
  exact commutatorSusceptibility_eigenbasis_eq_timeDomainSeries system data A B (t - s)

end
end LinearResponse
end QuantumTheory
