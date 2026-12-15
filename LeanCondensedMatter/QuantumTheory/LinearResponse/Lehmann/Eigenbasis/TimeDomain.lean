import LeanCondensedMatter.QuantumTheory.LinearResponse.Dynamics.Eigenstate
import LeanCondensedMatter.QuantumTheory.LinearResponse.Lehmann.Eigenbasis.Dynamics
import LeanCondensedMatter.QuantumTheory.LinearResponse.Response.RetardedSusceptibility
import Mathlib.Topology.Algebra.InfiniteSum.Module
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
  ∑' mn : ι × ι, eigenbasisTimeDomainTerm system data A B τ mn

/-- The physical commutator susceptibility equals the countable time-domain Lehmann series. -/
theorem commutatorSusceptibility_eigenbasis_eq_timeDomainSeries
    (data : EnergyEigenbasisLehmannData system ι)
    (A B : H →L[ℂ] H) (τ : ℝ) :
    commutatorSusceptibility (freePropagatorGroup system) system.hbar
        (eigenbasisNormalizedFunctional system data) A B τ 0 =
      eigenbasisTimeDomainSeries system data A B τ := by
  rw [commutatorSusceptibility]
  simp only [heisenbergEvolution_zero, LieRing.of_associative_ring_bracket]
  rw [map_sub, eigenbasisExpectation_mul_eq_tsum, eigenbasisExpectation_mul_eq_tsum]
  let C := heisenbergEvolution (freePropagatorGroup system) τ A
  change (Complex.I / (system.hbar : ℂ)) *
    ((∑' mn : ι × ι, eigenbasisForwardWeight system data C B mn) -
      ∑' mn : ι × ι, eigenbasisForwardWeight system data B C mn) = _
  have hswap :
      (∑' mn : ι × ι, eigenbasisForwardWeight system data B C mn) =
        ∑' mn : ι × ι, eigenbasisForwardWeight system data B C mn.swap := by
    symm
    simpa using (Equiv.prodComm ι ι).tsum_eq
      (eigenbasisForwardWeight system data B C)
  have hs : Summable (fun mn : ι × ι => eigenbasisForwardWeight system data B C mn.swap) :=
    (Summable.of_norm (summable_norm_eigenbasisForwardWeight system data B C)).comp_injective
      (Equiv.prodComm ι ι).injective
  rw [hswap, ← (Summable.of_norm
    (summable_norm_eigenbasisForwardWeight system data C B)).tsum_sub hs,
    ← tsum_mul_left, eigenbasisTimeDomainSeries]
  apply tsum_congr
  intro mn
  simp only [eigenbasisForwardWeight, eigenbasisTimeDomainTerm,
    LehmannTransitionData.timeTerm, eigenbasisTransitionData, C, Prod.swap,
    orderedLehmannTransitionData_energyGap, orderedLehmannEnergyGap,
    orderedLehmannTransitionData_weight, orderedLehmannTransitionWeight,
    inner_heisenbergEvolution_of_eigenvectors system
      (data.basis mn.2) (data.basis mn.1) (data.energy mn.2) (data.energy mn.1)
      (data.hamiltonian_apply_basis mn.2) (data.hamiltonian_apply_basis mn.1) A τ]
  push_cast
  ring

/-- In a stationary diagonal ensemble the retarded susceptibility at two
ordered times has the Lehmann expansion at their difference. -/
theorem retardedSusceptibility_eigenbasis_eq_timeDomainSeries_of_le
    (data : EnergyEigenbasisLehmannData system ι)
    (A B : H →L[ℂ] H) {t s : ℝ} (hst : s ≤ t) :
    retardedSusceptibility (freePropagatorGroup system) system.hbar
        (eigenbasisNormalizedFunctional system data) A B t s =
      eigenbasisTimeDomainSeries system data A B (t - s) := by
  rw [retardedSusceptibility_eq_timeDifference_of_stationary _ _ _
      (isStationary_eigenbasisNormalizedFunctional system data),
    retardedSusceptibility_eq_commutatorSusceptibility_of_le _ _ _ _ _ (sub_nonneg.mpr hst)]
  exact commutatorSusceptibility_eigenbasis_eq_timeDomainSeries system data A B (t - s)

end
end LinearResponse
end QuantumTheory
