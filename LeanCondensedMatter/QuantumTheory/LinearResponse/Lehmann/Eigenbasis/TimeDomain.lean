import LeanCondensedMatter.QuantumTheory.LinearResponse.Dynamics.Eigenstate
import LeanCondensedMatter.QuantumTheory.LinearResponse.Lehmann.Eigenbasis.Dynamics
import LeanCondensedMatter.QuantumTheory.LinearResponse.Frequency.Susceptibility
import Mathlib.Topology.Algebra.InfiniteSum.Module
import Mathlib.Algebra.Lie.OfAssociative

set_option linter.style.header false

/-!
# Time-domain eigenbasis Lehmann representation

This module identifies the causal commutator susceptibility of the diagonal eigenbasis expectation
with its countable transition series.  Each physical term projects its weight from the canonical
`LehmannTransitionData` adapter defined in `Lehmann.lean`; the corresponding energy gap is the same
record field used by the frequency-domain path.  Absolute summability of the ordered products follows from bounded observables and
normalized nonnegative probabilities.

On the causal half-line the result is

`χᴿ_AB(τ) = ∑' (m,n), Wₘₙ exp (i (Eₘ - Eₙ) τ / ℏ)`,

where

`Wₘₙ = (i / ℏ) (pₘ - pₙ) Aₘₙ Bₙₘ`.

The exchange of this
transition series with the fixed-rate Bochner time integral is left to the next module.
-/

namespace QuantumTheory
namespace LinearResponse

attribute [local instance 100] LieRing.ofAssociativeRing

noncomputable section

open scoped InnerProduct

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {ι : Type*}
variable (system : BoundedFreeSystem H)

/-- Relative transition phases have unit norm. -/
@[simp]
theorem norm_eigenbasisTransitionPhase
    (data : EnergyEigenbasisLehmannData system ι)
    (m n : ι) (t : ℝ) :
    ‖eigenbasisTransitionPhase system data m n t‖ = 1 := by
  rw [eigenbasisTransitionPhase, Complex.norm_exp]
  simp

/-- One forward ordered transition at time `τ`. -/
noncomputable def eigenbasisForwardTimeTerm
    (data : EnergyEigenbasisLehmannData system ι)
    (A B : H →L[ℂ] H) (τ : ℝ) (mn : ι × ι) : ℂ :=
  eigenbasisForwardWeight system data A B mn *
    eigenbasisTransitionPhase system data mn.1 mn.2 τ

/-- One backward ordered transition at time `τ`. -/
noncomputable def eigenbasisBackwardTimeTerm
    (data : EnergyEigenbasisLehmannData system ι)
    (A B : H →L[ℂ] H) (τ : ℝ) (mn : ι × ι) : ℂ :=
  eigenbasisBackwardWeight system data A B mn *
    eigenbasisTransitionPhase system data mn.2 mn.1 τ

/-- One physical time-domain Lehmann transition, evaluated from the canonical transition
record. -/
noncomputable def eigenbasisTimeDomainTerm
    (data : EnergyEigenbasisLehmannData system ι)
    (A B : H →L[ℂ] H) (τ : ℝ) (mn : ι × ι) : ℂ :=
  (eigenbasisTransitionData system data A B mn).timeTerm τ

/-- The canonical transition time term agrees with the operator-derived Heisenberg phase. -/
theorem eigenbasisTimeDomainTerm_eq_weight_mul_transitionPhase
    (data : EnergyEigenbasisLehmannData system ι)
    (A B : H →L[ℂ] H) (τ : ℝ) (mn : ι × ι) :
    eigenbasisTimeDomainTerm system data A B τ mn =
      (eigenbasisTransitionData system data A B mn).weight *
        eigenbasisTransitionPhase system data mn.1 mn.2 τ := by
  simp [eigenbasisTimeDomainTerm, LehmannTransitionData.timeTerm,
    eigenbasisTransitionPhase]

/-- The countable time-domain eigenbasis Lehmann series. -/
noncomputable def eigenbasisTimeDomainSeries
    (data : EnergyEigenbasisLehmannData system ι)
    (A B : H →L[ℂ] H) (τ : ℝ) : ℂ :=
  ∑' mn : ι × ι, eigenbasisTimeDomainTerm system data A B τ mn

/-- Absolute summability of the forward weights is preserved by the unit transition phase. -/
theorem summable_eigenbasisForwardTimeTerm
    (data : EnergyEigenbasisLehmannData system ι)
    (A B : H →L[ℂ] H) (τ : ℝ) :
    Summable (eigenbasisForwardTimeTerm system data A B τ) := by
  apply (summable_norm_eigenbasisForwardWeight system data A B).of_norm_bounded
  intro mn
  simp [eigenbasisForwardTimeTerm]

/-- Absolute summability of the backward weights is preserved by the unit transition phase. -/
theorem summable_eigenbasisBackwardTimeTerm
    (data : EnergyEigenbasisLehmannData system ι)
    (A B : H →L[ℂ] H) (τ : ℝ) :
    Summable (eigenbasisBackwardTimeTerm system data A B τ) := by
  apply (summable_norm_eigenbasisForwardWeight system data B A).of_norm_bounded
  intro mn
  simp [eigenbasisBackwardTimeTerm, eigenbasisBackwardWeight, eigenbasisForwardWeight]

/-- Expand the expectation of an arbitrary ordered operator product in the
energy basis. No time evolution or self-adjointness of the factors is required. -/
theorem eigenbasisExpectation_mul_eq_tsum
    (data : EnergyEigenbasisLehmannData system ι)
    (A B : H →L[ℂ] H) :
    eigenbasisNormalizedExpectation system data (A * B) =
      ∑' mn : ι × ι, eigenbasisForwardWeight system data A B mn := by
  rw [eigenbasisNormalizedExpectation_apply]
  have hs := Summable.of_norm (summable_norm_eigenbasisForwardWeight system data A B)
  rw [hs.tsum_prod]
  apply tsum_congr
  intro m
  simp only [mul_apply_eq_comp]
  have hinner := data.basis.hasSum_inner_mul_inner
    (A† (data.basis m)) (B (data.basis m))
  have hscaled := hinner.mul_left (data.probability m : ℂ)
  rw [← ContinuousLinearMap.adjoint_inner_left, ← hscaled.tsum_eq]
  apply tsum_congr
  intro n
  rw [ContinuousLinearMap.adjoint_inner_left]
  unfold eigenbasisForwardWeight
  ring

/-- Expansion of `ω(A_I(τ) B)` into the forward ordered transition series. -/
theorem eigenbasisExpectation_heisenberg_mul_eq_tsum
    (data : EnergyEigenbasisLehmannData system ι)
    (A B : H →L[ℂ] H) (τ : ℝ) :
    eigenbasisNormalizedExpectation system data
        (heisenbergEvolution (freePropagatorGroup system) τ A * B) =
      ∑' mn : ι × ι,
        eigenbasisForwardTimeTerm system data A B τ mn := by
  rw [eigenbasisExpectation_mul_eq_tsum]
  apply tsum_congr
  intro mn
  simp only [eigenbasisForwardWeight, eigenbasisForwardTimeTerm,
    eigenbasisTransitionPhase, orderedLehmannEnergyGap]
  rw [inner_heisenbergEvolution_of_eigenvectors system
    (data.basis mn.2) (data.basis mn.1) (data.energy mn.2) (data.energy mn.1)
    (data.hamiltonian_apply_basis mn.2) (data.hamiltonian_apply_basis mn.1) A τ]
  ring

/-- Expansion of `ω(B A_I(τ))` into the backward ordered transition series. -/
theorem eigenbasisExpectation_mul_heisenberg_eq_tsum
    (data : EnergyEigenbasisLehmannData system ι)
    (A B : H →L[ℂ] H) (τ : ℝ) :
    eigenbasisNormalizedExpectation system data
        (B * heisenbergEvolution (freePropagatorGroup system) τ A) =
      ∑' mn : ι × ι,
        eigenbasisBackwardTimeTerm system data A B τ mn := by
  rw [eigenbasisExpectation_mul_eq_tsum]
  apply tsum_congr
  intro mn
  simp only [eigenbasisForwardWeight, eigenbasisBackwardWeight,
    eigenbasisBackwardTimeTerm, eigenbasisTransitionPhase, orderedLehmannEnergyGap]
  rw [inner_heisenbergEvolution_of_eigenvectors system
    (data.basis mn.1) (data.basis mn.2) (data.energy mn.1) (data.energy mn.2)
    (data.hamiltonian_apply_basis mn.1) (data.hamiltonian_apply_basis mn.2) A τ]
  ring

/-- The two ordered transition sums combine into the physical `(pₘ - pₙ)` transition series. -/
theorem eigenbasis_forward_sub_backward_eq_timeDomainSeries
    (data : EnergyEigenbasisLehmannData system ι)
    (A B : H →L[ℂ] H) (τ : ℝ) :
    (Complex.I / (system.hbar : ℂ)) *
        ((∑' mn : ι × ι,
            eigenbasisForwardTimeTerm system data A B τ mn) -
          ∑' mn : ι × ι,
            eigenbasisBackwardTimeTerm system data A B τ mn) =
      eigenbasisTimeDomainSeries system data A B τ := by
  have hforward := summable_eigenbasisForwardTimeTerm system data A B τ
  have hbackward := summable_eigenbasisBackwardTimeTerm system data A B τ
  have hbackwardSwap : Summable fun mn : ι × ι =>
      eigenbasisBackwardTimeTerm system data A B τ mn.swap := by
    change Summable
      (eigenbasisBackwardTimeTerm system data A B τ ∘ Prod.swap)
    exact hbackward.comp_injective (Equiv.prodComm ι ι).injective
  have hswap :
      (∑' mn : ι × ι,
          eigenbasisBackwardTimeTerm system data A B τ mn) =
        ∑' mn : ι × ι,
          eigenbasisBackwardTimeTerm system data A B τ mn.swap := by
    symm
    simpa using (Equiv.prodComm ι ι).tsum_eq
      (eigenbasisBackwardTimeTerm system data A B τ)
  rw [hswap]
  rw [← hforward.tsum_sub hbackwardSwap]
  rw [← tsum_mul_left]
  rw [eigenbasisTimeDomainSeries]
  apply tsum_congr
  intro mn
  rw [eigenbasisTimeDomainTerm_eq_weight_mul_transitionPhase]
  simp [eigenbasisTransitionData,
    orderedLehmannTransitionWeight, eigenbasisForwardTimeTerm, eigenbasisForwardWeight,
    eigenbasisBackwardTimeTerm, eigenbasisBackwardWeight]
  ring

/-- The physical commutator susceptibility equals the countable time-domain Lehmann series. -/
theorem commutatorSusceptibility_eigenbasis_eq_timeDomainSeries
    (data : EnergyEigenbasisLehmannData system ι)
    (A B : H →L[ℂ] H) (τ : ℝ) :
    commutatorSusceptibility (freePropagatorGroup system) system.hbar
        (eigenbasisNormalizedExpectation system data) A B τ 0 =
      eigenbasisTimeDomainSeries system data A B τ := by
  rw [commutatorSusceptibility]
  simp only [heisenbergEvolution_zero, LieRing.of_associative_ring_bracket]
  rw [map_sub]
  rw [eigenbasisExpectation_heisenberg_mul_eq_tsum system data A B τ]
  rw [eigenbasisExpectation_mul_heisenberg_eq_tsum system data A B τ]
  exact eigenbasis_forward_sub_backward_eq_timeDomainSeries
    system data A B τ

/-- On the causal half-line, the retarded kernel equals the countable eigenbasis transition
series. -/
theorem retardedTimeDifferenceKernel_eigenbasis_eq_timeDomainSeries_of_nonneg
    (data : EnergyEigenbasisLehmannData system ι)
    (A B : H →L[ℂ] H) {τ : ℝ} (hτ : 0 ≤ τ) :
    retardedTimeDifferenceKernel (freePropagatorGroup system) system.hbar
        (eigenbasisNormalizedExpectation system data) A B τ =
      eigenbasisTimeDomainSeries system data A B τ := by
  rw [retardedTimeDifferenceKernel_eq_commutatorSusceptibility_of_nonneg
    (freePropagatorGroup system) system.hbar (eigenbasisNormalizedExpectation system data) A B hτ]
  exact commutatorSusceptibility_eigenbasis_eq_timeDomainSeries
    system data A B τ

/-- For a finite spectral index, the physical retarded kernel is the usual finite double
transition sum. -/
theorem retardedTimeDifferenceKernel_eigenbasis_eq_finite_sum_of_nonneg
    [Fintype ι] (data : EnergyEigenbasisLehmannData system ι)
    (A B : H →L[ℂ] H) {τ : ℝ} (hτ : 0 ≤ τ) :
    retardedTimeDifferenceKernel (freePropagatorGroup system) system.hbar
        (eigenbasisNormalizedExpectation system data) A B τ =
      ∑ mn : ι × ι,
        eigenbasisTimeDomainTerm system data A B τ mn := by
  rw [retardedTimeDifferenceKernel_eigenbasis_eq_timeDomainSeries_of_nonneg
    system data A B hτ]
  simp [eigenbasisTimeDomainSeries]

end
end LinearResponse
end QuantumTheory
