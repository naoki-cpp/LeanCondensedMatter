import Mathlib.Tactic.Ring
import LeanCondensedMatter.QuantumTheory.LinearResponse.Lehmann.FiniteTable
import LeanCondensedMatter.QuantumTheory.LinearResponse.Lehmann.Eigenbasis.Data
import LeanCondensedMatter.QuantumTheory.LinearResponse.Lehmann.Eigenbasis.Dynamics
import LeanCondensedMatter.QuantumTheory.LinearResponse.Lehmann.Eigenbasis.FrequencyDomain
import LeanCondensedMatter.QuantumTheory.LinearResponse.Frequency.InfiniteTime

set_option linter.style.header false

/-! # Scalar evaluation tables from eigenbasis operator data -/

namespace QuantumTheory
namespace LinearResponse

open Set MeasureTheory

noncomputable section

variable {H ι : Type*}
variable [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Forget an operator-level eigenbasis response problem to the scalar data needed for finite
Lehmann evaluation. -/
noncomputable def finiteLehmannTableOfEigenbasis
    (system : BoundedFreeSystem H)
    (data : EnergyEigenbasisLehmannData system ι)
    (A B : H →L[ℂ] H) : FiniteLehmannTable ι where
  energy := data.energy
  probability := data.probability
  matrixA := fun m n => inner ℂ (data.basis m) (A (data.basis n))
  matrixB := fun m n => inner ℂ (data.basis m) (B (data.basis n))

/-- The scalar adapter preserves the canonical ordered transition exactly. -/
@[simp]
theorem finiteLehmannTableTransitionData_ofEigenbasis
    (system : BoundedFreeSystem H)
    (data : EnergyEigenbasisLehmannData system ι)
    (A B : H →L[ℂ] H) (mn : ι × ι) :
    finiteLehmannTableTransitionData system.hbar
        (finiteLehmannTableOfEigenbasis system data A B) mn =
      eigenbasisTransitionData system data A B mn := rfl

/-- For a finite spectral index, scalar-table evaluation is exactly the theorem-level eigenbasis
Lehmann series.  This is the main operator-to-calculation bridge. -/
theorem finiteLehmannTableResponse_ofEigenbasis
    [Fintype ι]
    (system : BoundedFreeSystem H)
    (data : EnergyEigenbasisLehmannData system ι)
    (A B : H →L[ℂ] H) (omega eta : ℝ) :
    finiteLehmannTableResponse system.hbar omega eta
        (finiteLehmannTableOfEigenbasis system data A B) =
      eigenbasisLehmannSeries system data A B omega eta Summable.of_finite := by
  rw [eigenbasisLehmannSeries_eq_finite_sum]
  simp [finiteLehmannTableResponse, LehmannTransitionData.frequencyTerm]

/-- The complex-energy spectral response of a channel includes the
frequency-independent measured-observable variation. The same finite
rational function supplies its positive Matsubara and regulated real-frequency
values; evaluation at a pole is not a boundary limit. -/
def ResponseChannel.finiteComplexEnergyResponse
    [Fintype ι] (channel : ResponseChannel H)
    (system : BoundedFreeSystem H)
    (data : EnergyEigenbasisLehmannData system ι) (z : ℂ) : ℂ :=
  finiteLehmannTableComplexEnergyResponse
    (finiteLehmannTableOfEigenbasis system data channel.measured channel.source) z +
      (eigenbasisDensityOperator system data).expectation channel.observableVariation

/-- With the source perturbation `−F B`, the signed leading spectral weight is
the expectation of `BA − AB`. No Gibbs hypothesis or simple spectrum is required. -/
theorem sum_transitionNumerator_eq_eigenbasisExpectation_reverse_commutator
    [Fintype ι] (system : BoundedFreeSystem H)
    (data : EnergyEigenbasisLehmannData system ι) (A B : H →L[ℂ] H) :
    (∑ mn : ι × ι,
      (finiteLehmannTableOfEigenbasis system data A B).transitionNumerator mn.1 mn.2) =
      (eigenbasisDensityOperator system data).expectation (B * A - A * B) := by
  rw [← neg_sub (A * B) (B * A), map_neg,
    ← (hasSum_eigenbasisCommutator system data A B).tsum_eq, tsum_fintype,
    ← Finset.sum_neg_distrib]
  simp only [FiniteLehmannTable.transitionNumerator, finiteLehmannTableOfEigenbasis,
    ← neg_mul, ← Complex.ofReal_neg, neg_sub]

/-- Finite spectral f-sum rule for the source convention `−F B`.
Summing both transition directions with the signed energy gap gives
the expectation of [B, [H, A]]. Degenerate transitions carry zero weight. -/
theorem sum_energyGap_mul_transitionNumerator_eq_double_commutator
    [Fintype ι] (system : BoundedFreeSystem H)
    (data : EnergyEigenbasisLehmannData system ι) (A B : H →L[ℂ] H) :
    (∑ mn : ι × ι, ((data.energy mn.1 - data.energy mn.2 : ℝ) : ℂ) *
      (finiteLehmannTableOfEigenbasis system data A B).transitionNumerator mn.1 mn.2) =
      (eigenbasisDensityOperator system data).expectation
        (B * (system.hamiltonian.1 * A - A * system.hamiltonian.1) -
          (system.hamiltonian.1 * A - A * system.hamiltonian.1) * B) := by
  rw [← sum_transitionNumerator_eq_eigenbasisExpectation_reverse_commutator]
  refine Finset.sum_congr rfl fun mn _ => ?_
  simp only [FiniteLehmannTable.transitionNumerator, finiteLehmannTableOfEigenbasis,
    EnergyEigenbasisLehmannData.hamiltonianCommutator_matrixEntry system data A]
  ac_rfl

/-- Density f-sum on a finite momentum grid. The two Fourier density vertices
shift the one-particle basis by opposite momenta. The exact result retains
the band second difference, including transitions across the grid boundary. -/
theorem densityMode_double_commutator_eq_sum_secondDifference
    [Fintype ι] (system : BoundedFreeSystem H)
    (data : EnergyEigenbasisLehmannData system ι) (σ : Equiv.Perm ι)
    (A B : H →L[ℂ] H) (hA : ∀ j, A (data.basis j) = data.basis (σ j))
    (hB : ∀ j, B (data.basis j) = data.basis (σ.symm j)) :
    (eigenbasisDensityOperator system data).expectation
        (B * (system.hamiltonian.1 * A - A * system.hamiltonian.1) -
          (system.hamiltonian.1 * A - A * system.hamiltonian.1) * B) =
      ((∑ j, data.probability j *
        (data.energy (σ j) + data.energy (σ.symm j) - 2 * data.energy j) : ℝ) : ℂ) := by
  classical
  rw [← sum_energyGap_mul_transitionNumerator_eq_double_commutator,
    Fintype.sum_prod_type, Finset.sum_comm]
  let E := data.energy
  let p := data.probability
  trans ((∑ j, (E (σ j) - E j) * (p j - p (σ j)) : ℝ) : ℂ)
  · rw [Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_eq_single (σ j)]
    · simp [FiniteLehmannTable.transitionNumerator, finiteLehmannTableOfEigenbasis,
        hA, hB, orthonormal_iff_ite.mp data.basis.orthonormal, E, p]
    · intro i _ hi
      simp [FiniteLehmannTable.transitionNumerator, finiteLehmannTableOfEigenbasis,
        hA, orthonormal_iff_ite.mp data.basis.orthonormal, hi]
    · simp
  apply congrArg Complex.ofReal
  simp only [mul_sub, Finset.sum_sub_distrib]
  rw [← Equiv.sum_comp σ.symm (fun j => (E (σ j) - E j) * p (σ j))]
  simp only [Equiv.apply_symm_apply, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  dsimp [E, p]
  ring

/-- The contact term preserves holomorphy in the open upper half-plane. -/
theorem ResponseChannel.analyticOnNhd_finiteComplexEnergyResponse
    [Fintype ι] (channel : ResponseChannel H)
    (system : BoundedFreeSystem H)
    (data : EnergyEigenbasisLehmannData system ι) :
    AnalyticOnNhd ℂ (channel.finiteComplexEnergyResponse system data) {z : ℂ | 0 < z.im} := by
  intro z hz
  exact (analyticOnNhd_finiteLehmannTableComplexEnergyResponse
    (finiteLehmannTableOfEigenbasis system data channel.measured channel.source) z hz).add
      analyticAt_const

/-- At every real frequency and positive switching rate the channel's
complex-energy function equals its causal adiabatic response. -/
theorem ResponseChannel.infiniteTimeAdiabaticResponse_eq_finiteComplexEnergyResponse
    [Fintype ι] (channel : ResponseChannel H)
    (system : BoundedFreeSystem H)
    (data : EnergyEigenbasisLehmannData system ι) (ω η : ℝ) (hη : 0 < η) :
    channel.infiniteTimeAdiabaticResponse (freePropagatorGroup system) system.hbar
        ((eigenbasisDensityOperator system data).expectation) ω η
        (adiabaticIntegrable_of_bounded_pos system _ _ _ ω η hη).lag =
      channel.finiteComplexEnergyResponse system data
        ((system.hbar : ℂ) * (ω : ℂ) + Complex.I * ((system.hbar : ℂ) * (η : ℂ))) := by
  unfold ResponseChannel.infiniteTimeAdiabaticResponse
  rw [infiniteTimeAdiabaticTransform_commutator_eq_susceptibility _ _ _ _ _ _ _
      (adiabaticIntegrable_of_bounded_pos system (eigenbasisDensityOperator system data).expectation
        channel.measured channel.source ω η hη).integrable,
    adiabaticFrequencyDomainSusceptibility_eigenbasis_eq_lehmannSeries
      system data channel.measured channel.source ω η hη,
    ← finiteLehmannTableResponse_ofEigenbasis, finiteLehmannTableResponse_eq_complexEnergyResponse
      _ _ _ _ system.hbar_pos.ne']
  rfl

end
end LinearResponse
end QuantumTheory
