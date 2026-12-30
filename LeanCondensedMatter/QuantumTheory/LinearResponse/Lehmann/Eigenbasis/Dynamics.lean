import LeanCondensedMatter.Math.FunctionalAnalysis.InnerProductSpace.HilbertBasis
import LeanCondensedMatter.QuantumTheory.Dynamics.Eigenstate
import LeanCondensedMatter.QuantumTheory.DensityOperator.Diagonal
import LeanCondensedMatter.QuantumTheory.Dynamics.ConservationLaws
import LeanCondensedMatter.QuantumTheory.Dynamics.HeisenbergDerivation
import LeanCondensedMatter.QuantumTheory.LinearResponse.Lehmann.Eigenbasis.Data
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Topology.Algebra.InfiniteSum.Ring

set_option linter.style.header false

/-!
# Eigenbasis density states and free dynamics

This module supplies the state and dynamics bridge needed to identify the countable eigenbasis
Lehmann series with the retarded susceptibility.

An `EnergyEigenbasisLehmannData` probability distribution is first realized as the canonical diagonal
`DensityOperator`. Its normalized expectation is then obtained through
`DensityOperator.expectation`; no parallel linear-functional construction is retained.
The module proves that this density state commutes with the Hamiltonian and derives stationarity
from the general conservation law. Compare Rostami et al., arXiv:2102.04425, Eq. (40)
and Appendix B after Eq. (B.1): diagonality suffices for stationarity, without Gibbs
weights, nondegeneracy or equal populations at degenerate energies.

Completeness gives the ordered product expansion. Exchanging the two indices in the reverse
product gives the commutator sum. The frequency-domain representation handles time integration.
-/

namespace QuantumTheory
namespace LinearResponse

noncomputable section

open scoped InnerProduct

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {ι : Type*}
variable (system : BoundedFreeSystem H)

/-- The Hamiltonian commutator multiplies each energy-basis matrix entry
by the row energy minus the column energy, including repeated eigenvalues. -/
theorem EnergyEigenbasisLehmannData.hamiltonianCommutator_matrixEntry
    (data : EnergyEigenbasisLehmannData system ι) (X : H →L[ℂ] H) (n m : ι) :
    inner ℂ (data.basis n)
      ((system.hamiltonian.1 * X - X * system.hamiltonian.1) (data.basis m)) =
      ((data.energy n - data.energy m : ℝ) : ℂ) *
        inner ℂ (data.basis n) (X (data.basis m)) := by
  have hK : ContinuousLinearMap.adjoint system.hamiltonian.1 = system.hamiltonian.1 := by
    simpa only [ContinuousLinearMap.star_eq_adjoint] using system.hamiltonian.2.star_eq
  have hleft : inner ℂ (data.basis n) ((system.hamiltonian.1 * X) (data.basis m)) =
      (data.energy n : ℂ) * inner ℂ (data.basis n) (X (data.basis m)) := by
    rw [mul_apply_eq_comp, ← ContinuousLinearMap.adjoint_inner_left, hK,
      data.hamiltonian_apply_basis, inner_smul_left, Complex.conj_ofReal]
  have hright : inner ℂ (data.basis n) ((X * system.hamiltonian.1) (data.basis m)) =
      (data.energy m : ℂ) * inner ℂ (data.basis n) (X (data.basis m)) := by
    rw [mul_apply_eq_comp, data.hamiltonian_apply_basis, map_smul, inner_smul_right]
  rw [sub_apply, inner_sub_right, hleft, hright, Complex.ofReal_sub, sub_mul]

/-- The canonical density operator represented by the eigenbasis probabilities. -/
noncomputable def eigenbasisDensityOperator
    (data : EnergyEigenbasisLehmannData system ι) : DensityOperator H :=
  diagonalDensityOperator data.basis data.probability
    data.probability_nonneg data.probability_hasSum.summable
    (by simp [data.probability_hasSum.tsum_eq])

/-- The eigenbasis density operator acts diagonally with the original normalized probabilities. -/
@[simp]
theorem eigenbasisDensityOperator_apply_basis
    (data : EnergyEigenbasisLehmannData system ι) (i : ι) :
    (eigenbasisDensityOperator system data).op (data.basis i) =
      (data.probability i : ℂ) • data.basis i := by
  have hZ : (∑' j, data.probability j) ≠ 0 :=
    data.probability_hasSum.tsum_eq.trans_ne one_ne_zero
  simpa [eigenbasisDensityOperator, Real.normalizedWeight,
    data.probability_hasSum.tsum_eq] using
    diagonalDensityOperator_apply_basis data.basis data.probability
      data.probability_nonneg data.probability_hasSum.summable
      (by simp [data.probability_hasSum.tsum_eq]) i

/-- The eigenbasis density operator commutes with the Hamiltonian because both are diagonal in the
same Hilbert basis. -/
theorem commute_hamiltonian_eigenbasisDensityOperator
    (data : EnergyEigenbasisLehmannData system ι) :
    Commute system.hamiltonian.1 (eigenbasisDensityOperator system data).op := by
  change system.hamiltonian.1 * (eigenbasisDensityOperator system data).op =
    (eigenbasisDensityOperator system data).op * system.hamiltonian.1
  refine data.basis.ext_continuousLinearMap fun i => ?_
  simp [mul_apply_eq_comp, data.hamiltonian_apply_basis, smul_smul, mul_comm]

@[simp]
theorem eigenbasisDensityOperator_expectation_apply
    (data : EnergyEigenbasisLehmannData system ι)
    (A : H →L[ℂ] H) :
    (eigenbasisDensityOperator system data).expectation A =
      ∑' i, (data.probability i : ℂ) *
        inner ℂ (data.basis i) (A (data.basis i)) := by
  exact ((eigenbasisDensityOperator system data).hasSum_expectation_diagonal
    A data.basis data.probability (eigenbasisDensityOperator_apply_basis system data)).tsum_eq.symm

/-- Expand the expectation of an arbitrary ordered operator product in the
energy basis. No time evolution or self-adjointness of the factors is required. -/
theorem eigenbasisExpectation_mul_eq_tsum
    (data : EnergyEigenbasisLehmannData system ι)
    (A B : H →L[ℂ] H) :
    (eigenbasisDensityOperator system data).expectation (A * B) =
      ∑' mn : ι × ι, eigenbasisForwardWeight system data A B mn := by
  have hs := Summable.of_norm (summable_norm_eigenbasisForwardWeight system data A B)
  have hdiag := (eigenbasisDensityOperator system data).hasSum_expectation_diagonal
    (A * B) data.basis data.probability (eigenbasisDensityOperator_apply_basis system data)
  refine hdiag.unique (hs.hasSum.prod_fiberwise ?_)
  intro m
  simp only [mul_apply_eq_comp]
  have hinner := data.basis.hasSum_inner_mul_inner
    ((ContinuousLinearMap.adjoint A) (data.basis m)) (B (data.basis m))
  simpa only [ContinuousLinearMap.adjoint_inner_left, eigenbasisForwardWeight, mul_assoc]
    using hinner.mul_left (data.probability m : ℂ)

/-- The commutator in a diagonal state has a convergent spectral expansion.
The index set may be infinite and the energies may be degenerate. -/
theorem hasSum_eigenbasisCommutator
    (data : EnergyEigenbasisLehmannData system ι) (A B : H →L[ℂ] H) :
    HasSum (fun mn : ι × ι =>
      ((data.probability mn.1 - data.probability mn.2 : ℝ) : ℂ) *
        inner ℂ (data.basis mn.1) (A (data.basis mn.2)) *
        inner ℂ (data.basis mn.2) (B (data.basis mn.1)))
      ((eigenbasisDensityOperator system data).expectation (A * B - B * A)) := by
  rw [map_sub, eigenbasisExpectation_mul_eq_tsum, eigenbasisExpectation_mul_eq_tsum]
  have hs (X Y : H →L[ℂ] H) :=
    (Summable.of_norm (summable_norm_eigenbasisForwardWeight system data X Y)).hasSum
  refine ((hs A B).sub ((Equiv.prodComm ι ι).hasSum_iff.mpr (hs B A))).congr_fun ?_
  intro mn
  simp only [Function.comp_apply, Equiv.prodComm_apply, Prod.swap, eigenbasisForwardWeight,
    Complex.ofReal_sub]
  ring

/-- Summing the physical transition weights gives the equal-time response. -/
theorem hasSum_eigenbasisTransitionWeight
    (data : EnergyEigenbasisLehmannData system ι) (A B : H →L[ℂ] H) :
    HasSum (fun mn : ι × ι => (eigenbasisTransitionData system data A B mn).weight)
      (ConservationLaw.heisenbergScale system.hbar *
        (eigenbasisDensityOperator system data).expectation (A * B - B * A)) := by
  have _hhbar := system.hbar_pos.ne'
  simpa only [eigenbasisTransitionData, orderedLehmannTransitionData_weight,
    orderedLehmannTransitionWeight, ConservationLaw.heisenbergScale, mul_assoc] using
    (hasSum_eigenbasisCommutator system data A B).mul_left (Complex.I / (system.hbar : ℂ))

/-- The complex transition weights are absolutely summable. -/
theorem summable_norm_eigenbasisTransitionWeight
    (data : EnergyEigenbasisLehmannData system ι) (A B : H →L[ℂ] H) :
    Summable (fun mn : ι × ι => ‖(eigenbasisTransitionData system data A B mn).weight‖) :=
  (hasSum_eigenbasisTransitionWeight system data A B).summable.norm

/-- The canonical eigenbasis density expectation is stationary under the free dynamics. -/
theorem isStationary_eigenbasisDensityOperator
    (data : EnergyEigenbasisLehmannData system ι) :
    IsStationary (freePropagatorGroup system) ((eigenbasisDensityOperator system data).expectation) := by
  exact isStationary_expectation_of_commute_hamiltonian system
      (eigenbasisDensityOperator system data)
      (commute_hamiltonian_eigenbasisDensityOperator system data)

end
end LinearResponse
end QuantumTheory
