import LeanCondensedMatter.QuantumTheory.LinearResponse.Lehmann.Transition
import LeanCondensedMatter.QuantumTheory.Dynamics.Free
import LeanCondensedMatter.Math.FunctionalAnalysis.InnerProductSpace.HilbertBasis
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.Topology.Algebra.InfiniteSum.Basic

set_option linter.style.header false

/-! # Eigenbasis operator realization of Lehmann transitions -/

namespace QuantumTheory
namespace LinearResponse

open Set MeasureTheory

noncomputable section

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Spectral data in an energy eigenbasis for a bounded free system and a diagonal normalized state.

The basis vectors diagonalize `system.hamiltonian`; `probability` gives the corresponding diagonal
state weights. The index type may be infinite. -/
structure EnergyEigenbasisLehmannData
    (system : BoundedFreeSystem H) (ι : Type*) where
  /-- Hilbert basis of energy eigenvectors. -/
  basis : HilbertBasis ι ℂ H
  /-- Energy assigned to each basis vector. -/
  energy : ι → ℝ
  hamiltonian_apply_basis : ∀ i,
    system.hamiltonian.1 (basis i) = (energy i : ℂ) • basis i
  /-- Normalized diagonal probability assigned to each basis vector. -/
  probability : ι → ℝ
  probability_nonneg : ∀ i, 0 ≤ probability i
  probability_hasSum : HasSum probability 1

/-- Equip the spectral theorem's eigenbasis with any normalized nonnegative weights. -/
noncomputable def EnergyEigenbasisLehmannData.ofFinite
    [FiniteDimensional ℂ H] (system : BoundedFreeSystem H)
    (p : Fin (Module.finrank ℂ H) → ℝ) (hp : ∀ i, 0 ≤ p i) (hsum : HasSum p 1) :
    EnergyEigenbasisLehmannData system (Fin (Module.finrank ℂ H)) where
  basis := (system.hamiltonian.2.isSymmetric.eigenvectorBasis rfl).toHilbertBasis
  energy := system.hamiltonian.2.isSymmetric.eigenvalues rfl
  hamiltonian_apply_basis := by
    intro i
    simp only [OrthonormalBasis.coe_toHilbertBasis]
    exact system.hamiltonian.2.isSymmetric.apply_eigenvectorBasis rfl i
  probability := p
  probability_nonneg := hp
  probability_hasSum := hsum

/-- In finite dimension the spectral theorem supplies an actual normalized
eigenbasis state with all probability on a selected eigenvector. No
nondegeneracy or supplied eigenbasis is required. -/
noncomputable def EnergyEigenbasisLehmannData.ofSingleOccupied
    [FiniteDimensional ℂ H] (system : BoundedFreeSystem H)
    (occupied : Fin (Module.finrank ℂ H)) :
    EnergyEigenbasisLehmannData system (Fin (Module.finrank ℂ H)) :=
  .ofFinite system (fun i => if i = occupied then 1 else 0)
    (by intro i; split <;> norm_num) (hasSum_ite_eq occupied 1)

@[simp]
theorem EnergyEigenbasisLehmannData.ofSingleOccupied_probability
    [FiniteDimensional ℂ H] (system : BoundedFreeSystem H) (occupied i : Fin (Module.finrank ℂ H)) :
    (EnergyEigenbasisLehmannData.ofSingleOccupied system occupied).probability i =
      if i = occupied then 1 else 0 := rfl

variable {ι : Type*} (system : BoundedFreeSystem H)

/-- Adapt one operator-level ordered pair to the canonical Lehmann transition data. -/
noncomputable def eigenbasisTransitionData
    (data : EnergyEigenbasisLehmannData system ι)
    (A B : H →L[ℂ] H) (mn : ι × ι) : LehmannTransitionData system.hbar :=
  orderedLehmannTransitionData system.hbar
    (data.energy mn.1) (data.energy mn.2)
    (data.probability mn.1) (data.probability mn.2)
    (inner ℂ (data.basis mn.1) (A (data.basis mn.2)))
    (inner ℂ (data.basis mn.2) (B (data.basis mn.1)))

@[simp]
theorem eigenbasisTransitionData_energyGap
    (data : EnergyEigenbasisLehmannData system ι)
    (A B : H →L[ℂ] H) (mn : ι × ι) :
    (eigenbasisTransitionData system data A B mn).energyGap =
      orderedLehmannEnergyGap (data.energy mn.1) (data.energy mn.2) := rfl

/-- Diagonal eigenbasis transitions have zero physical weight. -/
@[simp]
theorem eigenbasisTransitionData_weight_diag
    (data : EnergyEigenbasisLehmannData system ι)
    (A B : H →L[ℂ] H) (i : ι) :
    (eigenbasisTransitionData system data A B (i, i)).weight = 0 := by
  simp [eigenbasisTransitionData]

/-- The ordered product with diagonal probability `pₘ` entering
`ω(A_I(τ) B)`. -/
noncomputable def eigenbasisForwardWeight
    (data : EnergyEigenbasisLehmannData system ι)
    (A B : H →L[ℂ] H) (mn : ι × ι) : ℂ :=
  (data.probability mn.1 : ℂ) *
    inner ℂ (data.basis mn.1) (A (data.basis mn.2)) *
    inner ℂ (data.basis mn.2) (B (data.basis mn.1))

/-- Ordered matrix-coefficient products are absolutely summable for any normalized
diagonal state and bounded observables. -/
theorem summable_norm_eigenbasisForwardWeight
    (data : EnergyEigenbasisLehmannData system ι) (A B : H →L[ℂ] H) :
    Summable (fun mn : ι × ι => ‖eigenbasisForwardWeight system data A B mn‖) := by
  have hbound (T : H →L[ℂ] H) (i : ι) : ‖T (data.basis i)‖ ≤ ‖T‖ := by
    simpa only [data.basis.orthonormal.1 i, mul_one] using T.le_opNorm (data.basis i)
  refine (data.basis.summable_norm_weighted_inner_mul_inner data.probability
    data.probability_hasSum.summable data.probability_nonneg
    (fun i => (ContinuousLinearMap.adjoint A) (data.basis i)) (fun i => B (data.basis i))
    ‖ContinuousLinearMap.adjoint A‖ ‖B‖ (hbound (ContinuousLinearMap.adjoint A))
    (hbound B)).congr ?_
  intro mn
  simp only [eigenbasisForwardWeight, ContinuousLinearMap.adjoint_inner_left,
    RCLike.ofReal_eq_complex_ofReal]

/-- The eigenbasis Lehmann series at a frequency and rate for which it converges. -/
noncomputable def eigenbasisLehmannSeries
    (data : EnergyEigenbasisLehmannData system ι)
    (A B : H →L[ℂ] H) (omega eta : ℝ)
    (_hs : Summable fun mn : ι × ι =>
      (eigenbasisTransitionData system data A B mn).frequencyTerm omega eta) : ℂ :=
  ∑' mn : ι × ι,
    (eigenbasisTransitionData system data A B mn).frequencyTerm omega eta

/-- For a finite spectral index, the countable-series definition reduces to the usual finite
double sum. -/
theorem eigenbasisLehmannSeries_eq_finite_sum
    [Fintype ι] (data : EnergyEigenbasisLehmannData system ι)
    (A B : H →L[ℂ] H) (omega eta : ℝ) :
    eigenbasisLehmannSeries system data A B omega eta Summable.of_finite =
      ∑ mn : ι × ι,
        (eigenbasisTransitionData system data A B mn).frequencyTerm omega eta := by
  simp [eigenbasisLehmannSeries, LehmannTransitionData.frequencyTerm]

end
end LinearResponse
end QuantumTheory
