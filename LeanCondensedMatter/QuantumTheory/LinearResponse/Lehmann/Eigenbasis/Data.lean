import LeanCondensedMatter.QuantumTheory.LinearResponse.Lehmann.Transition
import LeanCondensedMatter.QuantumTheory.LinearResponse.Dynamics.Free
import LeanCondensedMatter.Math.FunctionalAnalysis.InnerProductSpace.HilbertBasis
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Analysis.InnerProductSpace.Spectrum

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

/-- In finite dimension the spectral theorem supplies an actual normalized
eigenbasis state with all probability on a selected eigenvector. No
nondegeneracy or supplied eigenbasis is required. -/
noncomputable def EnergyEigenbasisLehmannData.ofSingleOccupied
    [FiniteDimensional ℂ H] (system : BoundedFreeSystem H)
    (occupied : Fin (Module.finrank ℂ H)) :
    EnergyEigenbasisLehmannData system (Fin (Module.finrank ℂ H)) where
  basis := (system.hamiltonian.2.isSymmetric.eigenvectorBasis rfl).toHilbertBasis
  energy := system.hamiltonian.2.isSymmetric.eigenvalues rfl
  hamiltonian_apply_basis := by
    intro i
    simp only [OrthonormalBasis.coe_toHilbertBasis]
    exact system.hamiltonian.2.isSymmetric.apply_eigenvectorBasis rfl i
  probability := fun i => if i = occupied then 1 else 0
  probability_nonneg := by
    intro i
    split <;> norm_num
  probability_hasSum := by
    have h : HasSum
        (fun i : Fin (Module.finrank ℂ H) => if i = occupied then (1 : ℝ) else 0)
        (if occupied = occupied then (1 : ℝ) else 0) :=
      hasSum_single occupied (fun i hi => ite_eq_right hi)
    simpa using h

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

/-- The ordered product with diagonal probability `pₘ` entering
`ω(B A_I(τ))`. -/
noncomputable def eigenbasisBackwardWeight
    (data : EnergyEigenbasisLehmannData system ι)
    (A B : H →L[ℂ] H) (mn : ι × ι) : ℂ :=
  (data.probability mn.1 : ℂ) *
    inner ℂ (data.basis mn.1) (B (data.basis mn.2)) *
    inner ℂ (data.basis mn.2) (A (data.basis mn.1))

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

/-- The canonical Lehmann transition weights are absolutely summable without a finite-index
hypothesis. -/
theorem summable_norm_eigenbasisTransitionWeight
    (data : EnergyEigenbasisLehmannData system ι) (A B : H →L[ℂ] H) :
    Summable (fun mn : ι × ι => ‖(eigenbasisTransitionData system data A B mn).weight‖) := by
  have hforward := Summable.of_norm (summable_norm_eigenbasisForwardWeight system data A B)
  have hbackward := Summable.of_norm (summable_norm_eigenbasisForwardWeight system data B A)
  have hphysical := (hforward.sub
    (hbackward.comp_injective (Equiv.prodComm ι ι).injective)).mul_left
      (Complex.I / (system.hbar : ℂ))
  convert hphysical.norm using 1
  funext mn
  congr 1
  simp [eigenbasisTransitionData, orderedLehmannTransitionWeight,
    eigenbasisForwardWeight]
  ring

/-- The fixed-positive-rate eigenbasis Lehmann series. -/
noncomputable def eigenbasisLehmannSeries
    (data : EnergyEigenbasisLehmannData system ι)
    (A B : H →L[ℂ] H) (omega eta : ℝ) : ℂ :=
  ∑' mn : ι × ι,
    (eigenbasisTransitionData system data A B mn).frequencyTerm omega eta

/-- Absolute transition-weight summability implies summability of the fixed-rate eigenbasis
Lehmann series for every `eta > 0`. -/
theorem summable_eigenbasisLehmannSeries_of_pos
    (data : EnergyEigenbasisLehmannData system ι)
    (A B : H →L[ℂ] H) (omega eta : ℝ)
    (heta : 0 < eta) :
    Summable fun mn : ι × ι =>
      (eigenbasisTransitionData system data A B mn).frequencyTerm omega eta := by
  simpa [LehmannTransitionData.frequencyTerm] using
    LehmannTransitionData.summable_frequencyTerm_of_pos
      omega eta (eigenbasisTransitionData system data A B)
      (summable_norm_eigenbasisTransitionWeight system data A B) heta

/-- For a finite spectral index, the countable-series definition reduces to the usual finite
double sum. -/
theorem eigenbasisLehmannSeries_eq_finite_sum
    [Fintype ι] (data : EnergyEigenbasisLehmannData system ι)
    (A B : H →L[ℂ] H) (omega eta : ℝ) :
    eigenbasisLehmannSeries system data A B omega eta =
      ∑ mn : ι × ι,
        (eigenbasisTransitionData system data A B mn).frequencyTerm omega eta := by
  simp [eigenbasisLehmannSeries, LehmannTransitionData.frequencyTerm]

end
end LinearResponse
end QuantumTheory
