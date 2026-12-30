import LeanCondensedMatter.Math.FunctionalAnalysis.InnerProductSpace.HilbertBasis
import LeanCondensedMatter.QuantumTheory.DensityOperator.Basic
import LeanCondensedMatter.QuantumTheory.Dynamics.Free
import LeanCondensedMatter.QuantumTheory.Gibbs.Boltzmann
import LeanCondensedMatter.QuantumTheory.Gibbs.Eigenbasis
import LeanCondensedMatter.QuantumTheory.Gibbs.HeatOperator
import LeanCondensedMatter.QuantumTheory.Gibbs.State
import LeanCondensedMatter.QuantumTheory.LinearResponse.Lehmann.Eigenbasis.Data
import LeanCondensedMatter.QuantumTheory.LinearResponse.Lehmann.Eigenbasis.Dynamics
import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.LinearAlgebra.Basis.Basic

set_option linter.style.header false

/-! # Gibbs weights and density operators in an energy eigenbasis -/

namespace QuantumTheory.LinearResponse

noncomputable section

variable {H ι : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Finite-dimensional Lehmann data with the normalized Boltzmann weights. -/
def EnergyEigenbasisLehmannData.ofGibbs [FiniteDimensional ℂ H] [Nontrivial H]
    (system : BoundedFreeSystem H) (β : ℝ) :
    EnergyEigenbasisLehmannData system (Fin (Module.finrank ℂ H)) := by
  letI : Nonempty (Fin (Module.finrank ℂ H)) := ⟨⟨0, Module.finrank_pos⟩⟩
  let E := system.hamiltonian.2.isSymmetric.eigenvalues rfl
  exact .ofFinite system (eigenbasisGibbsProbability E β)
    (eigenbasisGibbsProbability_nonneg E β)
    (hasSum_eigenbasisGibbsProbability E β (eigenbasisGibbsSummable_of_finite E β))

/-- Gibbs probabilities identify the two normalized diagonal density operators. -/
theorem eigenbasisDensityOperator_eq_eigenbasisGibbsDensityOperator
    [Finite ι] [Nonempty ι] (system : BoundedFreeSystem H)
    (data : EnergyEigenbasisLehmannData system ι) (β : ℝ)
    (hp : ∀ i, data.probability i = eigenbasisGibbsProbability data.energy β i) :
    eigenbasisDensityOperator system data =
      eigenbasisGibbsDensityOperator data.basis data.energy β
        (eigenbasisGibbsSummable_of_finite data.energy β) := by
  apply DensityOperator.ext
  refine data.basis.ext_continuousLinearMap fun i => ?_
  rw [eigenbasisDensityOperator_apply_basis, eigenbasisGibbsDensityOperator_apply_basis, hp]

/-- Any finite energy eigenbasis with Gibbs weights realizes the Hamiltonian's Gibbs state. -/
theorem gibbsState_eq_eigenbasisDensityOperator
    [FiniteDimensional ℂ H] [Nontrivial H] [Finite ι]
    (system : BoundedFreeSystem H) (data : EnergyEigenbasisLehmannData system ι) (β : ℝ)
    (hp : ∀ i, data.probability i = eigenbasisGibbsProbability data.energy β i) :
    gibbsState system.hamiltonian β = eigenbasisDensityOperator system data := by
  letI := Fintype.ofFinite ι
  letI : Nonempty ι := data.basis.toOrthonormalBasis.toBasis.index_nonempty
  rw [gibbsState_eq_eigenbasisGibbsDensityOperator system.hamiltonian β data.basis data.energy
    (eigenbasisGibbsSummable_of_finite data.energy β) data.hamiltonian_apply_basis,
    eigenbasisDensityOperator_eq_eigenbasisGibbsDensityOperator system data β hp]

end

end QuantumTheory.LinearResponse
