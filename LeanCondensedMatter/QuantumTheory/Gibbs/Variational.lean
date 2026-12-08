import LeanCondensedMatter.QuantumTheory.Gibbs.HeatOperator
import LeanCondensedMatter.QuantumTheory.Gibbs.EigenbasisEntropy
import LeanCondensedMatter.QuantumTheory.Gibbs.FreeEnergy

/-!
# Gibbs-state variational equality

The normalized Gibbs state attains the Helmholtz lower bound. The bounded-Hamiltonian state is
identified with the pure-point energy-eigenbasis Gibbs state, whose entropy identity supplies
the finite-dimensional result.
-/

namespace QuantumTheory

open ContinuousLinearMap

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The Gibbs state has finite entropy and satisfies `S(ρβ) = β E(ρβ) + log Z`. -/
theorem vonNeumannEntropy_gibbsState [Nontrivial H] [FiniteDimensional ℂ H]
    (hamiltonian : Observable H) (β : ℝ) :
    vonNeumannEntropy (gibbsState hamiltonian β) ≠ ⊤ ∧
      (vonNeumannEntropy (gibbsState hamiltonian β)).toReal =
        β * hamiltonian.measurementExpectation (gibbsState hamiltonian β) +
          Real.log ((gibbsOp_isTraceClass hamiltonian β).realTrace
            (gibbsOp_isPositive hamiltonian β).isSelfAdjoint) := by
  classical
  let E : Fin (Module.finrank ℂ H) → ℝ :=
    hamiltonian.2.isSymmetric.eigenvalues rfl
  let bE : OrthonormalBasis (Fin (Module.finrank ℂ H)) ℂ H :=
    hamiltonian.2.isSymmetric.eigenvectorBasis rfl
  have hEbE (i : Fin (Module.finrank ℂ H)) :
      hamiltonian.1 (bE.toHilbertBasis i) = (E i : ℂ) • bE.toHilbertBasis i := by
    simp only [OrthonormalBasis.coe_toHilbertBasis]
    change (hamiltonian.1 : H →ₗ[ℂ] H) (bE i) = (E i : ℂ) • bE i
    exact hamiltonian.2.isSymmetric.apply_eigenvectorBasis rfl i
  letI : Nonempty (Fin (Module.finrank ℂ H)) :=
    ⟨⟨0, Module.finrank_pos (R := ℂ) (M := H)⟩⟩
  let hsum := eigenbasisGibbsSummable_of_finite E β
  simp only [gibbsState_eq_eigenbasisGibbsDensityOperator hamiltonian β bE.toHilbertBasis E hsum hEbE,
    realTrace_gibbsOp_eq_eigenbasisPartitionFunction hamiltonian β bE.toHilbertBasis E hEbE]
  have h := vonNeumannEntropy_eigenbasisGibbsDensityOperator bE.toHilbertBasis E β hsum
    (by exact Summable.of_finite)
  have hmean := (DensityOperator.hasSum_real_expectation_common_eigenbasis
    (eigenbasisGibbsDensityOperator bE.toHilbertBasis E β hsum) hamiltonian bE.toHilbertBasis
    (eigenbasisGibbsProbability E β) E
    (eigenbasisGibbsDensityOperator_apply_basis bE.toHilbertBasis E β hsum) hEbE).tsum_eq
  change eigenbasisGibbsEnergyExpectation E β = _ at hmean
  rw [hmean] at h
  simpa only [Observable.measurementExpectation_eq_real_expectation] using h

/-- For nonzero inverse temperature, the normalized Gibbs state satisfies the exact Helmholtz
free-energy identity. -/
theorem gibbsState_helmholtzFreeEnergy_eq [Nontrivial H] [FiniteDimensional ℂ H]
    (hamiltonian : Observable H) (β : ℝ) (hβ : β ≠ 0) :
    hamiltonian.measurementExpectation (gibbsState hamiltonian β) -
        (1 / β) * (vonNeumannEntropy
          (gibbsState hamiltonian β)).toReal =
      -(1 / β) * Real.log ((gibbsOp_isTraceClass hamiltonian β).realTrace
        (gibbsOp_isPositive hamiltonian β).isSelfAdjoint) := by
  rw [(vonNeumannEntropy_gibbsState hamiltonian β).2]
  field_simp [hβ]
  ring

/-- Every density operator has Helmholtz free energy at least that of the normalized Gibbs state. -/
theorem gibbsState_minimizes_helmholtzFreeEnergy [Nontrivial H] [FiniteDimensional ℂ H]
    (ρ : DensityOperator H) (hamiltonian : Observable H)
    (β : ℝ) (hβ : 0 < β) :
    hamiltonian.measurementExpectation (gibbsState hamiltonian β) -
        (1 / β) * (vonNeumannEntropy
          (gibbsState hamiltonian β)).toReal ≤
      hamiltonian.measurementExpectation ρ - (1 / β) * (vonNeumannEntropy ρ).toReal := by
  rw [gibbsState_helmholtzFreeEnergy_eq hamiltonian β hβ.ne']
  exact (helmholtzFreeEnergy_ge_and_entropy_ne_top
    ρ hamiltonian β hβ).2

end QuantumTheory
