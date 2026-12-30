import LeanCondensedMatter.Math.Analysis.Inequalities.SpectralJensen
import LeanCondensedMatter.QuantumTheory.Gibbs.HeatOperator
import LeanCondensedMatter.QuantumTheory.Gibbs.EigenbasisEntropy
import LeanCondensedMatter.QuantumTheory.Gibbs.FreeEnergy

/-!
# Gibbs-state variational equality and uniqueness

The normalized Gibbs state attains the Helmholtz lower bound. The bounded-Hamiltonian state is
identified with the pure-point energy-eigenbasis Gibbs state, whose entropy identity supplies
the finite-dimensional result. The equality conditions in the general free-energy bound
then identify every minimizing density operator with the normalized Gibbs state.
-/

namespace QuantumTheory

open ContinuousLinearMap
open scoped ComplexOrder

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The Gibbs state has finite entropy and satisfies `S(ρβ) = β E(ρβ) + log Z`. -/
theorem vonNeumannEntropy_gibbsState [Nontrivial H] [FiniteDimensional ℂ H]
    (hamiltonian : Observable H) (β : ℝ) :
    vonNeumannEntropy (gibbsState hamiltonian β) ≠ ⊤ ∧
      (vonNeumannEntropy (gibbsState hamiltonian β)).toReal =
        β * hamiltonian.measurementExpectation (gibbsState hamiltonian β) +
          Real.log (gibbsPartitionFunction hamiltonian β) := by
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
  have _hZ := eigenbasisPartitionFunction_pos E β hsum
  simp only [gibbsState_eq_eigenbasisGibbsDensityOperator hamiltonian β bE.toHilbertBasis E hsum hEbE,
    gibbsPartitionFunction_eq_eigenbasisPartitionFunction hamiltonian β bE.toHilbertBasis E hEbE]
  have h := vonNeumannEntropy_eigenbasisGibbsDensityOperator bE.toHilbertBasis E β hsum
    (by exact Summable.of_finite)
  have hmean := (DensityOperator.hasSum_real_expectation_common_eigenbasis
    (eigenbasisGibbsDensityOperator bE.toHilbertBasis E β hsum) hamiltonian bE.toHilbertBasis
    (eigenbasisGibbsProbability E β) E
    (eigenbasisGibbsDensityOperator_apply_basis bE.toHilbertBasis E β hsum) hEbE).tsum_eq
  change eigenbasisGibbsEnergyExpectation E β hsum Summable.of_finite = _ at hmean
  simpa only [hmean, Observable.measurementExpectation_eq_real_expectation] using h

/-- For nonzero inverse temperature, the normalized Gibbs state satisfies the exact Helmholtz
free-energy identity. -/
theorem gibbsState_helmholtzFreeEnergy_eq [Nontrivial H] [FiniteDimensional ℂ H]
    (hamiltonian : Observable H) (β : ℝ) (hβ : β ≠ 0) :
    hamiltonian.measurementExpectation (gibbsState hamiltonian β) -
        (1 / β) * (vonNeumannEntropy
          (gibbsState hamiltonian β)).toReal =
      -(1 / β) * Real.log (gibbsPartitionFunction hamiltonian β) :=
  (helmholtzFreeEnergy_eq_iff_entropy_eq hβ (gibbsPartitionFunction_pos hamiltonian β)).mpr
    (vonNeumannEntropy_gibbsState hamiltonian β).2

/-- Every density operator has Helmholtz free energy at least that of the normalized Gibbs state.

Physical hypothesis `hβ`: Positive inverse temperature for the Helmholtz lower bound.
The neighboring exact free-energy identity needs only nonzero inverse temperature. -/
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
/-! ## Unique Gibbs minimizer -/

/-- For nonzero inverse temperature, the Helmholtz equality case is attained exactly by the
normalized Gibbs state. -/
theorem helmholtzFreeEnergy_eq_iff_eq_gibbsState [Nontrivial H] [FiniteDimensional ℂ H]
    (ρ : DensityOperator H) (hamiltonian : Observable H) (β : ℝ) (hβ : β ≠ 0) :
    hamiltonian.measurementExpectation ρ - (1 / β) * (vonNeumannEntropy ρ).toReal =
        -(1 / β) * Real.log (gibbsPartitionFunction hamiltonian β) ↔
      ρ = gibbsState hamiltonian β := by
  have _hZ := (gibbsPartitionFunction_pos hamiltonian β).ne'
  constructor
  · intro hfree
    let d := eigenvectorFamily ρ.isTraceClass.isCompact
    obtain ⟨hqsum, hpq, hjensen⟩ :=
      (vonNeumannEntropy_le_gibbs_and_eq_components ρ hamiltonian β).2.2
        ((helmholtzFreeEnergy_eq_iff_entropy_eq hβ (gibbsPartitionFunction_pos hamiltonian β)).mp hfree)
    have hd_orth : Orthonormal ℂ d :=
      orthonormal_eigenvectorFamily ρ.isTraceClass.isCompact ρ.isSymmetric
    have hcomplete : (Submodule.span ℂ (Set.range d))ᗮ = ⊥ := by
      -- Strict positivity turns trace saturation into completeness of the eigenfamily.
      have htrace := isTraceClass_of_finiteDimensional (gibbsOp hamiltonian β)
      have hpos := gibbsOp_isPositive hamiltonian β
      apply htrace.orthogonal_span_eq_bot_of_sum_diagonalExpectationValue_eq_traceNorm
        hpos hd_orth
      · intro v hv
        exact (Real.exp_pos _).trans_le
          (spectral_jensen_exp_neg_mul hamiltonian.1 hamiltonian.2 β v hv)
      · rw [htrace.traceNorm_eq_realTrace hpos]
        exact hqsum.tsum_eq
    -- The saturating eigenfamily spans H, so compare the normalized weights on it.
    apply DensityOperator.ext
    apply ContinuousLinearMap.coe_injective
    apply LinearMap.ext_on_range (Submodule.orthogonal_eq_bot_iff.mp hcomplete)
    intro a
    have hE := (spectral_jensen_exp_neg_mul_eq_iff_eigenvector
      hamiltonian.1 hamiltonian.2 β hβ (d a) (hd_orth.1 a)).mp (hjensen a)
    refine (apply_eigenvectorFamily ρ.isTraceClass.isCompact a).trans
      (Eq.trans ?_ (gibbsState_apply_eigenvector hamiltonian β hE).symm)
    rw [hpq a, ← hjensen a, div_eq_inv_mul, Complex.ofReal_mul, Complex.real_smul]
  · intro hρ
    rw [hρ]
    exact gibbsState_helmholtzFreeEnergy_eq hamiltonian β hβ

end QuantumTheory
