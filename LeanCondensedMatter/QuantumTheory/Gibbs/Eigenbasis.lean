import LeanCondensedMatter.Math.FunctionalAnalysis.InnerProductSpace.HilbertBasis
import LeanCondensedMatter.QuantumTheory.Gibbs.Boltzmann
import LeanCondensedMatter.QuantumTheory.DensityOperator.Diagonal

/-!
# Gibbs states in an energy eigenbasis

Construct the Gibbs density operator on a Hilbert space from an energy eigenbasis and the
scalar Gibbs–Boltzmann data in `Gibbs.Boltzmann`. This also covers summable weights on
infinite-dimensional spaces without requiring a bounded Hamiltonian.
-/

noncomputable section

namespace QuantumTheory

variable {ι H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The pure-point Gibbs density operator. No bounded Hamiltonian is introduced: the
state is built directly from the spectral Boltzmann weights. -/
noncomputable def eigenbasisGibbsDensityOperator [Nonempty ι]
    (b : HilbertBasis ι ℂ H) (E : ι → ℝ) (β : ℝ)
    (hsum : EigenbasisGibbsSummable E β) : DensityOperator H :=
  diagonalDensityOperator b (eigenbasisBoltzmannWeight E β)
    (eigenbasisBoltzmannWeight_nonneg E β) (eigenbasisBoltzmannWeight_summable E β hsum)
    (by simpa [eigenbasisPartitionFunction] using eigenbasisPartitionFunction_pos E β hsum)

/-- The pure-point Gibbs density operator acts diagonally with the normalized Boltzmann
probabilities. -/
@[simp]
theorem eigenbasisGibbsDensityOperator_apply_basis [Nonempty ι]
    (b : HilbertBasis ι ℂ H) (E : ι → ℝ) (β : ℝ)
    (hsum : EigenbasisGibbsSummable E β) (i : ι) :
    (eigenbasisGibbsDensityOperator b E β hsum).op (b i) =
      (eigenbasisGibbsProbability E β i : ℂ) • b i :=
  diagonalDensityOperator_apply_basis b (eigenbasisBoltzmannWeight E β)
    (eigenbasisBoltzmannWeight_nonneg E β) (eigenbasisBoltzmannWeight_summable E β hsum)
    (eigenbasisPartitionFunction_pos E β hsum) i

/-- In any energy eigenbasis the Boltzmann-weighted diagonal series converges
to the Gibbs expectation of a bounded operator. No bounded Hamiltonian or finite
basis is required. -/
theorem hasSum_eigenbasisGibbsDensityOperator_expectation [Nonempty ι]
    (b : HilbertBasis ι ℂ H) (E : ι → ℝ) (β : ℝ)
    (hsum : EigenbasisGibbsSummable E β) (A : H →L[ℂ] H) :
    HasSum (fun i => (eigenbasisGibbsProbability E β i : ℂ) * inner ℂ (b i) (A (b i)))
      ((eigenbasisGibbsDensityOperator b E β hsum).expectation A) :=
  (eigenbasisGibbsDensityOperator b E β hsum).hasSum_expectation_diagonal A b _
    (eigenbasisGibbsDensityOperator_apply_basis b E β hsum)

/-- A bounded operator that sends each energy basis vector to zero or a
scalar multiple of a basis vector at a fixed energy shift intertwines the
Gibbs density with the corresponding Boltzmann factor. -/
theorem eigenbasisGibbsDensityOperator_comp_eq_smul_comp_of_basis_shift [Nonempty ι]
    (b : HilbertBasis ι ℂ H) (E : ι → ℝ) (β q : ℝ)
    (hsum : EigenbasisGibbsSummable E β) (T : H →L[ℂ] H)
    (hT : ∀ i, T (b i) = 0 ∨
      ∃ (j : ι) (c : ℂ), T (b i) = c • b j ∧ E i - E j = q) :
    (eigenbasisGibbsDensityOperator b E β hsum).op * T =
      Complex.exp ((q * β : ℝ) : ℂ) •
        (T * (eigenbasisGibbsDensityOperator b E β hsum).op) := by
  refine b.ext_continuousLinearMap fun i => ?_
  rcases hT i with hi | ⟨j, c, hj, hgap⟩
  · simp [ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply, hi]
  · simp only [ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply, smul_apply,
      eigenbasisGibbsDensityOperator_apply_basis, map_smul, hj, smul_smul]
    rw [eigenbasisGibbsProbability_eq_exp_gap_mul E β i j, hgap]
    simp only [Complex.ofReal_mul, Complex.ofReal_exp]
    congr 1
    ring

variable {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

/-- A bounded linear map carrying one energy basis to another intertwines the Gibbs density
operators with the same energies and inverse temperature. -/
theorem eigenbasisGibbsDensityOperator_intertwines [Nonempty ι]
    (b : HilbertBasis ι ℂ H) (c : HilbertBasis ι ℂ K) (E : ι → ℝ) (β : ℝ)
    (hsum : EigenbasisGibbsSummable E β) (F : H →L[ℂ] K)
    (hbasis : ∀ i, F (b i) = c i) :
    F.comp (eigenbasisGibbsDensityOperator b E β hsum).op =
      (eigenbasisGibbsDensityOperator c E β hsum).op.comp F := by
  refine b.ext_continuousLinearMap fun i => ?_
  simp only [ContinuousLinearMap.comp_apply, eigenbasisGibbsDensityOperator_apply_basis,
    map_smul, hbasis]

/-- A unitary change of energy basis preserves Gibbs expectations when the observable is
transported back by the inverse unitary. The energy labels and temperature are unchanged. -/
theorem eigenbasisGibbsDensityOperator_expectation_transport [Nonempty ι]
    (b : HilbertBasis ι ℂ H) (c : HilbertBasis ι ℂ K) (E : ι → ℝ) (β : ℝ)
    (hsum : EigenbasisGibbsSummable E β) (e : H ≃ₗᵢ[ℂ] K)
    (hbasis : ∀ i, e (b i) = c i) (A : K →L[ℂ] K) :
    (eigenbasisGibbsDensityOperator c E β hsum).expectation A =
      (eigenbasisGibbsDensityOperator b E β hsum).expectation
        (e.symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
          (A.comp e.toContinuousLinearEquiv.toContinuousLinearMap)) := by
  apply (hasSum_eigenbasisGibbsDensityOperator_expectation c E β hsum A).unique
  refine (hasSum_eigenbasisGibbsDensityOperator_expectation b E β hsum _).congr_fun fun i => ?_
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    LinearIsometryEquiv.coe_toContinuousLinearEquiv]
  rw [← hbasis i]
  have hinner := e.inner_map_map (b i) (e.symm (A (e (b i))))
  simpa only [e.apply_symm_apply] using
    congrArg (fun z : ℂ => (eigenbasisGibbsProbability E β i : ℂ) * z) hinner

end QuantumTheory
