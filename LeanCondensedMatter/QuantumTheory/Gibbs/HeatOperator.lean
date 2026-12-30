import LeanCondensedMatter.Math.FunctionalAnalysis.InnerProductSpace.HilbertBasis
import LeanCondensedMatter.Math.OperatorAlgebra.TraceClass.General
import LeanCondensedMatter.QuantumTheory.Gibbs.Boltzmann
import LeanCondensedMatter.QuantumTheory.Gibbs.Eigenbasis
import LeanCondensedMatter.QuantumTheory.Gibbs.State

/-!
# Heat-operator compatibility with pure-point Gibbs states

A bounded heat operator is accepted as operator data rather than wrapped in a second Gibbs-state
structure. When it acts on a Hilbert basis by the Boltzmann factors, its trace and normalized
Gibbs density operator agree with the existing pure-point Gibbs construction.
-/

noncomputable section

namespace QuantumTheory

open ContinuousLinearMap

variable {ι H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- A bounded heat operator is trace class if the scaled energies eventually dominate
`p log n` with `p > 1`. The basis and heat action are supplied, not inferred from
compactness. Each basis vector contributes one term even at degenerate energies. -/
theorem isTraceClass_heat_of_eventually_log_le
    (K : H →L[ℂ] H) (b : HilbertBasis ℕ ℂ H) (E : ℕ → ℝ) (β : ℝ)
    (happly : ∀ n, K (b n) = (eigenbasisBoltzmannWeight E β n : ℂ) • b n)
    {p : ℝ} (hp : 1 < p) (h : ∀ᶠ n : ℕ in Filter.atTop, p * Real.log (n : ℝ) ≤ β * E n) :
    IsTraceClass K := by
  apply (isTraceClass_iff_summable_diagonal_weights b _ happly).2
  simp only [Complex.norm_real]
  exact eigenbasisGibbsSummable_of_eventually_log_le E β hp h

/-- If supplied trace-class heat data act diagonally by the Boltzmann weights, their canonical
complex trace is the pure-point partition function embedded in `ℂ`. -/
theorem heatTrace_eq_eigenbasisPartitionFunction_of_basis_action
    (K : H →L[ℂ] H) (htrace : IsTraceClass K)
    (b : HilbertBasis ι ℂ H) (E : ι → ℝ) (β : ℝ)
    (happly : ∀ i, K (b i) = (eigenbasisBoltzmannWeight E β i : ℂ) • b i) :
    have hs : EigenbasisGibbsSummable E β := by
      simpa only [EigenbasisGibbsSummable, Complex.norm_real] using
        (htrace.hasSum_complex_diagonal_weights b _ happly).summable.norm
    htrace.trace = (eigenbasisPartitionFunction E β hs : ℂ) := by
  intro hs
  have _hs := eigenbasisBoltzmannWeight_summable E β hs
  have _hc := (htrace.hasSum_complex_diagonal_weights b _ happly).summable
  rw [eigenbasisPartitionFunction, Complex.ofReal_tsum]
  exact (htrace.hasSum_complex_diagonal_weights b _ happly).tsum_eq.symm

/-- Pure-point Boltzmann heat data normalize directly to the pure-point Gibbs density
operator at the operator level. -/
theorem inv_partition_smul_heat_eq_eigenbasisGibbsDensityOperator_op
    [Nonempty ι] (K : H →L[ℂ] H)
    (b : HilbertBasis ι ℂ H) (E : ι → ℝ) (β : ℝ)
    (hsum : EigenbasisGibbsSummable E β)
    (happly : ∀ i, K (b i) = (eigenbasisBoltzmannWeight E β i : ℂ) • b i) :
    ((eigenbasisPartitionFunction E β)⁻¹ : ℂ) • K =
      (eigenbasisGibbsDensityOperator b E β hsum).op := by
  refine b.ext_continuousLinearMap fun i => ?_
  simp only [smul_apply, happly, eigenbasisGibbsDensityOperator_apply_basis,
    eigenbasisGibbsProbability_eq E β hsum, Complex.ofReal_mul, Complex.ofReal_inv, smul_smul]

/-- In an energy eigenbasis, the bounded heat operator's real trace is the partition sum. -/
theorem gibbsPartitionFunction_eq_eigenbasisPartitionFunction [FiniteDimensional ℂ H]
    (hamiltonian : Observable H) (β : ℝ) (b : HilbertBasis ι ℂ H) (E : ι → ℝ)
    (hE : ∀ i, hamiltonian.1 (b i) = (E i : ℂ) • b i) :
    have hs : EigenbasisGibbsSummable E β :=
      ((isTraceClass_of_finiteDimensional (gibbsOp hamiltonian β)).hasSum_diagonal_weights
        (gibbsOp_isPositive hamiltonian β).isSelfAdjoint b (eigenbasisBoltzmannWeight E β)
        (fun i => gibbsOp_apply_eigenvector hamiltonian β (hE i))).summable.norm
    gibbsPartitionFunction hamiltonian β = eigenbasisPartitionFunction E β hs := by
  intro hs
  have _hs := eigenbasisBoltzmannWeight_summable E β hs
  exact ((isTraceClass_of_finiteDimensional (gibbsOp hamiltonian β)).hasSum_diagonal_weights
    (gibbsOp_isPositive hamiltonian β).isSelfAdjoint b (eigenbasisBoltzmannWeight E β)
    (fun i => gibbsOp_apply_eigenvector hamiltonian β (hE i))).tsum_eq.symm

/-- The bounded-Hamiltonian Gibbs state and the energy-eigenbasis construction give the same
density operator. This identifies the states themselves, not just their diagonal expectations. -/
theorem gibbsState_eq_eigenbasisGibbsDensityOperator
    [Nontrivial H] [FiniteDimensional ℂ H] [Nonempty ι]
    (hamiltonian : Observable H) (β : ℝ) (b : HilbertBasis ι ℂ H) (E : ι → ℝ)
    (hsum : EigenbasisGibbsSummable E β)
    (hE : ∀ i, hamiltonian.1 (b i) = (E i : ℂ) • b i) :
    gibbsState hamiltonian β = eigenbasisGibbsDensityOperator b E β hsum := by
  have _hZ := (eigenbasisPartitionFunction_pos E β hsum).ne'
  apply DensityOperator.ext
  rw [gibbsState_op, gibbsPartitionFunction_eq_eigenbasisPartitionFunction hamiltonian β b E hE,
    RCLike.real_smul_eq_coe_smul (K := ℂ)]
  simpa using inv_partition_smul_heat_eq_eigenbasisGibbsDensityOperator_op
    (gibbsOp hamiltonian β) b E β hsum (fun i => gibbsOp_apply_eigenvector hamiltonian β (hE i))

end QuantumTheory
