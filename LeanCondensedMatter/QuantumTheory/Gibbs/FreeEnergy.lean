import LeanCondensedMatter.Math.Analysis.Inequalities.Gibbs
import LeanCondensedMatter.QuantumTheory.POVM.SpectralResolution
import LeanCondensedMatter.QuantumTheory.Gibbs.State
import LeanCondensedMatter.QuantumTheory.Entropy
import LeanCondensedMatter.Math.Analysis.Inequalities.SpectralJensen
import Mathlib.Topology.Algebra.InfiniteSum.Real
import LeanCondensedMatter.Math.OperatorAlgebra.TraceClass.Spectral

/-!
# Helmholtz free-energy inequality

On a nonzero finite-dimensional space, the entropy bound holds for all real β.
For β > 0 it gives the Helmholtz lower bound `−log Z / β`. Equality forces
the diagonal Gibbs weights, trace saturation and equality in spectral Jensen.
-/

namespace QuantumTheory

open ContinuousLinearMap
open scoped ComplexOrder

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The real trace of a finite-dimensional Gibbs operator is strictly positive. -/
theorem gibbsPartitionFunction_pos [Nontrivial H] [FiniteDimensional ℂ H]
    (hamiltonian : Observable H) (β : ℝ) :
    0 < gibbsPartitionFunction hamiltonian β := by
  let htrace := isTraceClass_of_finiteDimensional (gibbsOp hamiltonian β)
  exact htrace.realTrace_pos (gibbsOp_isPositive hamiltonian β) (gibbsOp_ne_zero hamiltonian β)

/-- The Gibbs entropy bound and its saturation conditions, without a sign restriction on
the inverse temperature. Both follow from the same diagonal scalar comparison. -/
theorem vonNeumannEntropy_le_gibbs_and_eq_components [Nontrivial H] [FiniteDimensional ℂ H]
    (ρ : DensityOperator H) (hamiltonian : Observable H) (β : ℝ) :
    let d := eigenvectorFamily ρ.isTraceClass.isCompact
    let h := fun a => diagonalExpectationValue hamiltonian.1 hamiltonian.2 (d a)
    let q := fun a => diagonalExpectationValue (gibbsOp hamiltonian β)
      (gibbsOp_isPositive hamiltonian β).isSelfAdjoint (d a)
    let Z := gibbsPartitionFunction hamiltonian β
    vonNeumannEntropy ρ ≠ ⊤ ∧
      (vonNeumannEntropy ρ).toReal ≤ β * hamiltonian.measurementExpectation ρ + Real.log Z ∧
      ((vonNeumannEntropy ρ).toReal = β * hamiltonian.measurementExpectation ρ + Real.log Z →
        HasSum q Z ∧
          (∀ a, a.1.1 = q a / Z) ∧ (∀ a, Real.exp (-β * h a) = q a)) := by
  intro d h q Z
  let p : EigenvectorIndex ρ.isTraceClass.isCompact → ℝ := fun a => a.1.1
  have hZpos : 0 < Z := gibbsPartitionFunction_pos hamiltonian β
  have hd : Orthonormal ℂ d :=
    orthonormal_eigenvectorFamily ρ.isTraceClass.isCompact ρ.isSymmetric
  have hjensen (a) : Real.exp (-β * h a) ≤ q a :=
    spectral_jensen_exp_neg_mul hamiltonian.1 hamiltonian.2 β (d a) (hd.1 a)
  have hqpos (a) : 0 < q a := (Real.exp_pos _).trans_le (hjensen a)
  have hlog (a) : -Real.log (q a) ≤ β * h a :=
    Real.neg_log_le_of_exp_le (by rw [← neg_mul]; exact hjensen a)
  have hp (a) : 0 ≤ p a := eigenvalue_nonneg_of_isPositive ρ.isTraceClass.isCompact ρ.pos a
  have hp_hasSum : HasSum p 1 := ρ.hasSum_eigenvalues_eq_one
  have hph_hasSum := ρ.hasSum_real_expectation hamiltonian
  rw [← hamiltonian.measurementExpectation_eq_real_expectation ρ] at hph_hasSum
  have hGibbs := isTraceClass_of_finiteDimensional (gibbsOp hamiltonian β)
  have hqs : Summable q :=
    (hGibbs.sum_diagonalExpectationValue_le_traceNorm (gibbsOp_isPositive hamiltonian β) hd).1
  have hq := hGibbs.sum_diagonalExpectationValue_le_traceNorm
    (gibbsOp_isPositive hamiltonian β) hd
  rw [hGibbs.traceNorm_eq_realTrace (gibbsOp_isPositive hamiltonian β)] at hq
  obtain ⟨hsum, hbound⟩ := Real.summable_negMulLog_and_tsum_le_gibbs
    p q h β Z hp hp_hasSum hph_hasSum.summable hqs hq.2 hqpos hZpos hlog
  obtain ⟨hfinite, hentropy⟩ := vonNeumannEntropy_ne_top_and_toReal_eq_tsum ρ hsum
  rw [hentropy, ← hph_hasSum.tsum_eq]
  refine ⟨hfinite, hbound, fun heq => ?_⟩
  obtain ⟨htrace, hscalar⟩ := (Real.tsum_negMulLog_eq_gibbs_iff
    p q h β Z hp hp_hasSum hph_hasSum.summable hqs hq.2 hqpos hZpos hlog).mp heq
  refine ⟨htrace ▸ hqs.hasSum, fun a => (hscalar a).1, fun a => ?_⟩
  rw [neg_mul, ← (hscalar a).2, neg_neg, Real.exp_log (hqpos a)]

/-- The Gibbs–Klein / Helmholtz free-energy inequality. -/
theorem helmholtzFreeEnergy_ge_and_entropy_ne_top [Nontrivial H] [FiniteDimensional ℂ H]
    (ρ : DensityOperator H) (hamiltonian : Observable H)
    (β : ℝ) (hβ : 0 < β) :
    vonNeumannEntropy ρ ≠ ⊤ ∧
      -(1 / β) * Real.log (gibbsPartitionFunction hamiltonian β) ≤
        hamiltonian.measurementExpectation ρ - (1 / β) * (vonNeumannEntropy ρ).toReal := by
  have _hZ := (gibbsPartitionFunction_pos hamiltonian β).ne'
  obtain ⟨hEntropyNeTop, hfinal, _⟩ :=
    vonNeumannEntropy_le_gibbs_and_eq_components ρ hamiltonian β
  refine ⟨hEntropyNeTop, ?_⟩
  field_simp
  linarith

end QuantumTheory
