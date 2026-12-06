import LeanCondensedMatter.Math.Analysis.Inequalities.Gibbs
import LeanCondensedMatter.QuantumTheory.POVM.SpectralResolution
import LeanCondensedMatter.QuantumTheory.Gibbs.State
import LeanCondensedMatter.QuantumTheory.Entropy.Basic
import LeanCondensedMatter.Math.Analysis.Inequalities.PeierlsBogoliubov
import Mathlib.Topology.Algebra.InfiniteSum.Real
import LeanCondensedMatter.Math.OperatorAlgebra.TraceClass.Spectral

/-!
# Helmholtz free-energy inequality

For any density operator, bounded Hamiltonian, and positive inverse temperature, the Helmholtz free
energy is bounded below by the free energy determined by the real trace of `e^{-βH}`.
Saturation determines the diagonal Gibbs weights, trace saturation, and equality in the
Peierls–Bogoliubov inequality.
-/

namespace QuantumTheory

open ContinuousLinearMap
open scoped ComplexOrder

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The real trace of a finite-dimensional Gibbs operator is strictly positive. -/
theorem realTrace_gibbsOp_pos [Nontrivial H] [FiniteDimensional ℂ H]
    (hamiltonian : Observable H) (β : ℝ) :
    0 < ((gibbsOp_isTraceClass hamiltonian β).realTrace
        (gibbsOp_isPositive hamiltonian β).isSelfAdjoint) := by
  let htrace := gibbsOp_isTraceClass hamiltonian β
  exact htrace.realTrace_pos (gibbsOp_isPositive hamiltonian β) (gibbsOp_ne_zero hamiltonian β)

/-- Peierls–Bogoliubov in lossless diagonal-expectation form against a unit vector. -/
theorem exp_neg_beta_energy_le_gibbs_diagonal (hamiltonian : Observable H) (β : ℝ) (v : H)
    (hv : ‖v‖ = 1) :
    Real.exp (-β * diagonalExpectationValue hamiltonian.1 hamiltonian.2 v) ≤
      diagonalExpectationValue (gibbsOp hamiltonian β) (gibbsOp_isPositive hamiltonian β).isSelfAdjoint v := by
  have hpb := gibbs_peierls_bogoliubov hamiltonian.1 hamiltonian.2 β v hv
  change (Real.exp (-β * diagonalExpectationValue hamiltonian.1 hamiltonian.2 v) : ℂ) ≤
    inner ℂ (gibbsOp hamiltonian β v) v at hpb
  rw [← coe_diagonalExpectationValue
    (gibbsOp hamiltonian β) (gibbsOp_isPositive hamiltonian β).isSelfAdjoint v] at hpb
  exact_mod_cast hpb

/-- The Gibbs entropy bound and its saturation conditions, without a sign restriction on
the inverse temperature. Both follow from the same diagonal scalar comparison. -/
theorem vonNeumannEntropy_le_gibbs_and_eq_components [Nontrivial H] [FiniteDimensional ℂ H]
    (ρ : DensityOperator H) (hamiltonian : Observable H) (β : ℝ) :
    let d := eigenvectorFamily ρ.isTraceClass.isCompact
    let h := fun a => diagonalExpectationValue hamiltonian.1 hamiltonian.2 (d a)
    let q := fun a => diagonalExpectationValue (gibbsOp hamiltonian β)
      (gibbsOp_isPositive hamiltonian β).isSelfAdjoint (d a)
    let Z := ((gibbsOp_isTraceClass hamiltonian β).realTrace
        (gibbsOp_isPositive hamiltonian β).isSelfAdjoint)
    vonNeumannEntropy ρ ≠ ⊤ ∧
      (vonNeumannEntropy ρ).toReal ≤ β * hamiltonian.measurementExpectation ρ + Real.log Z ∧
      ((vonNeumannEntropy ρ).toReal = β * hamiltonian.measurementExpectation ρ + Real.log Z →
        (∑' a, q a) = Z ∧
          (∀ a, a.1.1 = q a / Z) ∧ (∀ a, Real.exp (-β * h a) = q a)) := by
  dsimp only
  set d := eigenvectorFamily ρ.isTraceClass.isCompact with hd_def
  set p : EigenvectorIndex ρ.op → ℝ := fun a => a.1.1 with hp_def
  set h : EigenvectorIndex ρ.op → ℝ :=
    fun a => diagonalExpectationValue hamiltonian.1 hamiltonian.2 (d a) with hh_def
  set q : EigenvectorIndex ρ.op → ℝ := fun a =>
    diagonalExpectationValue (gibbsOp hamiltonian β)
      (gibbsOp_isPositive hamiltonian β).isSelfAdjoint (d a) with hq_def
  set Z : ℝ := ((gibbsOp_isTraceClass hamiltonian β).realTrace
        (gibbsOp_isPositive hamiltonian β).isSelfAdjoint) with hZ_def
  have hZpos : 0 < Z := realTrace_gibbsOp_pos hamiltonian β
  have hd_orth : Orthonormal ℂ d :=
    orthonormal_eigenvectorFamily ρ.isTraceClass.isCompact ρ.isSymmetric
  have hd_unit : ∀ a, ‖d a‖ = 1 := hd_orth.1
  let hGibbs : IsTraceClass (gibbsOp hamiltonian β) :=
    gibbsOp_isTraceClass hamiltonian β
  have hstep1 : ∀ a, Real.exp (-β * h a) ≤ q a := fun a => by
    simpa [hh_def, hq_def] using
      exp_neg_beta_energy_le_gibbs_diagonal hamiltonian β (d a) (hd_unit a)
  have hqpos : ∀ a, 0 < q a := fun a => (Real.exp_pos _).trans_le (hstep1 a)
  have hstep2 : ∀ a, -Real.log (q a) ≤ β * h a := fun a =>
    Real.neg_log_le_of_exp_le (u := β * h a) (by rw [← neg_mul]; exact hstep1 a)
  have hp_hasSum : HasSum p 1 := by
    simpa [p] using ρ.hasSum_eigenvalues_eq_one
  have hph_hasSum := ρ.hasSum_real_expectation hamiltonian
  rw [← hamiltonian.measurementExpectation_eq_real_expectation ρ] at hph_hasSum
  have hq_summable_and_le : Summable q ∧ ∑' a, q a ≤ Z := by
    have hbound := hGibbs.sum_diagonalExpectationValue_le_traceNorm
      (gibbsOp_isPositive hamiltonian β) hd_orth
    rw [hGibbs.traceNorm_eq_realTrace (gibbsOp_isPositive hamiltonian β)] at hbound
    simpa [Z, hq_def] using hbound
  obtain ⟨hnML_summable, hfinal⟩ :=
    Real.summable_negMulLog_and_tsum_le_gibbs
      p q h β Z (fun a => eigenvalue_nonneg_of_isPositive ρ.pos a)
      hp_hasSum hph_hasSum.summable
      hq_summable_and_le.1 hq_summable_and_le.2 hqpos hZpos hstep2
  obtain ⟨hEntropyNeTop, hToReal⟩ :=
    vonNeumannEntropy_ne_top_and_toReal_eq_tsum ρ hnML_summable
  refine ⟨hEntropyNeTop, ?_, ?_⟩
  · rw [hToReal, ← hph_hasSum.tsum_eq]
    exact hfinal
  · intro hEntropyTarget
    rw [hToReal] at hEntropyTarget
    have hequality := (Real.tsum_negMulLog_eq_gibbs_iff
      p q h β Z (fun a => eigenvalue_nonneg_of_isPositive ρ.pos a) hp_hasSum hph_hasSum.summable
      hq_summable_and_le.1 hq_summable_and_le.2 hqpos hZpos hstep2).mp
        (by rw [hph_hasSum.tsum_eq]; exact hEntropyTarget)
    obtain ⟨hqsum_eq, hscalar⟩ := hequality
    have hpeierls : ∀ a, Real.exp (-β * h a) = q a := fun a => by
      have hlogeq : Real.log (q a) = -β * h a := by
        linarith [(hscalar a).2]
      rw [← hlogeq, Real.exp_log (hqpos a)]
    refine ⟨?_, ?_, ?_⟩
    · simpa [d, q, Z] using hqsum_eq
    · intro a
      simpa [p, q, Z, d] using (hscalar a).1
    · intro a
      simpa [h, q, d] using hpeierls a

/-- The Gibbs–Klein / Helmholtz free-energy inequality. -/
theorem helmholtzFreeEnergy_ge_and_entropy_ne_top [Nontrivial H] [FiniteDimensional ℂ H]
    (ρ : DensityOperator H) (hamiltonian : Observable H)
    (β : ℝ) (hβ : 0 < β) :
    vonNeumannEntropy ρ ≠ ⊤ ∧
      -(1 / β) * Real.log (((gibbsOp_isTraceClass hamiltonian β).realTrace
        (gibbsOp_isPositive hamiltonian β).isSelfAdjoint)) ≤
        hamiltonian.measurementExpectation ρ - (1 / β) * (vonNeumannEntropy ρ).toReal := by
  obtain ⟨hEntropyNeTop, hfinal, _⟩ :=
    vonNeumannEntropy_le_gibbs_and_eq_components ρ hamiltonian β
  refine ⟨hEntropyNeTop, ?_⟩
  have hβinv : 0 < 1 / β := by positivity
  have hcancel : (1 / β) * (β * hamiltonian.measurementExpectation ρ) =
      hamiltonian.measurementExpectation ρ := by field_simp
  have hmul := mul_le_mul_of_nonneg_left hfinal hβinv.le
  rw [mul_add, hcancel] at hmul
  linarith [hmul]


/-- For nonzero inverse temperature, equality in the Helmholtz bound forces the three equality
components needed for uniqueness: the Gibbs diagonal sum saturates the trace, every density
eigenvalue equals the normalized Gibbs diagonal weight, and every Peierls–Bogoliubov bound is
saturated. -/
theorem helmholtzFreeEnergy_eq_components [Nontrivial H] [FiniteDimensional ℂ H]
    (ρ : DensityOperator H) (hamiltonian : Observable H) (β : ℝ) (hβ : β ≠ 0)
    (hfree : hamiltonian.measurementExpectation ρ -
        (1 / β) * (vonNeumannEntropy ρ).toReal =
      -(1 / β) * Real.log (((gibbsOp_isTraceClass hamiltonian β).realTrace
        (gibbsOp_isPositive hamiltonian β).isSelfAdjoint))) :
    (∑' a : EigenvectorIndex ρ.op,
        diagonalExpectationValue (gibbsOp hamiltonian β)
          (gibbsOp_isPositive hamiltonian β).isSelfAdjoint
          (eigenvectorFamily ρ.isTraceClass.isCompact a)) =
        ((gibbsOp_isTraceClass hamiltonian β).realTrace
        (gibbsOp_isPositive hamiltonian β).isSelfAdjoint) ∧
      (∀ a : EigenvectorIndex ρ.op,
        a.1.1 =
          diagonalExpectationValue (gibbsOp hamiltonian β)
            (gibbsOp_isPositive hamiltonian β).isSelfAdjoint
            (eigenvectorFamily ρ.isTraceClass.isCompact a) /
              ((gibbsOp_isTraceClass hamiltonian β).realTrace
        (gibbsOp_isPositive hamiltonian β).isSelfAdjoint)) ∧
      (∀ a : EigenvectorIndex ρ.op,
        Real.exp (-β * diagonalExpectationValue hamiltonian.1 hamiltonian.2
          (eigenvectorFamily ρ.isTraceClass.isCompact a)) =
          diagonalExpectationValue (gibbsOp hamiltonian β)
            (gibbsOp_isPositive hamiltonian β).isSelfAdjoint
            (eigenvectorFamily ρ.isTraceClass.isCompact a)) := by
  apply (vonNeumannEntropy_le_gibbs_and_eq_components ρ hamiltonian β).2.2
  field_simp [hβ] at hfree
  linarith

end QuantumTheory
