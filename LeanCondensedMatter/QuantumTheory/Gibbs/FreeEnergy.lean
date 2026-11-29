import LeanCondensedMatter.Analysis.Inequalities.Gibbs
import LeanCondensedMatter.QuantumTheory.POVM.SpectralResolution
import LeanCondensedMatter.QuantumTheory.Gibbs.State
import LeanCondensedMatter.QuantumTheory.Entropy.Basic
import LeanCondensedMatter.Analysis.Inequalities.PeierlsBogoliubov
import Mathlib.Topology.Algebra.InfiniteSum.Real
import LeanCondensedMatter.Analysis.Operator.TraceClass.Spectral

/-!
# Helmholtz free-energy inequality

For any density operator, bounded Hamiltonian, and positive inverse temperature, the Helmholtz free
energy is bounded below by the free energy determined by the spectral trace of `e^{-βH}`.
-/

namespace QuantumTheory

open ContinuousLinearMap
open scoped ComplexOrder

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The spectral trace of a finite-dimensional Gibbs operator is strictly positive. -/
theorem spectralTrace_gibbsOp_pos [Nontrivial H] [FiniteDimensional ℂ H]
    (hamiltonian : Observable H) (β : ℝ) :
    0 < spectralTrace (gibbsOp hamiltonian β) := by
  let htrace := gibbsOp_spectralTraceClass hamiltonian β
  exact htrace.spectralTrace_pos (gibbsOp_isPositive hamiltonian β) (gibbsOp_ne_zero hamiltonian β)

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
    vonNeumannEntropy ρ ≠ ⊤ ∧
    (vonNeumannEntropy ρ).toReal ≤
      β * hamiltonian.measurementExpectation ρ + Real.log (spectralTrace (gibbsOp hamiltonian β)) ∧
    ((vonNeumannEntropy ρ).toReal =
      β * hamiltonian.measurementExpectation ρ + Real.log (spectralTrace (gibbsOp hamiltonian β)) →
      (∑' a : EigenvectorIndex ρ.op,
          diagonalExpectationValue (gibbsOp hamiltonian β)
            (gibbsOp_isPositive hamiltonian β).isSelfAdjoint
            (eigenvectorFamily ρ.spectralTraceClass.compact a)) =
          spectralTrace (gibbsOp hamiltonian β) ∧
        (∀ a : EigenvectorIndex ρ.op,
          a.1.1 =
            diagonalExpectationValue (gibbsOp hamiltonian β)
              (gibbsOp_isPositive hamiltonian β).isSelfAdjoint
              (eigenvectorFamily ρ.spectralTraceClass.compact a) /
                spectralTrace (gibbsOp hamiltonian β)) ∧
        (∀ a : EigenvectorIndex ρ.op,
          Real.exp (-β * diagonalExpectationValue hamiltonian.1 hamiltonian.2
            (eigenvectorFamily ρ.spectralTraceClass.compact a)) =
            diagonalExpectationValue (gibbsOp hamiltonian β)
              (gibbsOp_isPositive hamiltonian β).isSelfAdjoint
              (eigenvectorFamily ρ.spectralTraceClass.compact a))) := by
  set d := eigenvectorFamily ρ.spectralTraceClass.compact with hd_def
  set p : EigenvectorIndex ρ.op → ℝ := fun a => a.1.1 with hp_def
  set h : EigenvectorIndex ρ.op → ℝ :=
    fun a => diagonalExpectationValue hamiltonian.1 hamiltonian.2 (d a) with hh_def
  set q : EigenvectorIndex ρ.op → ℝ := fun a =>
    diagonalExpectationValue (gibbsOp hamiltonian β)
      (gibbsOp_isPositive hamiltonian β).isSelfAdjoint (d a) with hq_def
  set Z : ℝ := spectralTrace (gibbsOp hamiltonian β) with hZ_def
  have hZpos : 0 < Z := spectralTrace_gibbsOp_pos hamiltonian β
  have hd_orth : Orthonormal ℂ d :=
    orthonormal_eigenvectorFamily ρ.spectralTraceClass.compact ρ.isSymmetric
  have hd_unit : ∀ a, ‖d a‖ = 1 := eigenvectorFamily_norm_eq_one ρ
  let hGibbs : SpectralTraceClass (gibbsOp hamiltonian β) :=
    gibbsOp_spectralTraceClass hamiltonian β
  have hstep1 : ∀ a, Real.exp (-β * h a) ≤ q a := fun a => by
    simpa [hh_def, hq_def] using
      exp_neg_beta_energy_le_gibbs_diagonal hamiltonian β (d a) (hd_unit a)
  have hqpos : ∀ a, 0 < q a := fun a => (Real.exp_pos _).trans_le (hstep1 a)
  have hstep2 : ∀ a, -Real.log (q a) ≤ β * h a := fun a =>
    Real.neg_log_le_of_exp_le (u := β * h a) (by rw [← neg_mul]; exact hstep1 a)
  have hp_hasSum : HasSum p 1 := by
    simpa [p] using ρ.hasSum_eigenvalues_eq_one
  have hph_hasSum := ρ.hasSum_observableExpectation hamiltonian
  rw [← hamiltonian.measurementExpectation_eq_observableExpectation ρ] at hph_hasSum
  have hq_summable_and_le : Summable q ∧ ∑' a, q a ≤ Z := by
    have hbound := hGibbs.sum_diagonalExpectationValue_le_spectralTrace
      (gibbsOp_isPositive hamiltonian β).toLinearMap hd_orth
    simpa [Z, hq_def] using hbound
  obtain ⟨hnML_summable, hfinal⟩ :=
    Real.summable_negMulLog_and_tsum_le_gibbs
      p q h β Z (fun a => ρ.eigenvalue_nonneg a)
      hp_hasSum hph_hasSum.summable
      hq_summable_and_le.1 hq_summable_and_le.2 hqpos hZpos hstep2
  obtain ⟨hEntropyNeTop, hToReal⟩ :=
    vonNeumannEntropy_ne_top_and_toReal_eq_tsum ρ hnML_summable
  refine ⟨hEntropyNeTop, ?_, ?_⟩
  · rw [hToReal, ← hph_hasSum.tsum_eq]
    exact hfinal
  · intro hEntropyTarget
    have hnMLTarget :
        ∑' a, Real.negMulLog (p a) = β * hamiltonian.measurementExpectation ρ + Real.log Z := by
      rw [← hToReal]
      exact hEntropyTarget
    have hequality := (Real.tsum_negMulLog_eq_gibbs_iff
      p q h β Z (fun a => ρ.eigenvalue_nonneg a) hp_hasSum hph_hasSum.summable
      hq_summable_and_le.1 hq_summable_and_le.2 hqpos hZpos hstep2).mp
        (by rw [hph_hasSum.tsum_eq]; exact hnMLTarget)
    obtain ⟨hqsum_eq, hscalar⟩ := hequality
    have hpeierls : ∀ a, Real.exp (-β * h a) = q a := fun a => by
      have hlogeq : Real.log (q a) = -β * h a := by
        linarith [(hscalar a).2]
      calc
        Real.exp (-β * h a) = Real.exp (Real.log (q a)) := by rw [hlogeq]
        _ = q a := Real.exp_log (hqpos a)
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
      -(1 / β) * Real.log (spectralTrace (gibbsOp hamiltonian β)) ≤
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

end QuantumTheory
