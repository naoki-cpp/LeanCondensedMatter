import LeanCondensedMatter.SecondQuantization.Common.Perturbation.AnalyticDysonPartitionFunction
import Mathlib.Analysis.Normed.Ring.InfiniteSum

set_option linter.style.header false

/-!
# Analytic Dyson expansion of thermal insertion traces

Each nonnegative imaginary-time interval carries the interacting Gibbs
propagator. Its coefficients are the existing algebraic Dyson coefficients
left-multiplied by the inverse free evolution. Multiplying three such
intervals with two fixed observables between them gives the unnormalized
thermal two-insertion trace. The ordered interval lengths are arbitrary;
for two times in `[0, β]` they are `β - τ, τ - τ', τ'`.

The convolution is independent of particle statistics. Its identification
with globally time-ordered mixed external-insertion integrals and division
by the partition function are separate steps.
-/

namespace SecondQuantization.Common

open scoped BigOperators

noncomputable section

variable {Config : Type*} [Fintype Config]

/-- Coefficient of the interacting imaginary-time propagator, obtained by
undoing the free evolution of the canonical Dyson coefficient. -/
def dysonPropagatorCoeff (energy : Config → ℝ)
    (V : AlgebraicFock Config →ₗ[ℂ] AlgebraicFock Config) (t : ℝ) (n : ℕ) :
    FiniteContinuousOperator Config :=
  continuousDiagonalEvolution energy (-t) *
    finiteContinuousOperatorAlgEquiv (dysonCoeff energy V n t)

/-- The interacting imaginary-time propagator is the sum of its Dyson
coefficients, absolutely convergent at every complex coupling. -/
theorem hasSum_dysonPropagatorCoeff (energy : Config → ℝ)
    (V : AlgebraicFock Config →ₗ[ℂ] AlgebraicFock Config)
    {t : ℝ} (ht : 0 ≤ t) (lam : ℂ) :
    HasSum (fun n => lam ^ n • dysonPropagatorCoeff energy V t n)
      (NormedSpace.exp ((-t) • continuousInteractingHamiltonian energy V lam)) := by
  obtain ⟨M, hBound⟩ := Dyson.exists_continuousBoundedInteraction
    (continuousInteractionPicture energy V) ht
    (continuous_continuousInteractionPicture energy V)
    ContinuousLinearMap.norm_id_le
  have hs := (Dyson.hasSum_evolution_of_bound hBound.toBoundedInteraction lam
    ⟨ht, le_rfl⟩).mul_left (continuousDiagonalEvolution energy (-t))
  rw [continuousDiagonalEvolution_neg_mul_dysonEvolution_eq_exp energy V ht lam] at hs
  simpa only [Dyson.term, dysonPropagatorCoeff, finiteContinuousOperator_dysonCoeff_eq_coeff,
    mul_smul_comm] using hs

/-- The propagator coefficients are absolutely summable with the coupling
weights, including at the zero-length interval. -/
theorem summable_norm_dysonPropagatorCoeff (energy : Config → ℝ)
    (V : AlgebraicFock Config →ₗ[ℂ] AlgebraicFock Config)
    {t : ℝ} (ht : 0 ≤ t) (lam : ℂ) :
    Summable (fun n => ‖lam ^ n • dysonPropagatorCoeff energy V t n‖) := by
  obtain ⟨M, hBound⟩ := Dyson.exists_continuousBoundedInteraction
    (continuousInteractionPicture energy V) ht
    (continuous_continuousInteractionPicture energy V)
    ContinuousLinearMap.norm_id_le
  have hnorm : Summable (fun n : ℕ =>
      ‖Dyson.term (continuousInteractionPicture energy V) lam t n‖) :=
    (Dyson.summable_majorant (‖lam‖ * M) t).of_nonneg_of_le
      (fun n => norm_nonneg _)
      (fun n => Dyson.norm_term_le_of_bound hBound.toBoundedInteraction lam n ⟨ht, le_rfl⟩)
  apply (hnorm.mul_left ‖continuousDiagonalEvolution energy (-t)‖).of_nonneg_of_le
    (fun n => norm_nonneg _)
  intro n
  rw [dysonPropagatorCoeff, finiteContinuousOperator_dysonCoeff_eq_coeff,
    ← mul_smul_comm]
  exact norm_mul_le _ _

private theorem hasSum_weightedCauchy
    {f g : ℕ → FiniteContinuousOperator Config} {F G : FiniteContinuousOperator Config}
    (lam : ℂ)
    (hf : HasSum (fun n => lam ^ n • f n) F)
    (hg : HasSum (fun n => lam ^ n • g n) G)
    (hfNorm : Summable (fun n => ‖lam ^ n • f n‖))
    (hgNorm : Summable (fun n => ‖lam ^ n • g n‖)) :
    HasSum (fun n => lam ^ n • ∑ k ∈ Finset.range (n + 1), f k * g (n - k)) (F * G) ∧
      Summable (fun n => ‖lam ^ n •
        ∑ k ∈ Finset.range (n + 1), f k * g (n - k)‖) := by
  have hpoint (n : ℕ) :
      (∑ k ∈ Finset.range (n + 1), (lam ^ k • f k) *
          (lam ^ (n - k) • g (n - k))) =
        lam ^ n • ∑ k ∈ Finset.range (n + 1), f k * g (n - k) := by
    rw [Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro k hk
    have hkn : k ≤ n := Nat.le_of_lt_succ (Finset.mem_range.mp hk)
    rw [smul_mul_assoc, mul_smul_comm, smul_smul, ← pow_add, Nat.add_sub_of_le hkn]
  constructor
  · have hs := hasSum_sum_range_mul_of_summable_norm hfNorm hgNorm
    rw [hf.tsum_eq, hg.tsum_eq] at hs
    simpa only [hpoint] using hs
  · simpa only [hpoint] using
      summable_norm_sum_mul_range_of_summable_norm hfNorm hgNorm

/-- The unnormalized trace with two fixed operators between three thermal
intervals is the sum of the convolution of the three propagator coefficient
families. The operator order is preserved; no commutation of the observables
with the Hamiltonian is assumed. -/
theorem hasSum_dysonTwoInsertionTraceCoeff (energy : Config → ℝ)
    (V : AlgebraicFock Config →ₗ[ℂ] AlgebraicFock Config)
    (A B : FiniteContinuousOperator Config)
    {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (lam : ℂ) :
    HasSum (fun n => lam ^ n * ContinuousLinearMap.finiteDimensionalOperatorTrace
      (∑ k ∈ Finset.range (n + 1),
        (∑ j ∈ Finset.range (k + 1), dysonPropagatorCoeff energy V a j * A *
          (dysonPropagatorCoeff energy V b (k - j) * B)) *
            dysonPropagatorCoeff energy V c (n - k)))
      (ContinuousLinearMap.finiteDimensionalOperatorTrace
        (NormedSpace.exp ((-a) • continuousInteractingHamiltonian energy V lam) * A *
          (NormedSpace.exp ((-b) • continuousInteractingHamiltonian energy V lam) * B) *
          NormedSpace.exp ((-c) • continuousInteractingHamiltonian energy V lam))) := by
  let f := fun n => dysonPropagatorCoeff energy V a n * A
  let g := fun n => dysonPropagatorCoeff energy V b n * B
  let h := fun n => dysonPropagatorCoeff energy V c n
  have hf : HasSum (fun n => lam ^ n • f n)
      (NormedSpace.exp ((-a) • continuousInteractingHamiltonian energy V lam) * A) := by
    simpa only [f, smul_mul_assoc] using
      (hasSum_dysonPropagatorCoeff energy V ha lam).mul_right A
  have hg : HasSum (fun n => lam ^ n • g n)
      (NormedSpace.exp ((-b) • continuousInteractingHamiltonian energy V lam) * B) := by
    simpa only [g, smul_mul_assoc] using
      (hasSum_dysonPropagatorCoeff energy V hb lam).mul_right B
  have hfNorm : Summable (fun n => ‖lam ^ n • f n‖) := by
    apply ((summable_norm_dysonPropagatorCoeff energy V ha lam).mul_right ‖A‖).of_nonneg_of_le
      (fun n => norm_nonneg _)
    intro n
    rw [f, ← smul_mul_assoc]
    exact norm_mul_le _ _
  have hgNorm : Summable (fun n => ‖lam ^ n • g n‖) := by
    apply ((summable_norm_dysonPropagatorCoeff energy V hb lam).mul_right ‖B‖).of_nonneg_of_le
      (fun n => norm_nonneg _)
    intro n
    rw [g, ← smul_mul_assoc]
    exact norm_mul_le _ _
  obtain ⟨hfg, hfgNorm⟩ := hasSum_weightedCauchy lam hf hg hfNorm hgNorm
  have hAll := (hasSum_weightedCauchy lam hfg (hasSum_dysonPropagatorCoeff energy V hc lam)
    hfgNorm (summable_norm_dysonPropagatorCoeff energy V hc lam)).1
  simpa only [f, g, h, Function.comp_def, map_smul, smul_eq_mul] using
    hAll.map (ContinuousLinearMap.finiteDimensionalOperatorTrace (𝕜 := ℂ))
      ContinuousLinearMap.finiteDimensionalOperatorTrace.continuous

end
end SecondQuantization.Common
