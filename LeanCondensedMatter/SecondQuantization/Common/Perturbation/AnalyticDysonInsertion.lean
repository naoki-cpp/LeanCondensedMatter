import LeanCondensedMatter.SecondQuantization.Common.Perturbation.AnalyticDysonPartitionFunction
import LeanCondensedMatter.Math.Analysis.PowerSeries.AnalyticTaylor
import LeanCondensedMatter.Math.Analysis.Dyson.OrderedSimplex
import LeanCondensedMatter.Math.Combinatorics.FintypeProduct
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Data.List.FinRange
import Mathlib.Topology.Algebra.Monoid
import Mathlib.Topology.ContinuousMap.Compact

set_option linter.style.header false

/-!
# Analytic Dyson expansion of thermal insertion traces

Each nonnegative imaginary-time interval carries the interacting Gibbs
propagator. Its coefficients are the existing algebraic Dyson coefficients
left-multiplied by the inverse free evolution. Multiplying three such
intervals with fixed observables between them gives the unnormalized
thermal insertion traces and their Taylor series at zero coupling. The ordered interval lengths are arbitrary;
for two times in `[0, β]` they are `β - τ, τ - τ', τ'`.

The convolution is independent of particle statistics. Fixed-time sectors
of the unnormalized interaction-picture trace factor into these propagator
coefficients. The identification of the global mixed-event integrand and
partition-function normalization are separate steps.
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
    Summable (fun n => ‖lam ^ n • dysonPropagatorCoeff energy V t n‖) :=
  (hasSum_dysonPropagatorCoeff energy V ht lam).summable.norm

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

/-- The coefficient of the unnormalized thermal trace with one fixed
operator between two propagation intervals. -/
def dysonOneInsertionTraceCoeff (energy : Config → ℝ)
    (V : AlgebraicFock Config →ₗ[ℂ] AlgebraicFock Config)
    (A : FiniteContinuousOperator Config) (a b : ℝ) (n : ℕ) : ℂ :=
  ContinuousLinearMap.finiteDimensionalOperatorTrace
    (∑ k ∈ Finset.range (n + 1), dysonPropagatorCoeff energy V a k * A *
      dysonPropagatorCoeff energy V b (n - k))

/-- The unnormalized one-insertion trace is the sum of its Dyson
coefficients, preserving the operator order. -/
theorem hasSum_dysonOneInsertionTraceCoeff (energy : Config → ℝ)
    (V : AlgebraicFock Config →ₗ[ℂ] AlgebraicFock Config)
    (A : FiniteContinuousOperator Config)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (lam : ℂ) :
    HasSum (fun n => lam ^ n * dysonOneInsertionTraceCoeff energy V A a b n)
      (ContinuousLinearMap.finiteDimensionalOperatorTrace
        (NormedSpace.exp ((-a) • continuousInteractingHamiltonian energy V lam) * A *
          NormedSpace.exp ((-b) • continuousInteractingHamiltonian energy V lam))) := by
  let f := fun n => dysonPropagatorCoeff energy V a n * A
  have hf : HasSum (fun n => lam ^ n • f n)
      (NormedSpace.exp ((-a) • continuousInteractingHamiltonian energy V lam) * A) := by
    simpa only [f, smul_mul_assoc] using
      (hasSum_dysonPropagatorCoeff energy V ha lam).mul_right A
  have hAll := (hasSum_weightedCauchy lam hf
    (hasSum_dysonPropagatorCoeff energy V hb lam) hf.summable.norm
    (summable_norm_dysonPropagatorCoeff energy V hb lam)).1
  let trace : FiniteContinuousOperator Config →L[ℂ] ℂ :=
    ContinuousLinearMap.finiteDimensionalOperatorTrace
  simpa only [trace, f, dysonOneInsertionTraceCoeff, Function.comp_def,
    map_smul, smul_eq_mul] using hAll.map trace trace.continuous

/-- The coefficient of the unnormalized thermal trace with two fixed
operators between three propagation intervals. -/
def dysonTwoInsertionTraceCoeff (energy : Config → ℝ)
    (V : AlgebraicFock Config →ₗ[ℂ] AlgebraicFock Config)
    (A B : FiniteContinuousOperator Config) (a b c : ℝ) (n : ℕ) : ℂ :=
  ContinuousLinearMap.finiteDimensionalOperatorTrace
    (∑ k ∈ Finset.range (n + 1),
      (∑ j ∈ Finset.range (k + 1), dysonPropagatorCoeff energy V a j * A *
        (dysonPropagatorCoeff energy V b (k - j) * B)) *
          dysonPropagatorCoeff energy V c (n - k))

/-- The unnormalized trace with two fixed operators between three thermal
intervals is the sum of the convolution of the three propagator coefficient
families. The operator order is preserved; no commutation of the observables
with the Hamiltonian is assumed. -/
theorem hasSum_dysonTwoInsertionTraceCoeff (energy : Config → ℝ)
    (V : AlgebraicFock Config →ₗ[ℂ] AlgebraicFock Config)
    (A B : FiniteContinuousOperator Config)
    {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (lam : ℂ) :
    HasSum (fun n => lam ^ n * dysonTwoInsertionTraceCoeff energy V A B a b c n)
      (ContinuousLinearMap.finiteDimensionalOperatorTrace
        (NormedSpace.exp ((-a) • continuousInteractingHamiltonian energy V lam) * A *
          (NormedSpace.exp ((-b) • continuousInteractingHamiltonian energy V lam) * B) *
          NormedSpace.exp ((-c) • continuousInteractingHamiltonian energy V lam))) := by
  let f := fun n => dysonPropagatorCoeff energy V a n * A
  let g := fun n => dysonPropagatorCoeff energy V b n * B
  have hf : HasSum (fun n => lam ^ n • f n)
      (NormedSpace.exp ((-a) • continuousInteractingHamiltonian energy V lam) * A) := by
    simpa only [f, smul_mul_assoc] using
      (hasSum_dysonPropagatorCoeff energy V ha lam).mul_right A
  have hg : HasSum (fun n => lam ^ n • g n)
      (NormedSpace.exp ((-b) • continuousInteractingHamiltonian energy V lam) * B) := by
    simpa only [g, smul_mul_assoc] using
      (hasSum_dysonPropagatorCoeff energy V hb lam).mul_right B
  obtain ⟨hfg, hfgNorm⟩ :=
    hasSum_weightedCauchy lam hf hg hf.summable.norm hg.summable.norm
  have hAll := (hasSum_weightedCauchy lam hfg (hasSum_dysonPropagatorCoeff energy V hc lam)
    hfgNorm (summable_norm_dysonPropagatorCoeff energy V hc lam)).1
  let trace : FiniteContinuousOperator Config →L[ℂ] ℂ :=
    ContinuousLinearMap.finiteDimensionalOperatorTrace
  simpa only [trace, f, g, dysonTwoInsertionTraceCoeff, Function.comp_def, map_smul,
    smul_eq_mul] using
    hAll.map trace trace.continuous

/-- The actual one-insertion thermal trace has the Dyson convolution as
its Taylor series at zero coupling. -/
theorem hasFPowerSeriesAt_dysonOneInsertionTrace
    (energy : Config → ℝ)
    (V : AlgebraicFock Config →ₗ[ℂ] AlgebraicFock Config)
    (A : FiniteContinuousOperator Config) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    HasFPowerSeriesAt
      (fun lam => ContinuousLinearMap.finiteDimensionalOperatorTrace
        (NormedSpace.exp ((-a) • continuousInteractingHamiltonian energy V lam) * A *
          NormedSpace.exp ((-b) • continuousInteractingHamiltonian energy V lam)))
      (FormalMultilinearSeries.ofScalars ℂ (dysonOneInsertionTraceCoeff energy V A a b)) 0 := by
  refine ⟨⊤, ?_, by simp, ?_⟩
  · apply ge_of_eq
    apply FormalMultilinearSeries.radius_eq_top_of_summable_norm
    intro r
    simpa [norm_mul, norm_pow, mul_comm] using
      (hasSum_dysonOneInsertionTraceCoeff energy V A ha hb (r : ℂ)).summable.norm
  · intro lam _
    simpa [FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul, mul_comm] using
      hasSum_dysonOneInsertionTraceCoeff energy V A ha hb lam

/-- The actual two-insertion thermal trace has the Dyson convolution as
its Taylor series at zero coupling. The partition-function normalization
and connected subtraction are not included in this identity. -/
theorem hasFPowerSeriesAt_dysonTwoInsertionTrace
    (energy : Config → ℝ)
    (V : AlgebraicFock Config →ₗ[ℂ] AlgebraicFock Config)
    (A B : FiniteContinuousOperator Config)
    {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    HasFPowerSeriesAt
      (fun lam => ContinuousLinearMap.finiteDimensionalOperatorTrace
        (NormedSpace.exp ((-a) • continuousInteractingHamiltonian energy V lam) * A *
          (NormedSpace.exp ((-b) • continuousInteractingHamiltonian energy V lam) * B) *
          NormedSpace.exp ((-c) • continuousInteractingHamiltonian energy V lam)))
      (FormalMultilinearSeries.ofScalars ℂ
        (dysonTwoInsertionTraceCoeff energy V A B a b c)) 0 := by
  refine ⟨⊤, ?_, by simp, ?_⟩
  · apply ge_of_eq
    apply FormalMultilinearSeries.radius_eq_top_of_summable_norm
    intro r
    simpa [norm_mul, norm_pow, mul_comm] using
      (hasSum_dysonTwoInsertionTraceCoeff energy V A B ha hb hc (r : ℂ)).summable.norm
  · intro lam _
    simpa [FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul, mul_comm] using
      hasSum_dysonTwoInsertionTraceCoeff energy V A B ha hb hc lam

/-- Normalized one-insertion trace at zero imaginary time. This is the
thermal expectation of a fixed observable, including a source-variation
contact operator. Complex coupling is allowed for local Taylor expansion. -/
def analyticNormalizedOneInsertionTrace (energy : Config → ℝ)
    (V : AlgebraicFock Config →ₗ[ℂ] AlgebraicFock Config)
    (A : FiniteContinuousOperator Config) (β : ℝ) (lam : ℂ) : ℂ :=
  ContinuousLinearMap.finiteDimensionalOperatorTrace
      (NormedSpace.exp ((-β) • continuousInteractingHamiltonian energy V lam) * A) *
    (analyticDysonPartitionFunction energy β V lam)⁻¹

/-- The normalized one-insertion trace is analytic near zero coupling. -/
theorem analyticAt_analyticNormalizedOneInsertionTrace [Nonempty Config]
    (energy : Config → ℝ)
    (V : AlgebraicFock Config →ₗ[ℂ] AlgebraicFock Config)
    (A : FiniteContinuousOperator Config) {β : ℝ} (hβ : 0 ≤ β) :
    AnalyticAt ℂ (analyticNormalizedOneInsertionTrace energy V A β) 0 := by
  let F := analyticDysonPartitionFunction energy β V
  let FA (lam : ℂ) := ContinuousLinearMap.finiteDimensionalOperatorTrace
    (NormedSpace.exp ((-β) • continuousInteractingHamiltonian energy V lam) * A)
  have hF := hasFPowerSeriesAt_analyticDysonPartitionFunction energy hβ V
  have hA : HasFPowerSeriesAt FA
      (FormalMultilinearSeries.ofScalars ℂ (dysonOneInsertionTraceCoeff energy V A β 0)) 0 := by
    simpa only [FA, neg_zero, zero_smul, NormedSpace.exp_zero, mul_one] using
      (hasFPowerSeriesAt_dysonOneInsertionTrace energy V A hβ (le_refl (0 : ℝ)))
  have hF0 : F 0 ≠ 0 := by
    change analyticDysonPartitionFunction energy β V 0 ≠ 0
    rw [analyticDysonPartitionFunction_zero, ← constantCoeff_dysonTraceSeries energy β V]
    exact constantCoeff_dysonTraceSeries_ne_zero energy β V
  change AnalyticAt ℂ (FA * F⁻¹) 0
  exact hA.analyticAt.mul (hF.analyticAt.inv hF0)

/-- The normalized one-point expectation is analytic at zero coupling and
its Taylor coefficients are given by the insertion trace divided by the
interacting partition trace series. -/
theorem taylorSeries_analyticNormalizedOneInsertionTrace [Nonempty Config]
    (energy : Config → ℝ)
    (V : AlgebraicFock Config →ₗ[ℂ] AlgebraicFock Config)
    (A : FiniteContinuousOperator Config) {β : ℝ} (hβ : 0 ≤ β) :
    PowerSeries.taylorSeries (analyticNormalizedOneInsertionTrace energy V A β) =
      PowerSeries.mk (dysonOneInsertionTraceCoeff energy V A β 0) *
        (dysonTraceSeries energy β V)⁻¹ := by
  let F := analyticDysonPartitionFunction energy β V
  let FA (lam : ℂ) := ContinuousLinearMap.finiteDimensionalOperatorTrace
    (NormedSpace.exp ((-β) • continuousInteractingHamiltonian energy V lam) * A)
  have hF := hasFPowerSeriesAt_analyticDysonPartitionFunction energy hβ V
  have hA : HasFPowerSeriesAt FA
      (FormalMultilinearSeries.ofScalars ℂ (dysonOneInsertionTraceCoeff energy V A β 0)) 0 := by
    simpa only [FA, neg_zero, zero_smul, NormedSpace.exp_zero, mul_one] using
      (hasFPowerSeriesAt_dysonOneInsertionTrace energy V A hβ (le_refl (0 : ℝ)))
  have hF0 : F 0 ≠ 0 := by
    change analyticDysonPartitionFunction energy β V 0 ≠ 0
    rw [analyticDysonPartitionFunction_zero, ← constantCoeff_dysonTraceSeries energy β V]
    exact constantCoeff_dysonTraceSeries_ne_zero energy β V
  change PowerSeries.taylorSeries (FA * F⁻¹) = _
  have hTA : PowerSeries.taylorSeries FA =
      PowerSeries.mk (dysonOneInsertionTraceCoeff energy V A β 0) := by
    rw [PowerSeries.taylorSeries_eq_mk_of_hasFPowerSeriesAt hA]
    ext n
    simp only [PowerSeries.coeff_mk, FormalMultilinearSeries.coeff_ofScalars]
  have hTF : PowerSeries.taylorSeries F = dysonTraceSeries energy β V := by
    rw [PowerSeries.taylorSeries_eq_mk_of_hasFPowerSeriesAt hF]
    ext n
    simp only [PowerSeries.coeff_mk, dysonTraceSeries, dysonTraceFPowerSeries,
      FormalMultilinearSeries.coeff_ofScalars]
  rw [PowerSeries.taylorSeries_mul hA.analyticAt (hF.analyticAt.inv hF0),
    PowerSeries.taylorSeries_inv hF.analyticAt hF0, hTA, hTF]

/-- The connected thermal correlation of two operators at ordered imaginary
times, normalized by the interacting partition function. At complex
coupling this expression is analytic locally wherever the denominator
is nonzero. At zero interval length the given operator order is retained. -/
def analyticConnectedTwoInsertionTrace (energy : Config → ℝ)
    (V : AlgebraicFock Config →ₗ[ℂ] AlgebraicFock Config)
    (A B : FiniteContinuousOperator Config) (β τ τ' : ℝ) (lam : ℂ) : ℂ :=
  let H := continuousInteractingHamiltonian energy V lam
  let Z := analyticDysonPartitionFunction energy β V lam
  ContinuousLinearMap.finiteDimensionalOperatorTrace
      (NormedSpace.exp ((-(β - τ)) • H) * A *
        (NormedSpace.exp ((-(τ - τ')) • H) * B) * NormedSpace.exp ((-τ') • H)) * Z⁻¹ -
    (ContinuousLinearMap.finiteDimensionalOperatorTrace
      (NormedSpace.exp ((-(β - τ)) • H) * A * NormedSpace.exp ((-τ) • H)) * Z⁻¹) *
    (ContinuousLinearMap.finiteDimensionalOperatorTrace
      (NormedSpace.exp ((-(β - τ')) • H) * B * NormedSpace.exp ((-τ') • H)) * Z⁻¹)

/-- The finite connected thermal trace is analytic at zero coupling for
ordered imaginary times. The free partition function is nonzero. -/
theorem analyticAt_analyticConnectedTwoInsertionTrace [Nonempty Config]
    (energy : Config → ℝ)
    (V : AlgebraicFock Config →ₗ[ℂ] AlgebraicFock Config)
    (A B : FiniteContinuousOperator Config) {β τ τ' : ℝ}
    (h0 : 0 ≤ τ') (horder : τ' ≤ τ) (hβ : τ ≤ β) :
    AnalyticAt ℂ (analyticConnectedTwoInsertionTrace energy V A B β τ τ') 0 := by
  let F := analyticDysonPartitionFunction energy β V
  let H (lam : ℂ) := continuousInteractingHamiltonian energy V lam
  let FA (lam : ℂ) := ContinuousLinearMap.finiteDimensionalOperatorTrace
    (NormedSpace.exp ((-(β - τ)) • H lam) * A * NormedSpace.exp ((-τ) • H lam))
  let FB (lam : ℂ) := ContinuousLinearMap.finiteDimensionalOperatorTrace
    (NormedSpace.exp ((-(β - τ')) • H lam) * B * NormedSpace.exp ((-τ') • H lam))
  let FAB (lam : ℂ) := ContinuousLinearMap.finiteDimensionalOperatorTrace
    (NormedSpace.exp ((-(β - τ)) • H lam) * A *
      (NormedSpace.exp ((-(τ - τ')) • H lam) * B) * NormedSpace.exp ((-τ') • H lam))
  have hF := hasFPowerSeriesAt_analyticDysonPartitionFunction energy
    (h0.trans (horder.trans hβ)) V
  have hA := hasFPowerSeriesAt_dysonOneInsertionTrace energy V A
    (sub_nonneg.mpr hβ) (h0.trans horder)
  have hB := hasFPowerSeriesAt_dysonOneInsertionTrace energy V B
    (sub_nonneg.mpr (horder.trans hβ)) h0
  have hAB := hasFPowerSeriesAt_dysonTwoInsertionTrace energy V A B
    (sub_nonneg.mpr hβ) (sub_nonneg.mpr horder) h0
  have hF0 : F 0 ≠ 0 := by
    change analyticDysonPartitionFunction energy β V 0 ≠ 0
    rw [analyticDysonPartitionFunction_zero, ← constantCoeff_dysonTraceSeries energy β V]
    exact constantCoeff_dysonTraceSeries_ne_zero energy β V
  have hf : AnalyticAt ℂ F 0 := hF.analyticAt
  have ha : AnalyticAt ℂ FA 0 := hA.analyticAt
  have hb : AnalyticAt ℂ FB 0 := hB.analyticAt
  have hab : AnalyticAt ℂ FAB 0 := hAB.analyticAt
  have hi := hf.inv hF0
  change AnalyticAt ℂ (FAB * F⁻¹ - (FA * F⁻¹) * (FB * F⁻¹)) 0
  exact (hab.mul hi).sub ((ha.mul hi).mul (hb.mul hi))

/-- The Taylor series of the connected thermal trace is the formal
quotient and connected subtraction of the insertion trace coefficients.
Nonempty finite configurations guarantee a nonzero partition function
at zero coupling. -/
theorem taylorSeries_analyticConnectedTwoInsertionTrace [Nonempty Config]
    (energy : Config → ℝ)
    (V : AlgebraicFock Config →ₗ[ℂ] AlgebraicFock Config)
    (A B : FiniteContinuousOperator Config) {β τ τ' : ℝ}
    (h0 : 0 ≤ τ') (horder : τ' ≤ τ) (hβ : τ ≤ β) :
    let Z := dysonTraceSeries energy β V
    PowerSeries.taylorSeries (analyticConnectedTwoInsertionTrace energy V A B β τ τ') =
      PowerSeries.mk (dysonTwoInsertionTraceCoeff energy V A B (β - τ) (τ - τ') τ') * Z⁻¹ -
        (PowerSeries.mk (dysonOneInsertionTraceCoeff energy V A (β - τ) τ) * Z⁻¹) *
          (PowerSeries.mk (dysonOneInsertionTraceCoeff energy V B (β - τ') τ') * Z⁻¹) := by
  let F := analyticDysonPartitionFunction energy β V
  let H (lam : ℂ) := continuousInteractingHamiltonian energy V lam
  let FA (lam : ℂ) := ContinuousLinearMap.finiteDimensionalOperatorTrace
    (NormedSpace.exp ((-(β - τ)) • H lam) * A * NormedSpace.exp ((-τ) • H lam))
  let FB (lam : ℂ) := ContinuousLinearMap.finiteDimensionalOperatorTrace
    (NormedSpace.exp ((-(β - τ')) • H lam) * B * NormedSpace.exp ((-τ') • H lam))
  let FAB (lam : ℂ) := ContinuousLinearMap.finiteDimensionalOperatorTrace
    (NormedSpace.exp ((-(β - τ)) • H lam) * A *
      (NormedSpace.exp ((-(τ - τ')) • H lam) * B) * NormedSpace.exp ((-τ') • H lam))
  have hF := hasFPowerSeriesAt_analyticDysonPartitionFunction energy
    (h0.trans (horder.trans hβ)) V
  have hA := hasFPowerSeriesAt_dysonOneInsertionTrace energy V A
    (sub_nonneg.mpr hβ) (h0.trans horder)
  have hB := hasFPowerSeriesAt_dysonOneInsertionTrace energy V B
    (sub_nonneg.mpr (horder.trans hβ)) h0
  have hAB := hasFPowerSeriesAt_dysonTwoInsertionTrace energy V A B
    (sub_nonneg.mpr hβ) (sub_nonneg.mpr horder) h0
  have hF0 : F 0 ≠ 0 := by
    change analyticDysonPartitionFunction energy β V 0 ≠ 0
    rw [analyticDysonPartitionFunction_zero, ← constantCoeff_dysonTraceSeries energy β V]
    exact constantCoeff_dysonTraceSeries_ne_zero energy β V
  have hf : AnalyticAt ℂ F 0 := hF.analyticAt
  have ha : AnalyticAt ℂ FA 0 := hA.analyticAt
  have hb : AnalyticAt ℂ FB 0 := hB.analyticAt
  have hab : AnalyticAt ℂ FAB 0 := hAB.analyticAt
  have hi := hf.inv hF0
  change PowerSeries.taylorSeries (FAB * F⁻¹ - (FA * F⁻¹) * (FB * F⁻¹)) = _
  rw [PowerSeries.taylorSeries_sub (hab.mul hi) ((ha.mul hi).mul (hb.mul hi)),
    PowerSeries.taylorSeries_mul (ha.mul hi) (hb.mul hi),
    PowerSeries.taylorSeries_mul hab hi, PowerSeries.taylorSeries_mul ha hi,
    PowerSeries.taylorSeries_mul hb hi, PowerSeries.taylorSeries_inv hf hF0]
  have hTF : PowerSeries.taylorSeries F = dysonTraceSeries energy β V := by
    rw [PowerSeries.taylorSeries_eq_mk_of_hasFPowerSeriesAt hF]
    ext n
    simp only [PowerSeries.coeff_mk, dysonTraceSeries, dysonTraceFPowerSeries,
      FormalMultilinearSeries.coeff_ofScalars]
  have hTA : PowerSeries.taylorSeries FA =
      PowerSeries.mk (dysonOneInsertionTraceCoeff energy V A (β - τ) τ) := by
    rw [PowerSeries.taylorSeries_eq_mk_of_hasFPowerSeriesAt hA]
    ext n
    simp only [PowerSeries.coeff_mk, FormalMultilinearSeries.coeff_ofScalars]
  have hTB : PowerSeries.taylorSeries FB =
      PowerSeries.mk (dysonOneInsertionTraceCoeff energy V B (β - τ') τ') := by
    rw [PowerSeries.taylorSeries_eq_mk_of_hasFPowerSeriesAt hB]
    ext n
    simp only [PowerSeries.coeff_mk, FormalMultilinearSeries.coeff_ofScalars]
  have hTAB : PowerSeries.taylorSeries FAB =
      PowerSeries.mk (dysonTwoInsertionTraceCoeff energy V A B (β - τ) (τ - τ') τ') := by
    rw [PowerSeries.taylorSeries_eq_mk_of_hasFPowerSeriesAt hAB]
    ext n
    simp only [PowerSeries.coeff_mk, FormalMultilinearSeries.coeff_ofScalars]
  rw [hTF, hTA, hTB, hTAB]

/-- At a fixed nonnegative inverse temperature the connected thermal trace
has a Taylor expansion in coupling that can be integrated against any
continuous imaginary-time weight. Analyticity is established in the
supremum norm, so the coefficient exchange is uniform on the full interval.
In particular the weight may be a bosonic Matsubara phase. -/
theorem analyticAt_and_coeff_taylorSeries_integral_analyticConnectedTwoInsertionTrace [Nonempty Config]
    (energy : Config → ℝ)
    (V : AlgebraicFock Config →ₗ[ℂ] AlgebraicFock Config)
    (A B : FiniteContinuousOperator Config) {β : ℝ} (hβ : 0 ≤ β)
    (w : ℝ → ℂ) (hw : Continuous w) (n : ℕ) :
    AnalyticAt ℂ (fun z => ∫ t in (0 : ℝ)..β,
      w t * analyticConnectedTwoInsertionTrace energy V A B β t 0 z) 0 ∧
    PowerSeries.coeff n (PowerSeries.taylorSeries (fun z =>
      ∫ t in (0 : ℝ)..β, w t * analyticConnectedTwoInsertionTrace energy V A B β t 0 z)) =
      ∫ t in (0 : ℝ)..β, w t * PowerSeries.coeff n
        (PowerSeries.taylorSeries (analyticConnectedTwoInsertionTrace energy V A B β t 0)) := by
  let T := Set.Icc (0 : ℝ) β
  let Op := FiniteContinuousOperator Config
  let H₀ := continuousDiagonalHamiltonian energy
  let Vc := finiteContinuousOperatorAlgEquiv V
  let Q (s : C(T, ℝ)) (X : Op) : C(T, Op) :=
    ⟨fun t => s t • X, s.continuous.smul continuous_const⟩
  let E (s : C(T, ℝ)) (z : ℂ) : C(T, Op) :=
    NormedSpace.exp (Q s H₀ + z • Q s Vc)
  have hE (s : C(T, ℝ)) : AnalyticAt ℂ (E s) 0 := by
    have hAff : AnalyticAt ℂ (fun z : ℂ => Q s H₀ + z • Q s Vc) 0 :=
      analyticAt_const.add (analyticAt_id.smul analyticAt_const)
    exact (NormedSpace.exp_analytic _).comp hAff
  have hEval (s : C(T, ℝ)) (z : ℂ) (t : T) :
      E s z t = NormedSpace.exp (s t • continuousInteractingHamiltonian energy V z) := by
    let ev : C(T, Op) →+* Op :=
      (Pi.evalRingHom (fun _ : T => Op) t).comp ContinuousMap.coeFnRingHom
    have hev : Continuous ev := (ContinuousMap.evalCLM ℂ t).continuous
    change ev (NormedSpace.exp (Q s H₀ + z • Q s Vc)) = _
    have hball : Q s H₀ + z • Q s Vc ∈
        Metric.eball (0 : C(T, Op)) (NormedSpace.expSeries ℂ C(T, Op)).radius := by
      rw [NormedSpace.expSeries_radius_eq_top]
      exact edist_lt_top _ _
    rw [NormedSpace.map_exp_of_mem_ball ev hev _ hball]
    congr 1
    change s t • H₀ + z • (s t • Vc) = s t • continuousInteractingHamiltonian energy V z
    rw [continuousInteractingHamiltonian, smul_add, smul_comm (s t) z]
  let s : C(T, ℝ) := ⟨fun t => -(β - (t : ℝ)), by fun_prop⟩
  let u : C(T, ℝ) := ⟨fun t => -(t : ℝ), by fun_prop⟩
  let v : C(T, ℝ) := ContinuousMap.const T (-β)
  let AC := ContinuousMap.const T A
  let BC := ContinuousMap.const T B
  let trace : Op →L[ℂ] ℂ := ContinuousLinearMap.finiteDimensionalOperatorTrace
  let tr := ContinuousLinearMap.compLeftContinuous ℂ T trace
  let FA (z : ℂ) := tr (E s z * AC * E u z)
  let FB (z : ℂ) := tr (E v z * BC)
  let FAB (z : ℂ) := tr (E s z * AC * (E u z * BC))
  have hPA : AnalyticAt ℂ (fun z => E s z * AC) 0 := (hE s).mul analyticAt_const
  have hQB : AnalyticAt ℂ (fun z => E u z * BC) 0 := (hE u).mul analyticAt_const
  have ha : AnalyticAt ℂ FA 0 := (tr.analyticAt _).comp (hPA.mul (hE u))
  have hb : AnalyticAt ℂ FB 0 :=
    (tr.analyticAt _).comp ((hE v).mul analyticAt_const)
  have hab : AnalyticAt ℂ FAB 0 := (tr.analyticAt _).comp (hPA.mul hQB)
  let Z := analyticDysonPartitionFunction energy β V
  have hz : AnalyticAt ℂ Z 0 :=
    (hasFPowerSeriesAt_analyticDysonPartitionFunction energy hβ V).analyticAt
  have hz0 : Z 0 ≠ 0 := by
    change analyticDysonPartitionFunction energy β V 0 ≠ 0
    rw [analyticDysonPartitionFunction_zero, ← constantCoeff_dysonTraceSeries energy β V]
    exact constantCoeff_dysonTraceSeries_ne_zero energy β V
  have hi := hz.inv hz0
  let F (z : ℂ) := (Z z)⁻¹ • FAB z - ((Z z)⁻¹ • FA z) * ((Z z)⁻¹ • FB z)
  have hF : AnalyticAt ℂ F 0 := (hi.smul hab).sub ((hi.smul ha).mul (hi.smul hb))
  apply PowerSeries.analyticAt_and_coeff_taylorSeries_intervalIntegral hβ w hw _ F hF _ n
  intro z t
  change (Z z)⁻¹ * trace (E s z t * A * (E u z t * B)) -
    ((Z z)⁻¹ * trace (E s z t * A * E u z t)) *
    ((Z z)⁻¹ * trace (E v z t * B)) = _
  simp only [hEval, s, u, v, ContinuousMap.coe_mk, ContinuousMap.const_apply,
    analyticConnectedTwoInsertionTrace, sub_zero, neg_zero, zero_smul,
    NormedSpace.exp_zero, mul_one, Z, trace]
  ring

private theorem continuousDiagonalEvolution_mul_assoc (energy : Config → ℝ)
    (s t : ℝ) (X : FiniteContinuousOperator Config) :
    continuousDiagonalEvolution energy s * (continuousDiagonalEvolution energy t * X) =
      continuousDiagonalEvolution energy (s + t) * X := by
  rw [← mul_assoc, continuousDiagonalEvolution_add]

/-- A one-insertion time-order sector of the unnormalized free-weighted
interaction-picture trace is the corresponding ordered product of the
interacting propagator coefficients. The fixed observable is transported
to its insertion time, not evolved by the interacting Hamiltonian. -/
theorem orderedSimplexCutIntegral_interactionPicture_trace
    (energy : Config → ℝ)
    (V A : AlgebraicFock Config →ₗ[ℂ] AlgebraicFock Config)
    (n k : ℕ) (hk : k ≤ n) (c β : ℝ) :
    intervalIntegral.orderedSimplexCutIntegral n k c β (fun σ =>
      let xs := List.ofFn (fun i => -continuousInteractionPicture energy V (σ i))
      ContinuousLinearMap.finiteDimensionalOperatorTrace
        (continuousDiagonalEvolution energy (-β) *
          ((xs.take k).prod * continuousInteractionPicture energy A c * (xs.drop k).prod))) =
      ContinuousLinearMap.finiteDimensionalOperatorTrace
        (dysonPropagatorCoeff energy V (β - c) k * finiteContinuousOperatorAlgEquiv A *
          dysonPropagatorCoeff energy V c (n - k)) := by
  let L : FiniteContinuousOperator Config →L[ℂ] ℂ :=
    ContinuousLinearMap.finiteDimensionalOperatorTrace.comp
      ((ContinuousLinearMap.mul ℂ (FiniteContinuousOperator Config))
        (continuousDiagonalEvolution energy (-β)))
  change intervalIntegral.orderedSimplexCutIntegral n k c β (fun σ =>
      let xs := List.ofFn (fun i => -continuousInteractionPicture energy V (σ i))
      L ((xs.take k).prod * continuousInteractionPicture energy A c * (xs.drop k).prod)) = _
  rw [Dyson.orderedSimplexCutIntegral_map_prod _
    (continuous_continuousInteractionPicture energy V) L _ n k hk c β]
  simp only [dysonCoeff_continuousInteractionPicture_add]
  simp only [L, ContinuousLinearMap.comp_apply, ContinuousLinearMap.mul_apply',
    continuousInteractionPicture_eq_conj,
    dysonPropagatorCoeff, finiteContinuousOperator_dysonCoeff_eq_coeff, mul_assoc,
    continuousDiagonalEvolution_mul_assoc, neg_add_cancel, continuousDiagonalEvolution_zero,
    one_mul]
  rw [show -β + c = -(β - c) by ring]

/-- A two-insertion time-order sector gives the unnormalized thermal
trace of three propagator coefficients separated by the fixed observables,
in precisely the same noncommutative order. -/
theorem orderedSimplexTwoCutIntegral_interactionPicture_trace
    (energy : Config → ℝ)
    (V A B : AlgebraicFock Config →ₗ[ℂ] AlgebraicFock Config)
    (n k m : ℕ) (hkm : k + m ≤ n) (c d β : ℝ) :
    intervalIntegral.orderedSimplexTwoCutIntegral n k m c d β (fun σ =>
      let xs := List.ofFn (fun i => -continuousInteractionPicture energy V (σ i))
      ContinuousLinearMap.finiteDimensionalOperatorTrace
        (continuousDiagonalEvolution energy (-β) *
          ((xs.take k).prod * continuousInteractionPicture energy A d *
            (((xs.drop k).take m).prod * continuousInteractionPicture energy B c *
              (xs.drop (k + m)).prod)))) =
      ContinuousLinearMap.finiteDimensionalOperatorTrace
        (dysonPropagatorCoeff energy V (β - d) k * finiteContinuousOperatorAlgEquiv A *
          (dysonPropagatorCoeff energy V (d - c) m * finiteContinuousOperatorAlgEquiv B *
            dysonPropagatorCoeff energy V c (n - k - m))) := by
  let L : FiniteContinuousOperator Config →L[ℂ] ℂ :=
    ContinuousLinearMap.finiteDimensionalOperatorTrace.comp
      ((ContinuousLinearMap.mul ℂ (FiniteContinuousOperator Config))
        (continuousDiagonalEvolution energy (-β)))
  change intervalIntegral.orderedSimplexTwoCutIntegral n k m c d β (fun σ =>
      let xs := List.ofFn (fun i => -continuousInteractionPicture energy V (σ i))
      L ((xs.take k).prod * continuousInteractionPicture energy A d *
        (((xs.drop k).take m).prod * continuousInteractionPicture energy B c *
          (xs.drop (k + m)).prod))) = _
  rw [Dyson.orderedSimplexTwoCutIntegral_map_prod _
    (continuous_continuousInteractionPicture energy V) L _ _ n k m hkm c d β]
  simp only [dysonCoeff_continuousInteractionPicture_add]
  simp only [L, ContinuousLinearMap.comp_apply, ContinuousLinearMap.mul_apply',
    continuousInteractionPicture_eq_conj,
    dysonPropagatorCoeff, finiteContinuousOperator_dysonCoeff_eq_coeff, mul_assoc,
    continuousDiagonalEvolution_mul_assoc, neg_add_cancel, continuousDiagonalEvolution_zero,
    one_mul]
  rw [show -β + d = -(β - d) by ring, show -d + c = -(d - c) by ring]

/-- A globally measurable one-insertion integrand gives the thermal trace
coefficient by splitting at the insertion time. -/
theorem orderedSimplexIntegral_eq_dysonOneInsertionTraceCoeff
    (energy : Config → ℝ)
    (V A : AlgebraicFock Config →ₗ[ℂ] AlgebraicFock Config)
    (n : ℕ) {c β : ℝ} (hc : 0 ≤ c) (hcβ : c ≤ β)
    (f : (Fin n → ℝ) → ℂ) (hf : intervalIntegral.MeasurableLocallyBounded f)
    (h : ∀ σ : Fin n → ℝ, StrictAnti σ → (∀ i, σ i < β) →
      let k := intervalIntegral.orderedSimplexAboveCutCount c σ
      let xs := List.ofFn (fun i => -continuousInteractionPicture energy V (σ i))
      f σ = ContinuousLinearMap.finiteDimensionalOperatorTrace
        (continuousDiagonalEvolution energy (-β) *
          ((xs.take k).prod * continuousInteractionPicture energy A c * (xs.drop k).prod))) :
    intervalIntegral.orderedSimplexIntegral n β f =
      dysonOneInsertionTraceCoeff energy V (finiteContinuousOperatorAlgEquiv A) (β - c) c n := by
  let branch (k : ℕ) (σ : Fin n → ℝ) :=
    let xs := List.ofFn (fun i => -continuousInteractionPicture energy V (σ i))
    ContinuousLinearMap.finiteDimensionalOperatorTrace
      (continuousDiagonalEvolution energy (-β) *
        ((xs.take k).prod * continuousInteractionPicture energy A c * (xs.drop k).prod))
  have hbranch (k : ℕ) : intervalIntegral.MeasurableLocallyBounded (branch k) := by
    let g (i : Fin n) (σ : Fin n → ℝ) := -continuousInteractionPicture energy V (σ i)
    have hprod (l : List (Fin n)) : Continuous (fun σ => (l.map (fun i => g i σ)).prod) := by
      refine continuous_list_prod (f := g) l fun i _ => ?_
      exact ((continuous_continuousInteractionPicture energy V).comp (continuous_apply i)).neg
    apply intervalIntegral.Continuous.measurableLocallyBounded
    unfold branch
    simp only [List.ofFn_eq_map, ← List.map_drop, ← List.map_take]
    let l := List.finRange n
    exact ContinuousLinearMap.finiteDimensionalOperatorTrace.continuous.comp
      (continuous_const.mul (((hprod (l.take k)).mul continuous_const).mul (hprod (l.drop k))))
  rw [intervalIntegral.orderedSimplexIntegral_eq_sum_cut_of_eq n hc hcβ f hf
    branch (fun k _ => hbranch k) h]
  unfold dysonOneInsertionTraceCoeff
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro k hk
  exact orderedSimplexCutIntegral_interactionPicture_trace energy V A n k
    (Nat.le_of_lt_succ (Finset.mem_range.mp hk)) c β

/-- A measurable locally bounded integrand agreeing with the ordered
two-insertion product on the strict time chamber has the full thermal
trace coefficient. Its branch is selected by the two cumulative cut
counts, so no continuity of the global integrand at the cuts is needed.
The free weight is unnormalized. -/
theorem orderedSimplexIntegral_eq_dysonTwoInsertionTraceCoeff
    (energy : Config → ℝ)
    (V A B : AlgebraicFock Config →ₗ[ℂ] AlgebraicFock Config)
    (n : ℕ) {c d β : ℝ} (hc : 0 ≤ c) (hcd : c ≤ d) (hdβ : d ≤ β)
    (f : (Fin n → ℝ) → ℂ) (hf : intervalIntegral.MeasurableLocallyBounded f)
    (h : ∀ σ : Fin n → ℝ, StrictAnti σ → (∀ i, σ i < β) →
      let k := intervalIntegral.orderedSimplexAboveCutCount d σ
      let m := intervalIntegral.orderedSimplexAboveCutCount c σ - k
      let xs := List.ofFn (fun i => -continuousInteractionPicture energy V (σ i))
      f σ = ContinuousLinearMap.finiteDimensionalOperatorTrace
        (continuousDiagonalEvolution energy (-β) *
          ((xs.take k).prod * continuousInteractionPicture energy A d *
            (((xs.drop k).take m).prod * continuousInteractionPicture energy B c *
              (xs.drop (k + m)).prod)))) :
    intervalIntegral.orderedSimplexIntegral n β f =
      dysonTwoInsertionTraceCoeff energy V (finiteContinuousOperatorAlgEquiv A)
        (finiteContinuousOperatorAlgEquiv B) (β - d) (d - c) c n := by
  let branch (k m : ℕ) (σ : Fin n → ℝ) :=
    let xs := List.ofFn (fun i => -continuousInteractionPicture energy V (σ i))
    ContinuousLinearMap.finiteDimensionalOperatorTrace
      (continuousDiagonalEvolution energy (-β) *
        ((xs.take k).prod * continuousInteractionPicture energy A d *
          (((xs.drop k).take m).prod * continuousInteractionPicture energy B c *
            (xs.drop (k + m)).prod)))
  have hbranch (k m : ℕ) : intervalIntegral.MeasurableLocallyBounded (branch k m) := by
    let g (i : Fin n) (σ : Fin n → ℝ) := -continuousInteractionPicture energy V (σ i)
    have hprod (l : List (Fin n)) : Continuous (fun σ => (l.map (fun i => g i σ)).prod) := by
      refine continuous_list_prod (f := g) l fun i _ => ?_
      exact ((continuous_continuousInteractionPicture energy V).comp (continuous_apply i)).neg
    apply intervalIntegral.Continuous.measurableLocallyBounded
    unfold branch
    simp only [List.ofFn_eq_map, ← List.map_drop, ← List.map_take]
    let l := List.finRange n
    exact ContinuousLinearMap.finiteDimensionalOperatorTrace.continuous.comp
      (continuous_const.mul (((hprod (l.take k)).mul continuous_const).mul
        (((hprod ((l.drop k).take m)).mul continuous_const).mul (hprod (l.drop (k + m))))))
  rw [intervalIntegral.orderedSimplexIntegral_eq_sum_twoCut_of_eq n hc hcd hdβ f hf
    branch (fun k m _ => hbranch k m) h]
  calc
    _ = ∑ k ∈ Finset.range (n + 1), ∑ m ∈ Finset.range (n - k + 1),
        ContinuousLinearMap.finiteDimensionalOperatorTrace
          (dysonPropagatorCoeff energy V (β - d) k * finiteContinuousOperatorAlgEquiv A *
            (dysonPropagatorCoeff energy V (d - c) m * finiteContinuousOperatorAlgEquiv B *
              dysonPropagatorCoeff energy V c (n - k - m))) := by
      apply Finset.sum_congr rfl
      intro k hk
      apply Finset.sum_congr rfl
      intro m hm
      have hk' := Finset.mem_range.mp hk
      have hm' := Finset.mem_range.mp hm
      have hkm : k + m ≤ n := by omega
      exact orderedSimplexTwoCutIntegral_interactionPicture_trace energy V A B n k m hkm c d β
    _ = _ := by
      rw [Combinatorics.sum_range_sum_range_sub_eq_sum_range_sum_range_total]
      unfold dysonTwoInsertionTraceCoeff
      simp only [Finset.sum_mul, map_sum]
      apply Finset.sum_congr rfl
      intro s hs
      apply Finset.sum_congr rfl
      intro k hk
      have hk' := Finset.mem_range.mp hk
      have hsub : n - k - (s - k) = n - s := by omega
      rw [hsub]
      simp only [mul_assoc]

end
end SecondQuantization.Common
