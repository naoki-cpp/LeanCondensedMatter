import LeanCondensedMatter.Math.Analysis.OrderedSimplex.EventCut
import LeanCondensedMatter.SecondQuantization.Common.Perturbation.AnalyticDysonPartitionFunction
import LeanCondensedMatter.SecondQuantization.Common.Perturbation.DysonExponential
import LeanCondensedMatter.Math.Analysis.PowerSeries.AnalyticTaylor
import LeanCondensedMatter.Math.Analysis.Dyson.OrderedSimplex
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Data.List.FinRange
import Mathlib.Topology.Algebra.Monoid
import Mathlib.Topology.ContinuousMap.Compact

set_option linter.style.header false

/-!
# Analytic Dyson expansion of thermal insertion traces

The interacting Gibbs propagators on nonnegative imaginary-time intervals
are convolved in operator order with fixed observables between them. This
gives the unnormalized thermal insertion traces and their Taylor series
at zero coupling. For two ordered times in `[0, β]` the interval lengths
are `β - τ, τ - τ', τ'`.

The convolution is independent of particle statistics. Fixed-time sectors
of the unnormalized interaction-picture trace factor into these propagator
coefficients. The identification of the global mixed-event integrand and
partition-function normalization are separate steps.
-/

namespace SecondQuantization.Common

open scoped BigOperators Topology

noncomputable section

variable {Config : Type*} [Fintype Config]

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
  have hAll := hasSum_pow_smul_cauchy lam
    (ContinuousLinearMap.mul ℂ (FiniteContinuousOperator Config))
    (hasSum_weighted_mul_right A (hasSum_dysonPropagatorCoeff energy V ha lam))
    (hasSum_dysonPropagatorCoeff energy V hb lam)
  exact hAll.1.map_weighted ContinuousLinearMap.finiteDimensionalOperatorTrace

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
  have hAB := hasSum_pow_smul_cauchy lam
    (ContinuousLinearMap.mul ℂ (FiniteContinuousOperator Config))
    (hasSum_weighted_mul_right A (hasSum_dysonPropagatorCoeff energy V ha lam))
    (hasSum_weighted_mul_right B (hasSum_dysonPropagatorCoeff energy V hb lam))
  have hAll := hasSum_pow_smul_cauchy lam
    (ContinuousLinearMap.mul ℂ (FiniteContinuousOperator Config)) hAB
    (hasSum_dysonPropagatorCoeff energy V hc lam)
  exact hAll.1.map_weighted ContinuousLinearMap.finiteDimensionalOperatorTrace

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
      (FormalMultilinearSeries.ofScalars ℂ (dysonOneInsertionTraceCoeff energy V A a b)) 0 :=
  (HasFPowerSeriesOnBall.of_hasSum_pow_mul
    (hasSum_dysonOneInsertionTraceCoeff energy V A ha hb)).hasFPowerSeriesAt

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
        (dysonTwoInsertionTraceCoeff energy V A B a b c)) 0 :=
  (HasFPowerSeriesOnBall.of_hasSum_pow_mul
    (hasSum_dysonTwoInsertionTraceCoeff energy V A B ha hb hc)).hasFPowerSeriesAt

private theorem analyticDysonPartitionFunction_zero_ne_zero [Nonempty Config]
    (energy : Config → ℝ) (β : ℝ) (V : AlgebraicFock Config →ₗ[ℂ] AlgebraicFock Config) :
    analyticDysonPartitionFunction energy β V 0 ≠ 0 := by
  rw [analyticDysonPartitionFunction_zero, ← constantCoeff_dysonTraceSeries energy β V]
  exact constantCoeff_dysonTraceSeries_ne_zero energy β V

/-- A representative of the reciprocal partition function for analytic germs.
Mathlib's analytic functions have an ambient domain. Set the weight to zero
outside the regular set, where it has no interpretation as a normalization.
The neighborhood lemma below excludes that branch throughout the germ. -/
def gibbsGermWeight (Z : ℂ) : ℂ :=
  if _h : Z ≠ 0 then Z⁻¹ else 0

/-- Evaluation on the regular set uses the ordinary reciprocal. -/
theorem gibbsGermWeight_of_ne_zero {Z : ℂ} (h : Z ≠ 0) : gibbsGermWeight Z = Z⁻¹ := by
  rw [gibbsGermWeight, dite_eq_left h]

theorem gibbsGermWeight_eventuallyEq {Z : ℂ → ℂ} {z : ℂ}
    (hZ : ContinuousAt Z z) (hne : Z z ≠ 0) :
    Z⁻¹ =ᶠ[𝓝 z] (fun w => gibbsGermWeight (Z w)) := by
  filter_upwards [hZ.eventually_ne hne] with w hw
  exact (gibbsGermWeight_of_ne_zero hw).symm

theorem analyticAt_gibbsGermWeight {Z : ℂ → ℂ} {z : ℂ}
    (hZ : AnalyticAt ℂ Z z) (hne : Z z ≠ 0) :
    AnalyticAt ℂ (fun w => gibbsGermWeight (Z w)) z :=
  (hZ.inv hne).congr (gibbsGermWeight_eventuallyEq hZ.continuousAt hne)

/-- Near a nonzero partition value, normalization transports the entire Taylor
expansion of the quotient to the Gibbs weight. -/
private theorem hasFPowerSeriesAt_normalizedTrace {f g : ℂ → ℂ} {a b : ℕ → ℂ}
    (hf : HasFPowerSeriesAt f (.ofScalars ℂ a) 0)
    (hg : HasFPowerSeriesAt g (.ofScalars ℂ b) 0) (h0 : g 0 ≠ 0) :
    HasFPowerSeriesAt (f * (fun z => gibbsGermWeight (g z)))
      (.ofScalars ℂ fun n => PowerSeries.coeff n (PowerSeries.mk a * (PowerSeries.mk b)⁻¹)) 0 := by
  exact (PowerSeries.hasFPowerSeriesAt_coeff_iff.mpr
    ⟨hf.analyticAt.mul (hg.analyticAt.inv h0),
      PowerSeries.taylorSeries_mul_inv_of_hasFPowerSeriesAt hf hg h0⟩).congr
    (Filter.EventuallyEq.mul (Filter.EventuallyEq.rfl (f := f))
      (gibbsGermWeight_eventuallyEq hg.analyticAt.continuousAt h0))

/-- At zero coupling the free partition function is strictly nonzero.
Continuity therefore excludes zeros in a neighborhood of the Taylor center. -/
theorem eventually_analyticDysonPartitionFunction_ne_zero [Nonempty Config]
    (energy : Config → ℝ) {β : ℝ} (hβ : 0 ≤ β)
    (V : AlgebraicFock Config →ₗ[ℂ] AlgebraicFock Config) :
    ∀ᶠ z in 𝓝 (0 : ℂ), analyticDysonPartitionFunction energy β V z ≠ 0 :=
  (hasFPowerSeriesAt_analyticDysonPartitionFunction energy hβ V).analyticAt.continuousAt.eventually_ne
    (analyticDysonPartitionFunction_zero_ne_zero energy β V)

/-- Normalized one-insertion trace at zero imaginary time. This is the
thermal expectation of a fixed observable, including a source-variation
contact operator. Complex coupling is allowed for local Taylor expansion. -/
def analyticNormalizedOneInsertionTrace (energy : Config → ℝ)
    (V : AlgebraicFock Config →ₗ[ℂ] AlgebraicFock Config)
    (A : FiniteContinuousOperator Config) (β : ℝ) (lam : ℂ) : ℂ :=
  ContinuousLinearMap.finiteDimensionalOperatorTrace
      (NormedSpace.exp ((-β) • continuousInteractingHamiltonian energy V lam) * A) *
    gibbsGermWeight (analyticDysonPartitionFunction energy β V lam)

/-- Near zero coupling the one-point expectation has the insertion series
divided by the interacting partition series. -/
theorem hasFPowerSeriesAt_analyticNormalizedOneInsertionTrace [Nonempty Config]
    (energy : Config → ℝ)
    (V : AlgebraicFock Config →ₗ[ℂ] AlgebraicFock Config)
    (A : FiniteContinuousOperator Config) {β : ℝ} (hβ : 0 ≤ β) :
    let S := PowerSeries.mk (dysonOneInsertionTraceCoeff energy V A β 0) *
      (dysonTraceSeries energy β V)⁻¹
    HasFPowerSeriesAt (analyticNormalizedOneInsertionTrace energy V A β)
      (.ofScalars ℂ fun n => PowerSeries.coeff n S) 0 := by
  have hF := hasFPowerSeriesAt_analyticDysonPartitionFunction energy hβ V
  have hF0 := analyticDysonPartitionFunction_zero_ne_zero energy β V
  have hA := hasFPowerSeriesAt_dysonOneInsertionTrace energy V A hβ (le_refl 0)
  simp only [neg_zero, zero_smul, NormedSpace.exp_zero, mul_one] at hA
  exact hasFPowerSeriesAt_normalizedTrace hA hF hF0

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
        (NormedSpace.exp ((-(τ - τ')) • H) * B) * NormedSpace.exp ((-τ') • H)) * gibbsGermWeight Z -
    (ContinuousLinearMap.finiteDimensionalOperatorTrace
      (NormedSpace.exp ((-(β - τ)) • H) * A * NormedSpace.exp ((-τ) • H)) * gibbsGermWeight Z) *
    (ContinuousLinearMap.finiteDimensionalOperatorTrace
      (NormedSpace.exp ((-(β - τ')) • H) * B * NormedSpace.exp ((-τ') • H)) * gibbsGermWeight Z)

/-- Near zero coupling the connected thermal trace has the normalized
two-insertion series minus the product of the normalized one-point series.
Nonempty finite configurations guarantee a nonzero free partition function. -/
theorem hasFPowerSeriesAt_analyticConnectedTwoInsertionTrace [Nonempty Config]
    (energy : Config → ℝ)
    (V : AlgebraicFock Config →ₗ[ℂ] AlgebraicFock Config)
    (A B : FiniteContinuousOperator Config) {β τ τ' : ℝ}
    (h0 : 0 ≤ τ') (horder : τ' ≤ τ) (hβ : τ ≤ β) :
    let Z := dysonTraceSeries energy β V
    let S := PowerSeries.mk (dysonTwoInsertionTraceCoeff energy V A B (β - τ) (τ - τ') τ') * Z⁻¹ -
        (PowerSeries.mk (dysonOneInsertionTraceCoeff energy V A (β - τ) τ) * Z⁻¹) *
          (PowerSeries.mk (dysonOneInsertionTraceCoeff energy V B (β - τ') τ') * Z⁻¹)
    HasFPowerSeriesAt (analyticConnectedTwoInsertionTrace energy V A B β τ τ')
      (.ofScalars ℂ fun n => PowerSeries.coeff n S) 0 := by
  have hF := hasFPowerSeriesAt_analyticDysonPartitionFunction energy
    (h0.trans (horder.trans hβ)) V
  have hA := hasFPowerSeriesAt_dysonOneInsertionTrace energy V A
    (sub_nonneg.mpr hβ) (h0.trans horder)
  have hB := hasFPowerSeriesAt_dysonOneInsertionTrace energy V B
    (sub_nonneg.mpr (horder.trans hβ)) h0
  have hAB := hasFPowerSeriesAt_dysonTwoInsertionTrace energy V A B
    (sub_nonneg.mpr hβ) (sub_nonneg.mpr horder) h0
  have hF0 := analyticDysonPartitionFunction_zero_ne_zero energy β V
  obtain ⟨ha, ea⟩ := PowerSeries.hasFPowerSeriesAt_coeff_iff.mp
    (hasFPowerSeriesAt_normalizedTrace hA hF hF0)
  obtain ⟨hb, eb⟩ := PowerSeries.hasFPowerSeriesAt_coeff_iff.mp
    (hasFPowerSeriesAt_normalizedTrace hB hF hF0)
  obtain ⟨hab, eab⟩ := PowerSeries.hasFPowerSeriesAt_coeff_iff.mp
    (hasFPowerSeriesAt_normalizedTrace hAB hF hF0)
  refine PowerSeries.hasFPowerSeriesAt_coeff_iff.mpr
    ⟨hab.sub (ha.mul hb), (PowerSeries.taylorSeries_sub hab (ha.mul hb)).trans ?_⟩
  rw [PowerSeries.taylorSeries_mul ha hb, eab, ea, eb, dysonTraceSeries]

private theorem exists_analyticConnectedTwoInsertionTrace [Nonempty Config]
    (energy : Config → ℝ)
    (V : AlgebraicFock Config →ₗ[ℂ] AlgebraicFock Config)
    (A B : FiniteContinuousOperator Config) {β : ℝ} (hβ : 0 ≤ β) :
    ∃ F : ℂ → C(Set.Icc (0 : ℝ) β, ℂ), AnalyticAt ℂ F 0 ∧
      ∀ z (t : Set.Icc (0 : ℝ) β), F z t = analyticConnectedTwoInsertionTrace energy V A B β t 0 z := by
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
    letI : NormedAlgebra ℚ C(T, Op) := NormedAlgebra.restrictScalars ℚ ℂ _
    letI : NormedAlgebra ℚ Op := NormedAlgebra.restrictScalars ℚ ℂ _
    rw [NormedSpace.map_exp ev hev]
    congr 1
    change s t • H₀ + z • (s t • Vc) = s t • continuousInteractingHamiltonian energy V z
    rw [continuousInteractingHamiltonian, smul_add, smul_comm (s t) z]
  let s : C(T, ℝ) := ⟨fun t => -(β - (t : ℝ)), by fun_prop⟩
  let u : C(T, ℝ) := ⟨fun t => -(t : ℝ), by fun_prop⟩
  let AC := ContinuousMap.const T A
  let BC := ContinuousMap.const T B
  let trace : Op →L[ℂ] ℂ := ContinuousLinearMap.finiteDimensionalOperatorTrace
  let tr := ContinuousLinearMap.compLeftContinuous ℂ T trace
  let FA (z : ℂ) := tr (E s z * AC * E u z)
  let FB := analyticNormalizedOneInsertionTrace energy V B β
  let FAB (z : ℂ) := tr (E s z * AC * (E u z * BC))
  have hPA : AnalyticAt ℂ (fun z => E s z * AC) 0 := (hE s).mul analyticAt_const
  have hQB : AnalyticAt ℂ (fun z => E u z * BC) 0 := (hE u).mul analyticAt_const
  have ha : AnalyticAt ℂ FA 0 := (tr.analyticAt _).comp (hPA.mul (hE u))
  have hb : AnalyticAt ℂ FB 0 :=
    (hasFPowerSeriesAt_analyticNormalizedOneInsertionTrace energy V B hβ).analyticAt
  have hab : AnalyticAt ℂ FAB 0 := (tr.analyticAt _).comp (hPA.mul hQB)
  let Z := analyticDysonPartitionFunction energy β V
  have hz : AnalyticAt ℂ Z 0 :=
    (hasFPowerSeriesAt_analyticDysonPartitionFunction energy hβ V).analyticAt
  have hi := analyticAt_gibbsGermWeight hz (analyticDysonPartitionFunction_zero_ne_zero energy β V)
  let F (z : ℂ) := gibbsGermWeight (Z z) • FAB z - FB z • (gibbsGermWeight (Z z) • FA z)
  have hF : AnalyticAt ℂ F 0 := (hi.smul hab).sub (hb.smul (hi.smul ha))
  refine ⟨F, hF, ?_⟩
  intro z t
  change gibbsGermWeight (Z z) * trace (E s z t * A * (E u z t * B)) -
    FB z * (gibbsGermWeight (Z z) * trace (E s z t * A * E u z t)) = _
  simp only [hEval, s, u, ContinuousMap.coe_mk, analyticNormalizedOneInsertionTrace,
    analyticConnectedTwoInsertionTrace, sub_zero, neg_zero, zero_smul,
    NormedSpace.exp_zero, mul_one, FB, Z, trace]
  ring

/-- At fixed coupling, the trace is continuous in the insertion time.
The weight for the analytic germ is constant in that time. -/
theorem intervalIntegrable_analyticConnectedTwoInsertionTrace
    (energy : Config → ℝ)
    (V : AlgebraicFock Config →ₗ[ℂ] AlgebraicFock Config)
    (A B : FiniteContinuousOperator Config) (β : ℝ)
    (w : ℝ → ℂ) (hw : Continuous w) (z : ℂ) :
    IntervalIntegrable (fun t => w t * analyticConnectedTwoInsertionTrace energy V A B β t 0 z)
      MeasureTheory.volume 0 β := by
  letI : NormedAlgebra ℚ (FiniteContinuousOperator Config) := NormedAlgebra.restrictScalars ℚ ℂ _
  have htr : Continuous (ContinuousLinearMap.finiteDimensionalOperatorTrace :
      FiniteContinuousOperator Config →L[ℂ] ℂ) := ContinuousLinearMap.continuous _
  apply Continuous.intervalIntegrable
  simp only [analyticConnectedTwoInsertionTrace]
  apply hw.mul
  apply Continuous.sub
  · apply Continuous.mul _ continuous_const
    apply htr.comp
    fun_prop
  · apply Continuous.mul _ continuous_const
    apply Continuous.mul _ continuous_const
    apply htr.comp
    fun_prop

/-- Supremum-norm analyticity controls the insertion-time integral at every order. -/
theorem intervalIntegrable_coeff_analyticConnectedTwoInsertionTrace [Nonempty Config]
    (energy : Config → ℝ)
    (V : AlgebraicFock Config →ₗ[ℂ] AlgebraicFock Config)
    (A B : FiniteContinuousOperator Config) {β : ℝ} (hβ : 0 ≤ β)
    (w : ℝ → ℂ) (hw : Continuous w) (n : ℕ) :
    IntervalIntegrable (fun t => w t * PowerSeries.coeff n
      (PowerSeries.taylorSeries (analyticConnectedTwoInsertionTrace energy V A B β t 0)))
      MeasureTheory.volume 0 β := by
  obtain ⟨F, hF, heq⟩ := exists_analyticConnectedTwoInsertionTrace energy V A B hβ
  exact PowerSeries.intervalIntegrable_taylorSeries_coeff hβ w hw
    (fun z t => analyticConnectedTwoInsertionTrace energy V A B β t 0 z) F hF heq n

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
  obtain ⟨F, hF, heq⟩ := exists_analyticConnectedTwoInsertionTrace energy V A B hβ
  have _hi := intervalIntegrable_analyticConnectedTwoInsertionTrace energy V A B β w hw
  have _hc := intervalIntegrable_coeff_analyticConnectedTwoInsertionTrace energy V A B hβ w hw n
  exact PowerSeries.analyticAt_and_coeff_taylorSeries_intervalIntegral hβ w hw
    (fun z t => analyticConnectedTwoInsertionTrace energy V A B β t 0 z) F hF heq n

/-- The same unnormalized free Gibbs weight is used for every insertion sector. -/
private noncomputable def freeWeightedTrace (energy : Config → ℝ) (β : ℝ) :
    FiniteContinuousOperator Config →L[ℂ] ℂ :=
  ContinuousLinearMap.finiteDimensionalOperatorTrace.comp
    (ContinuousLinearMap.mul ℂ (FiniteContinuousOperator Config)
      (continuousDiagonalEvolution energy (-β)))

private theorem continuous_orderedInteractionProduct (energy : Config → ℝ)
    (V : AlgebraicFock Config →ₗ[ℂ] AlgebraicFock Config) {n : ℕ} (l : List (Fin n)) :
    Continuous (fun σ : Fin n → ℝ =>
      (l.map fun i => -continuousInteractionPicture energy V (σ i)).prod) :=
  continuous_list_prod l fun i _ =>
    ((continuous_continuousInteractionPicture energy V).comp (continuous_apply i)).neg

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
  refine (Dyson.orderedSimplexCutIntegral_map_prod _ (continuous_continuousInteractionPicture energy V)
    (freeWeightedTrace energy β) (continuousInteractionPicture energy A c) n k hk c β).trans ?_
  simp only [freeWeightedTrace, ContinuousLinearMap.comp_apply, ContinuousLinearMap.mul_apply',
    continuousInteractionPicture_eq_conj energy A c,
    dysonPropagatorCoeff, finiteContinuousOperator_dysonCoeff_eq_coeff,
    mul_assoc, Dyson.coeff_shift_mul _ _ (continuous_continuousInteractionPicture energy V)
      (continuousDiagonalEvolution_zero energy)
      (continuousDiagonalEvolution_add energy) (continuousInteractionPicture_add energy V)]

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
  refine (Dyson.orderedSimplexTwoCutIntegral_map_prod _ (continuous_continuousInteractionPicture energy V)
    (freeWeightedTrace energy β) (continuousInteractionPicture energy A d)
    (continuousInteractionPicture energy B c) n k m hkm c d β).trans ?_
  simp only [freeWeightedTrace, ContinuousLinearMap.comp_apply, ContinuousLinearMap.mul_apply',
    continuousInteractionPicture_eq_conj energy A d, continuousInteractionPicture_eq_conj energy B c,
    dysonPropagatorCoeff, finiteContinuousOperator_dysonCoeff_eq_coeff,
    mul_assoc, Dyson.coeff_shift_mul _ _ (continuous_continuousInteractionPicture energy V)
      (continuousDiagonalEvolution_zero energy)
      (continuousDiagonalEvolution_add energy) (continuousInteractionPicture_add energy V)]

/-- Agreement with the one-insertion trace away from the cut in the open chamber suffices
to identify the thermal trace coefficient. -/
theorem orderedSimplexIntegral_eq_dysonOneInsertionTraceCoeff
    (energy : Config → ℝ)
    (V A : AlgebraicFock Config →ₗ[ℂ] AlgebraicFock Config)
    (n : ℕ) {c β : ℝ} (hc : 0 ≤ c) (hcβ : c ≤ β)
    (f : (Fin n → ℝ) → ℂ)
    (h : ∀ σ : Fin n → ℝ, StrictAnti σ → (∀ i, σ i ∈ Set.Ioo 0 β \ {c}) →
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
    have hprod := continuous_orderedInteractionProduct energy V (n := n)
    apply intervalIntegral.Continuous.measurableLocallyBounded
    unfold branch
    simp only [List.ofFn_eq_map, ← List.map_drop, ← List.map_take]
    let l := List.finRange n
    exact (freeWeightedTrace energy β).continuous.comp
      (((hprod (l.take k)).mul continuous_const).mul (hprod (l.drop k)))
  rw [intervalIntegral.orderedSimplexIntegral_eq_sum_cut_of_eq n hc hcβ f
    branch (fun k _ => hbranch k) h]
  unfold dysonOneInsertionTraceCoeff
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro k hk
  exact orderedSimplexCutIntegral_interactionPicture_trace energy V A n k
    (Nat.le_of_lt_succ (Finset.mem_range.mp hk)) c β

/-- Agreement with the two-insertion trace away from the cuts in the open chamber suffices
to identify the unnormalized thermal trace coefficient. Each fixed branch is continuous. -/
theorem orderedSimplexIntegral_eq_dysonTwoInsertionTraceCoeff
    (energy : Config → ℝ)
    (V A B : AlgebraicFock Config →ₗ[ℂ] AlgebraicFock Config)
    (n : ℕ) {c d β : ℝ} (hc : 0 ≤ c) (hcd : c ≤ d) (hdβ : d ≤ β)
    (f : (Fin n → ℝ) → ℂ)
    (h : ∀ σ : Fin n → ℝ, StrictAnti σ → (∀ i, σ i ∈ Set.Ioo 0 β \ {c, d}) →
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
  have _hcut := fun σ : Fin n → ℝ => intervalIntegral.orderedSimplexAboveCutCount_antitone hcd σ
  let branch (k m : ℕ) (σ : Fin n → ℝ) :=
    let xs := List.ofFn (fun i => -continuousInteractionPicture energy V (σ i))
    ContinuousLinearMap.finiteDimensionalOperatorTrace
      (continuousDiagonalEvolution energy (-β) *
        ((xs.take k).prod * continuousInteractionPicture energy A d *
          (((xs.drop k).take m).prod * continuousInteractionPicture energy B c *
            (xs.drop (k + m)).prod)))
  have hbranch (k m : ℕ) : intervalIntegral.MeasurableLocallyBounded (branch k m) := by
    have hprod := continuous_orderedInteractionProduct energy V (n := n)
    apply intervalIntegral.Continuous.measurableLocallyBounded
    unfold branch
    simp only [List.ofFn_eq_map, ← List.map_drop, ← List.map_take]
    let l := List.finRange n
    exact (freeWeightedTrace energy β).continuous.comp
      (((hprod (l.take k)).mul continuous_const).mul
        (((hprod ((l.drop k).take m)).mul continuous_const).mul (hprod (l.drop (k + m)))))
  rw [intervalIntegral.orderedSimplexIntegral_eq_sum_twoCut_of_eq n hc hcd hdβ f
    branch (fun k m _ => hbranch k m) h]
  calc
    _ = ∑ k ∈ Finset.range (n + 1), ∑ m ∈ Finset.range (n + 1 - k),
        ContinuousLinearMap.finiteDimensionalOperatorTrace
          (dysonPropagatorCoeff energy V (β - d) k * finiteContinuousOperatorAlgEquiv A *
            (dysonPropagatorCoeff energy V (d - c) m * finiteContinuousOperatorAlgEquiv B *
              dysonPropagatorCoeff energy V c (n - k - m))) := by
      apply Finset.sum_congr rfl
      intro k hk
      rw [show n - k + 1 = n + 1 - k by have := Finset.mem_range.mp hk; omega]
      apply Finset.sum_congr rfl
      intro m hm
      have hk' := Finset.mem_range.mp hk
      have hm' := Finset.mem_range.mp hm
      have hkm : k + m ≤ n := by omega
      exact orderedSimplexTwoCutIntegral_interactionPicture_trace energy V A B n k m hkm c d β
    _ = _ := by
      rw [← Finset.sum_range_diag_flip]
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

/-- Two arbitrary observables in stable time order give the thermal Dyson trace.
Equal times retain A before B. Only the open ordered chamber contributes. -/
theorem orderedGibbsIntegral_eq_dysonTwoInsertionTraceCoeff [Nonempty Config]
    (energy : Config → ℝ) (V A B : Module.End ℂ (AlgebraicFock Config))
    (n : ℕ) (t : Fin 2 → ℝ) {β : ℝ}
    (h0 : 0 ≤ t 1) (ht : t 1 ≤ t 0) (hβ : t 0 ≤ β)
    (f : (Fin n → ℝ) → ℂ) (hf : intervalIntegral.MeasurableLocallyBounded f)
    (h : ∀ σ : Fin n → ℝ, StrictAnti σ →
      let ext : Fin 2 → Module.End ℂ (AlgebraicFock Config) := fun e =>
        if e = 0 then interactionPicture energy A (t 0) else interactionPicture energy B (t 1)
      let vertex := fun i => -interactionPicture energy V (σ i)
      f σ = finiteGibbsExpectation energy β
        (((Combinatorics.stableEventOrder t σ).map (Sum.elim ext vertex)).prod)) :
    (QuantumTheory.eigenbasisPartitionFunction energy β : ℂ) *
        intervalIntegral.orderedSimplexIntegral n β f =
      dysonTwoInsertionTraceCoeff energy V (finiteContinuousOperatorAlgEquiv A)
        (finiteContinuousOperatorAlgEquiv B) (β - t 0) (t 0 - t 1) (t 1) n := by
  rw [← intervalIntegral.orderedSimplexIntegral_smul n β _ f hf]
  apply orderedSimplexIntegral_eq_dysonTwoInsertionTraceCoeff energy V A B n h0 ht hβ
  intro σ hσ _
  let ext : Fin 2 → Module.End ℂ (AlgebraicFock Config) := fun e =>
    if e = 0 then interactionPicture energy A (t 0) else interactionPicture energy B (t 1)
  let vertex := fun i => -interactionPicture energy V (σ i)
  change (QuantumTheory.eigenbasisPartitionFunction energy β : ℂ) * f σ = _
  rw [h σ hσ, eigenbasisPartitionFunction_mul_finiteGibbsExpectation]
  have hcut := intervalIntegral.stableEventOrder_prod_two_eq_cut t ht σ hσ ext vertex
  change ContinuousLinearMap.finiteDimensionalOperatorTrace
    (continuousDiagonalEvolution energy (-β) * finiteContinuousOperatorAlgEquiv
      (((Combinatorics.stableEventOrder t σ).map (Sum.elim ext vertex)).prod)) = _
  rw [hcut]
  simp only [Nat.add_sub_of_le (intervalIntegral.orderedSimplexAboveCutCount_antitone ht σ),
    map_mul, map_list_prod, List.map_take, List.map_drop, List.map_ofFn,
    Function.comp_def, vertex, map_neg, continuousInteractionPicture, ext,
    ite_eq_left (show (0 : Fin 2) = 0 from rfl), ite_eq_right (show (1 : Fin 2) ≠ 0 by decide)]

end
end SecondQuantization.Common
