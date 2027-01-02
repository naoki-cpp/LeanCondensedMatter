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

/-- Each pair gives the propagation interval before its insertion. The last
interval follows all insertions. The list order also fixes ties at zero separation. -/
def dysonInsertionTraceCoeff (energy : Config → ℝ)
    (V : Module.End ℂ (AlgebraicFock Config))
    (xs : List (ℝ × FiniteContinuousOperator Config)) (b : ℝ) (n : ℕ) : ℂ :=
  ContinuousLinearMap.finiteDimensionalOperatorTrace
    (xs.foldr (fun x (tail : ℕ → FiniteContinuousOperator Config) m => ∑ k ∈ Finset.range (m + 1),
      dysonPropagatorCoeff energy V x.1 k * x.2 * tail (m - k))
      (dysonPropagatorCoeff energy V b) n)

/-- Ordered thermal traces with any finite number of insertions have the
Dyson convolution as their Taylor series. Each step preserves absolute convergence. -/
theorem hasFPowerSeriesAt_dysonInsertionTrace (energy : Config → ℝ)
    (V : Module.End ℂ (AlgebraicFock Config))
    (xs : List (ℝ × FiniteContinuousOperator Config)) {b : ℝ}
    (hx : ∀ x ∈ xs, 0 ≤ x.1) (hb : 0 ≤ b) :
    HasFPowerSeriesAt (fun lam => ContinuousLinearMap.finiteDimensionalOperatorTrace
      (xs.foldr (fun x tail =>
        NormedSpace.exp ((-x.1) • continuousInteractingHamiltonian energy V lam) * x.2 * tail)
        (NormedSpace.exp ((-b) • continuousInteractingHamiltonian energy V lam))))
      (.ofScalars ℂ (dysonInsertionTraceCoeff energy V xs b)) 0 := by
  refine (HasFPowerSeriesOnBall.of_hasSum_pow_mul fun lam => ?_).hasFPowerSeriesAt
  let H := continuousInteractingHamiltonian energy V lam
  let C (ys : List (ℝ × FiniteContinuousOperator Config)) :=
    ys.foldr (fun x (tail : ℕ → FiniteContinuousOperator Config) m => ∑ k ∈ Finset.range (m + 1),
      dysonPropagatorCoeff energy V x.1 k * x.2 * tail (m - k))
      (dysonPropagatorCoeff energy V b)
  have h : HasSum (fun n => lam ^ n • C xs n)
      (xs.foldr (fun x tail => NormedSpace.exp ((-x.1) • H) * x.2 * tail)
        (NormedSpace.exp ((-b) • H))) ∧ Summable (fun n => ‖lam ^ n • C xs n‖) := by
    induction xs with
    | nil => exact hasSum_dysonPropagatorCoeff energy V hb lam
    | cons x ys ih =>
      let M := ContinuousLinearMap.mul ℂ (FiniteContinuousOperator Config)
      exact hasSum_pow_smul_cauchy lam (M.comp (M.flip x.2))
        (hasSum_dysonPropagatorCoeff energy V (hx x (by simp)) lam)
        (ih fun y hy => hx y (List.mem_cons_of_mem _ hy))
  exact h.1.map_weighted ContinuousLinearMap.finiteDimensionalOperatorTrace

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
    let S := PowerSeries.mk (dysonInsertionTraceCoeff energy V [(β, A)] 0) *
      (dysonTraceSeries energy β V)⁻¹
    HasFPowerSeriesAt (analyticNormalizedOneInsertionTrace energy V A β)
      (.ofScalars ℂ fun n => PowerSeries.coeff n S) 0 := by
  have hF := hasFPowerSeriesAt_analyticDysonPartitionFunction energy hβ V
  have hF0 := analyticDysonPartitionFunction_zero_ne_zero energy β V
  have hA := hasFPowerSeriesAt_dysonInsertionTrace energy V [(β, A)] (by simpa using hβ) (le_refl 0)
  simp only [List.foldr_cons, List.foldr_nil, neg_zero, zero_smul, NormedSpace.exp_zero, mul_one] at hA
  exact hasFPowerSeriesAt_normalizedTrace hA hF hF0

/-- Two ordered insertions at times τ and zero, normalized by the interacting
partition function. At a tie the first operator remains on the left. -/
def analyticNormalizedTwoInsertionTrace (energy : Config → ℝ)
    (V : Module.End ℂ (AlgebraicFock Config))
    (A B : FiniteContinuousOperator Config) (β τ : ℝ) (lam : ℂ) : ℂ :=
  let H := continuousInteractingHamiltonian energy V lam
  ContinuousLinearMap.finiteDimensionalOperatorTrace
    (NormedSpace.exp ((-(β - τ)) • H) * A * (NormedSpace.exp ((-τ) • H) * B)) *
      gibbsGermWeight (analyticDysonPartitionFunction energy β V lam)

/-- The two-field moment has the ordered insertion series divided by the
partition series. This also applies to fields that change particle number. -/
theorem hasFPowerSeriesAt_analyticNormalizedTwoInsertionTrace [Nonempty Config]
    (energy : Config → ℝ) (V : Module.End ℂ (AlgebraicFock Config))
    (A B : FiniteContinuousOperator Config) {β τ : ℝ} (h0 : 0 ≤ τ) (hβ : τ ≤ β) :
    let S := PowerSeries.mk (dysonInsertionTraceCoeff energy V [(β - τ, A), (τ, B)] 0) *
      (dysonTraceSeries energy β V)⁻¹
    HasFPowerSeriesAt (analyticNormalizedTwoInsertionTrace energy V A B β τ)
      (.ofScalars ℂ fun n => PowerSeries.coeff n S) 0 := by
  have hAB := hasFPowerSeriesAt_dysonInsertionTrace energy V [(β - τ, A), (τ, B)]
    (by
      rw [List.forall_mem_cons, List.forall_mem_cons]
      exact ⟨sub_nonneg.mpr hβ, h0, by simp⟩) (le_refl 0)
  simp only [List.foldr_cons, List.foldr_nil, neg_zero, zero_smul, NormedSpace.exp_zero, mul_one] at hAB
  exact hasFPowerSeriesAt_normalizedTrace hAB
    (hasFPowerSeriesAt_analyticDysonPartitionFunction energy (h0.trans hβ) V)
    (analyticDysonPartitionFunction_zero_ne_zero energy β V)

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
    let S := PowerSeries.mk (dysonInsertionTraceCoeff energy V [(β - τ, A), (τ - τ', B)] τ') * Z⁻¹ -
        (PowerSeries.mk (dysonInsertionTraceCoeff energy V [(β - τ, A)] τ) * Z⁻¹) *
          (PowerSeries.mk (dysonInsertionTraceCoeff energy V [(β - τ', B)] τ') * Z⁻¹)
    HasFPowerSeriesAt (analyticConnectedTwoInsertionTrace energy V A B β τ τ')
      (.ofScalars ℂ fun n => PowerSeries.coeff n S) 0 := by
  have hF := hasFPowerSeriesAt_analyticDysonPartitionFunction energy
    (h0.trans (horder.trans hβ)) V
  have hA := hasFPowerSeriesAt_dysonInsertionTrace energy V [(β - τ, A)]
    (by simpa using sub_nonneg.mpr hβ) (h0.trans horder)
  have hB := hasFPowerSeriesAt_dysonInsertionTrace energy V [(β - τ', B)]
    (by simpa using sub_nonneg.mpr (horder.trans hβ)) h0
  have hAB := hasFPowerSeriesAt_dysonInsertionTrace energy V [(β - τ, A), (τ - τ', B)]
    (by
      rw [List.forall_mem_cons, List.forall_mem_cons]
      exact ⟨sub_nonneg.mpr hβ, sub_nonneg.mpr horder, by simp⟩) h0
  simp only [List.foldr_cons, List.foldr_nil, ← mul_assoc _ (_ * B) _] at hAB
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

private theorem exists_analyticTwoInsertionTraces [Nonempty Config]
    (energy : Config → ℝ)
    (V : AlgebraicFock Config →ₗ[ℂ] AlgebraicFock Config)
    (A B : FiniteContinuousOperator Config) {β : ℝ} (hβ : 0 ≤ β) :
    (∃ F : ℂ → C(Set.Icc (0 : ℝ) β, ℂ), AnalyticAt ℂ F 0 ∧
      ∀ z (t : Set.Icc (0 : ℝ) β), F z t = analyticNormalizedTwoInsertionTrace energy V A B β t z) ∧
    (∃ F : ℂ → C(Set.Icc (0 : ℝ) β, ℂ), AnalyticAt ℂ F 0 ∧
      ∀ z (t : Set.Icc (0 : ℝ) β), F z t = analyticConnectedTwoInsertionTrace energy V A B β t 0 z) := by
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
  refine ⟨⟨fun z => gibbsGermWeight (Z z) • FAB z, hi.smul hab, ?_⟩, F, hF, ?_⟩
  · intro z t
    change gibbsGermWeight (Z z) * trace (E s z t * A * (E u z t * B)) = _
    rw [hEval, hEval, mul_comm]
    rfl
  intro z t
  change gibbsGermWeight (Z z) * trace (E s z t * A * (E u z t * B)) -
    FB z * (gibbsGermWeight (Z z) * trace (E s z t * A * E u z t)) = _
  simp only [hEval, s, u, ContinuousMap.coe_mk, analyticNormalizedOneInsertionTrace,
    analyticConnectedTwoInsertionTrace, sub_zero, neg_zero, zero_smul,
    NormedSpace.exp_zero, mul_one, FB, Z, trace]
  ring

/-- At fixed coupling the ordered trace is continuous up to both endpoints. -/
theorem intervalIntegrable_analyticNormalizedTwoInsertionTrace (energy : Config → ℝ)
    (V : Module.End ℂ (AlgebraicFock Config)) (A B : FiniteContinuousOperator Config) (β : ℝ)
    (w : ℝ → ℂ) (hw : Continuous w) (z : ℂ) :
    IntervalIntegrable (fun t => w t * analyticNormalizedTwoInsertionTrace energy V A B β t z)
      MeasureTheory.volume 0 β := by
  letI : NormedAlgebra ℚ (FiniteContinuousOperator Config) := NormedAlgebra.restrictScalars ℚ ℂ _
  have htr : Continuous (ContinuousLinearMap.finiteDimensionalOperatorTrace :
      FiniteContinuousOperator Config →L[ℂ] ℂ) := ContinuousLinearMap.continuous _
  apply Continuous.intervalIntegrable
  unfold analyticNormalizedTwoInsertionTrace
  apply hw.mul
  apply Continuous.mul _ continuous_const
  apply htr.comp
  fun_prop

/-- Uniform analyticity on the thermal interval allows a continuous time
weight, including an antiperiodic Fourier phase, at every coupling order. -/
theorem analyticAt_and_coeff_taylorSeries_integral_analyticNormalizedTwoInsertionTrace
    [Nonempty Config] (energy : Config → ℝ) (V : Module.End ℂ (AlgebraicFock Config))
    (A B : FiniteContinuousOperator Config) {β : ℝ} (hβ : 0 ≤ β)
    (w : ℝ → ℂ) (hw : Continuous w) (n : ℕ) :
    let F := fun z t => analyticNormalizedTwoInsertionTrace energy V A B β t z
    IntervalIntegrable (fun t => w t * PowerSeries.coeff n (PowerSeries.taylorSeries (fun z => F z t)))
      MeasureTheory.volume 0 β ∧
    AnalyticAt ℂ (fun z => ∫ t in (0 : ℝ)..β, w t * F z t) 0 ∧
    PowerSeries.coeff n (PowerSeries.taylorSeries (fun z => ∫ t in (0 : ℝ)..β, w t * F z t)) =
      ∫ t in (0 : ℝ)..β, w t * PowerSeries.coeff n (PowerSeries.taylorSeries (fun z => F z t)) := by
  intro F
  obtain ⟨G, hG, heq⟩ := (exists_analyticTwoInsertionTraces energy V A B hβ).1
  have _hf := intervalIntegrable_analyticNormalizedTwoInsertionTrace energy V A B β w hw
  have hc := PowerSeries.intervalIntegrable_taylorSeries_coeff hβ w hw F G hG heq n
  exact ⟨hc,
    PowerSeries.analyticAt_and_coeff_taylorSeries_intervalIntegral hβ w hw F G hG heq n⟩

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
  obtain ⟨F, hF, heq⟩ := (exists_analyticTwoInsertionTraces energy V A B hβ).2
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
  obtain ⟨F, hF, heq⟩ := (exists_analyticTwoInsertionTraces energy V A B hβ).2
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

open intervalIntegral (countAbove countAbove_ofFn countAbove_drop)

/-- Time-ordered signed interaction product on decreasing vertex times.
Each pair specifies the interval before an insertion and its operator.
The final interval has length `b`. Tied insertions retain list order. -/
def dysonOrderedProduct (energy : Config → ℝ) (V : Module.End ℂ (AlgebraicFock Config))
    (b : ℝ) : List (ℝ × FiniteContinuousOperator Config) → List ℝ → FiniteContinuousOperator Config
  | [], ts => (ts.map fun t => -continuousInteractionPicture energy V t).prod
  | x :: xs, ts =>
    let c := (xs.map Prod.fst).sum + b
    let k := countAbove c ts
    ((ts.take k).map fun t => -continuousInteractionPicture energy V t).prod *
      (continuousDiagonalEvolution energy c * (x.2 * continuousDiagonalEvolution energy (-c))) *
      dysonOrderedProduct energy V b xs (ts.drop k)

private theorem measurable_orderedProduct (energy : Config → ℝ)
    (V : Module.End ℂ (AlgebraicFock Config)) (b : ℝ)
    (xs : List (ℝ × FiniteContinuousOperator Config)) {n : ℕ}
    (L : FiniteContinuousOperator Config →L[ℂ] ℂ)
    (F : (Fin n → ℝ) → FiniteContinuousOperator Config) (hF : Continuous F)
    (l : List (Fin n)) :
    intervalIntegral.MeasurableLocallyBounded (fun σ =>
      L (F σ * dysonOrderedProduct energy V b xs (l.map σ))) := by
  induction xs generalizing F l with
  | nil =>
    simp only [dysonOrderedProduct, List.map_map, Function.comp_def]
    exact intervalIntegral.Continuous.measurableLocallyBounded
      (L.continuous.comp (hF.mul (continuous_orderedInteractionProduct energy V l)))
  | cons x xs ih =>
    let c := (xs.map Prod.fst).sum + b
    let B := continuousDiagonalEvolution energy c * (x.2 * continuousDiagonalEvolution energy (-c))
    let K (σ : Fin n → ℝ) := countAbove c (l.map σ)
    have hm : Measurable K ∧ ∀ σ, K σ ≤ l.length := by
      unfold K countAbove
      clear ih
      induction l with
      | nil => simp [measurable_const]
      | cons i l hl =>
        simp only [List.map_cons, List.foldr_cons, List.length_cons]
        refine ⟨Measurable.add (Measurable.ite
          (measurableSet_lt measurable_const (continuous_apply i).measurable)
          measurable_const measurable_const) hl.1, ?_⟩
        intro σ
        have := hl.2 σ
        split <;> omega
    let G (k : ℕ) (σ : Fin n → ℝ) := F σ *
      ((l.take k).map fun i => -continuousInteractionPicture energy V (σ i)).prod * B
    let sector (k : ℕ) (σ : Fin n → ℝ) := if K σ = k then
      L (G k σ * dysonOrderedProduct energy V b xs ((l.drop k).map σ)) else 0
    have hs (k : ℕ) (_ : k ∈ Finset.range (l.length + 1)) :
        intervalIntegral.MeasurableLocallyBounded (sector k) :=
      intervalIntegral.measurableLocallyBounded_mask
        (ih (G k) ((hF.mul (continuous_orderedInteractionProduct energy V (l.take k))).mul_const B)
          (l.drop k)) (p := fun σ => K σ = k) (hm.1 (measurableSet_singleton k))
    convert intervalIntegral.MeasurableLocallyBounded.finsetSum _ sector hs using 1
    funext σ
    have hk := Finset.mem_range.mpr (Nat.lt_succ_of_le (hm.2 σ))
    simp only [sector, Finset.sum_ite_eq, hk, ite_true]
    simp only [dysonOrderedProduct, G, B, K, c,
      ← List.map_take, ← List.map_drop, List.map_map, Function.comp_def, mul_assoc]

private theorem integral_orderedProduct (energy : Config → ℝ)
    (V : Module.End ℂ (AlgebraicFock Config)) (b : ℝ) (hb : 0 ≤ b)
    (xs : List (ℝ × FiniteContinuousOperator Config)) (hx : ∀ x ∈ xs, 0 ≤ x.1)
    (n : ℕ) (L : FiniteContinuousOperator Config →L[ℂ] ℂ) :
    let β := (xs.map Prod.fst).sum + b
    intervalIntegral.orderedSimplexIntegral n β (fun σ =>
      L (continuousDiagonalEvolution energy (-β) * dysonOrderedProduct energy V b xs (List.ofFn σ))) =
      L (xs.foldr (fun x (tail : ℕ → FiniteContinuousOperator Config) m =>
        ∑ k ∈ Finset.range (m + 1), dysonPropagatorCoeff energy V x.1 k * x.2 * tail (m - k))
        (dysonPropagatorCoeff energy V b) n) := by
  induction xs generalizing n L with
  | nil =>
    let M := L.comp (ContinuousLinearMap.mul ℂ _ (continuousDiagonalEvolution energy (-b)))
    simpa only [List.map_nil, List.sum_nil, zero_add, List.foldr_nil, dysonOrderedProduct,
      List.map_ofFn, Function.comp_def, M, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.mul_apply', dysonPropagatorCoeff, finiteContinuousOperator_dysonCoeff_eq_coeff]
      using Dyson.orderedSimplexIntegral_map_prod _ (continuous_continuousInteractionPicture energy V) M n b
  | cons x xs ih =>
    let c := (xs.map Prod.fst).sum + b
    let β := x.1 + c
    let U := continuousDiagonalEvolution energy
    let W := continuousInteractionPicture energy V
    let B := U c * (x.2 * U (-c))
    let M := L.comp (ContinuousLinearMap.mul ℂ _ (U (-β)))
    let D := xs.foldr (fun y (tail : ℕ → FiniteContinuousOperator Config) m =>
      ∑ k ∈ Finset.range (m + 1), dysonPropagatorCoeff energy V y.1 k * y.2 * tail (m - k))
        (dysonPropagatorCoeff energy V b)
    have ht : ∀ y ∈ xs, 0 ≤ y.1 := fun y hy => hx y (List.mem_cons_of_mem _ hy)
    have hc : 0 ≤ c := add_nonneg (List.sum_nonneg (by
      intro a ha
      obtain ⟨y, hy, rfl⟩ := List.mem_map.mp ha
      exact ht y hy)) hb
    have hβ : c ≤ β := le_add_of_nonneg_left (hx x (by simp))
    let branch (k : ℕ) (σ : Fin n → ℝ) :=
      M (((List.ofFn (fun i => -W (σ i))).take k).prod *
        (B * dysonOrderedProduct energy V b xs ((List.ofFn σ).drop k)))
    have hbranch (k : ℕ) (_ : k ≤ n) : intervalIntegral.MeasurableLocallyBounded (branch k) := by
      have hprod := continuous_orderedInteractionProduct energy V ((List.finRange n).take k)
      simpa only [branch, W, List.ofFn_eq_map, ← List.map_drop, ← List.map_take, mul_assoc] using
        measurable_orderedProduct energy V b xs M _ (hprod.mul_const B) ((List.finRange n).drop k)
    simp only [List.map_cons, List.sum_cons, List.foldr_cons]
    rw [add_assoc, map_sum]
    refine (intervalIntegral.orderedSimplexIntegral_eq_sum_cut_of_eq n hc hβ _ branch hbranch ?_).trans ?_
    · intro σ _ _
      simp only [branch, dysonOrderedProduct, countAbove_ofFn, List.map_ofFn, Function.comp_def,
        List.map_take, M, ContinuousLinearMap.comp_apply, ContinuousLinearMap.mul_apply',
        B, U, W, β, c, mul_assoc]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hk' := Nat.le_of_lt_succ (Finset.mem_range.mp hk)
    let P := fun (_ : List (FiniteContinuousOperator Config)) ts =>
      B * dysonOrderedProduct energy V b xs ts
    have h (F : FiniteContinuousOperator Config →L[ℂ] ℂ) :
        intervalIntegral.orderedSimplexIntegral (n - k) c
          (fun σ => F (B * dysonOrderedProduct energy V b xs (List.ofFn σ))) =
        F (U c * (x.2 * D (n - k))) := by
      simpa only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.mul_apply', B, mul_assoc,
        U, D, c] using ih ht (n - k) (F.comp (ContinuousLinearMap.mul ℂ _ (U c * x.2)))
    refine (Dyson.orderedSimplexBlockIntegral_map_prod _ (continuous_continuousInteractionPicture energy V)
      M n k hk' c β (fun r => intervalIntegral.orderedSimplexIntegral r c)
      P (U c * (x.2 * D (n - k))) h).trans ?_
    have he : β - c = x.1 := add_sub_cancel_right _ _
    simp only [M, ContinuousLinearMap.comp_apply, ContinuousLinearMap.mul_apply', U,
      Dyson.coeff_shift_mul _ _ (continuous_continuousInteractionPicture energy V)
        (continuousDiagonalEvolution_zero energy) (continuousDiagonalEvolution_add energy)
        (continuousInteractionPicture_add energy V), he, dysonPropagatorCoeff,
      finiteContinuousOperator_dysonCoeff_eq_coeff, mul_assoc, D]

/-- The ordered interaction-picture integral gives the unnormalized thermal
trace coefficient for every finite insertion list and perturbation order. -/
theorem orderedSimplexIntegral_eq_dysonInsertionTraceCoeff (energy : Config → ℝ)
    (V : Module.End ℂ (AlgebraicFock Config)) (xs : List (ℝ × FiniteContinuousOperator Config))
    {b : ℝ} (hb : 0 ≤ b) (hx : ∀ x ∈ xs, 0 ≤ x.1) (n : ℕ) :
    let β := (xs.map Prod.fst).sum + b
    intervalIntegral.orderedSimplexIntegral n β (fun σ =>
      ContinuousLinearMap.finiteDimensionalOperatorTrace
        (continuousDiagonalEvolution energy (-β) * dysonOrderedProduct energy V b xs (List.ofFn σ))) =
      dysonInsertionTraceCoeff energy V xs b n :=
  integral_orderedProduct energy V b hb xs hx n ContinuousLinearMap.finiteDimensionalOperatorTrace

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

private theorem integral_of_orderedProduct (energy : Config → ℝ)
    (V : Module.End ℂ (AlgebraicFock Config)) (xs : List (ℝ × FiniteContinuousOperator Config))
    {b β : ℝ} (hb : 0 ≤ b) (hx : ∀ x ∈ xs, 0 ≤ x.1) (he : (xs.map Prod.fst).sum + b = β)
    (n : ℕ) (f : (Fin n → ℝ) → ℂ) {s : Set ℝ} (hs : MeasureTheory.volume s = 0)
    (h : ∀ σ : Fin n → ℝ, StrictAnti σ → (∀ i, σ i ∈ Set.Ioo 0 β \ s) →
      f σ = ContinuousLinearMap.finiteDimensionalOperatorTrace
        (continuousDiagonalEvolution energy (-β) * dysonOrderedProduct energy V b xs (List.ofFn σ))) :
    intervalIntegral.orderedSimplexIntegral n β f = dysonInsertionTraceCoeff energy V xs b n := by
  have hβ : 0 ≤ β := he ▸ add_nonneg (List.sum_nonneg (by
    intro a ha
    obtain ⟨x, hx', rfl⟩ := List.mem_map.mp ha
    exact hx x hx')) hb
  have heq := orderedSimplexIntegral_eq_dysonInsertionTraceCoeff energy V xs hb hx n
  dsimp only at heq
  rw [he] at heq
  refine (intervalIntegral.orderedSimplexIntegral_congr_of_strictAnti hs n β hβ _ _ ?_ h).trans heq
  simpa only [List.ofFn_eq_map] using measurable_orderedProduct energy V b xs
    ContinuousLinearMap.finiteDimensionalOperatorTrace (fun _ : Fin n → ℝ =>
      continuousDiagonalEvolution energy (-β)) continuous_const (List.finRange n)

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
      dysonInsertionTraceCoeff energy V
        [(β - c, finiteContinuousOperatorAlgEquiv A)] c n := by
  refine integral_of_orderedProduct energy V [(β - c, finiteContinuousOperatorAlgEquiv A)] hc
    (by simpa using sub_nonneg.mpr hcβ)
    (by simp) n f (s := {c}) (by simp) ?_
  intro σ ha hσ
  simpa only [dysonOrderedProduct, List.map_nil, List.sum_nil, zero_add, countAbove_ofFn,
    List.map_take, List.map_drop, List.map_ofFn, Function.comp_def,
    continuousInteractionPicture_eq_conj energy A c] using h σ ha hσ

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
      dysonInsertionTraceCoeff energy V
        [(β - d, finiteContinuousOperatorAlgEquiv A),
          (d - c, finiteContinuousOperatorAlgEquiv B)] c n := by
  refine integral_of_orderedProduct energy V
    [(β - d, finiteContinuousOperatorAlgEquiv A), (d - c, finiteContinuousOperatorAlgEquiv B)]
    hc ?_ (by simp) n f (s := {c, d})
    (Set.Countable.measure_zero (by simp) _) ?_
  · rw [List.forall_mem_cons, List.forall_mem_cons]
    exact ⟨sub_nonneg.mpr hdβ, sub_nonneg.mpr hcd, by simp⟩
  intro σ ha hσ
  have hk := intervalIntegral.orderedSimplexAboveCutCount_antitone hcd σ
  simpa only [dysonOrderedProduct, List.map_nil, List.map_cons, List.sum_nil, List.sum_cons,
    zero_add, add_zero, sub_add_cancel, countAbove_ofFn, countAbove_drop c σ ha _ hk,
    List.map_take, List.map_drop, List.map_ofFn, Function.comp_def, List.drop_drop,
    continuousInteractionPicture_eq_conj energy A d, continuousInteractionPicture_eq_conj energy B c]
    using h σ ha hσ

/-- Convert ordered insertion times to successive propagation lengths and
the last interval down to zero. The operator slots retain their given order. -/
def dysonInsertionIntervals {m : ℕ} (t : Fin m → ℝ)
    (A : Fin m → Module.End ℂ (AlgebraicFock Config)) :
    ℝ → List (Fin m) → List (ℝ × FiniteContinuousOperator Config) × ℝ
  | β, [] => ([], β)
  | β, e :: es =>
    let rest := dysonInsertionIntervals t A (t e) es
    ((β - t e, finiteContinuousOperatorAlgEquiv (A e)) :: rest.1, rest.2)

private theorem orderedInsertionData {m : ℕ} (energy : Config → ℝ)
    (V : Module.End ℂ (AlgebraicFock Config)) (t : Fin m → ℝ) (ht : Antitone t)
    (A : Fin m → Module.End ℂ (AlgebraicFock Config))
    (es : List (Fin m)) (he : es.Pairwise (· ≤ ·)) (β : ℝ) (hβ : 0 ≤ β)
    (hb : ∀ e ∈ es, t e ∈ Set.Icc 0 β) :
    let q := dysonInsertionIntervals t A β es
    0 ≤ q.2 ∧ (∀ x ∈ q.1, 0 ≤ x.1) ∧ (q.1.map Prod.fst).sum + q.2 = β ∧
    ∀ {n : ℕ} (σ : Fin n → ℝ), Antitone σ → ∀ vs : List (Fin n), vs.Pairwise (· ≤ ·) →
      finiteContinuousOperatorAlgEquiv (((intervalIntegral.insertEvents t σ es vs).map
        (Sum.elim (fun e => interactionPicture energy (A e) (t e))
          (fun i => -interactionPicture energy V (σ i)))).prod) =
        dysonOrderedProduct energy V q.2 q.1 (vs.map σ) := by
  induction es generalizing β with
  | nil =>
    simp [dysonInsertionIntervals, hβ, intervalIntegral.insertEvents, dysonOrderedProduct,
      List.map_map, Function.comp_def, map_list_prod, continuousInteractionPicture]
  | cons e es ih =>
    obtain ⟨hle, hs⟩ := List.pairwise_cons.mp he
    obtain ⟨h0, hu⟩ := hb e (by simp)
    obtain ⟨hb', hx, hsum, hp⟩ := ih hs (t e) h0
      (fun i hi => ⟨(hb i (List.mem_cons_of_mem _ hi)).1, ht (hle i hi)⟩)
    simp only [dysonInsertionIntervals, List.forall_mem_cons, List.map_cons, List.sum_cons]
    refine ⟨hb', ⟨sub_nonneg.mpr hu, hx⟩, by rw [add_assoc, hsum, sub_add_cancel], ?_⟩
    intro n σ hσ vs hv
    let k := countAbove (t e) (vs.map σ)
    have htail := hp σ hσ (vs.drop k) (hv.sublist (List.drop_sublist _ _))
    rw [intervalIntegral.insertEvents_cons t σ ht hσ e es hle vs hv]
    simp only [List.map_append, List.map_cons, List.prod_append, List.prod_cons, map_mul,
      Sum.elim_inl, dysonOrderedProduct, hsum, ← List.map_take, ← List.map_drop, ← mul_assoc]
    rw [htail]
    simp only [map_list_prod, List.map_map, Function.comp_def, Sum.elim_inr, map_neg,
      ← continuousInteractionPicture_eq_conj, continuousInteractionPicture, k, mul_assoc]

/-- Stable ordering of arbitrarily many external operators gives the same
unnormalized coefficient as the ordered thermal trace. The input times are
weakly decreasing. Equal-time slots stay in index order before tied vertices. -/
theorem orderedGibbsIntegral_eq_dysonInsertionTraceCoeff [Nonempty Config] {m n : ℕ}
    (energy : Config → ℝ) (V : Module.End ℂ (AlgebraicFock Config))
    (t : Fin m → ℝ) (A : Fin m → Module.End ℂ (AlgebraicFock Config))
    {β : ℝ} (hβ : 0 ≤ β) (ht : Antitone t) (hb : ∀ e, t e ∈ Set.Icc 0 β)
    (f : (Fin n → ℝ) → ℂ) (hf : intervalIntegral.MeasurableLocallyBounded f)
    (h : ∀ σ : Fin n → ℝ, StrictAnti σ → f σ = finiteGibbsExpectation energy β
      (((Combinatorics.stableEventOrder t σ).map (Sum.elim
        (fun e => interactionPicture energy (A e) (t e))
        (fun i => -interactionPicture energy V (σ i)))).prod)) :
    let q := dysonInsertionIntervals t A β (List.ofFn id)
    (QuantumTheory.eigenbasisPartitionFunction energy β : ℂ) *
      intervalIntegral.orderedSimplexIntegral n β f =
      dysonInsertionTraceCoeff energy V q.1 q.2 n := by
  have data := orderedInsertionData energy V t ht A
    (List.ofFn id) (List.pairwise_ofFn.mpr fun _ _ hij => hij.le) β hβ (fun i _ => hb i)
  dsimp only
  rw [← intervalIntegral.orderedSimplexIntegral_smul n β _ f hf]
  refine integral_of_orderedProduct energy V _ data.1 data.2.1 data.2.2.1 n _ (s := ∅) (by simp) ?_
  intro σ hσ _
  rw [h σ hσ, eigenbasisPartitionFunction_mul_finiteGibbsExpectation]
  have hp := data.2.2.2 σ hσ.antitone
    (List.ofFn id) (List.pairwise_ofFn.mpr fun _ _ hij => hij.le)
  rw [Combinatorics.stableEventOrder_of_antitone t σ hσ.antitone]
  simp only [intervalIntegral.insertEvents, List.map_ofFn, Function.comp_def, id_eq] at hp
  rw [hp]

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
      dysonInsertionTraceCoeff energy V
        [(β - t 0, finiteContinuousOperatorAlgEquiv A),
          (t 0 - t 1, finiteContinuousOperatorAlgEquiv B)] (t 1) n := by
  let O := fun e : Fin 2 => if e = 0 then A else B
  have ha : Antitone t := Fin.antitone_iff_succ_le.mpr fun i => by
    rw [Subsingleton.elim i 0]
    exact ht
  have hb (e : Fin 2) : t e ∈ Set.Icc 0 β :=
    ⟨h0.trans (ha (show e ≤ 1 by omega)), (ha (Fin.zero_le e)).trans hβ⟩
  have he : (fun e => interactionPicture energy (O e) (t e)) =
      fun e : Fin 2 => if e = 0 then interactionPicture energy A (t 0)
        else interactionPicture energy B (t 1) := by
    funext e
    rcases (show e = 0 ∨ e = 1 by omega) with rfl | rfl <;> simp [O]
  refine orderedGibbsIntegral_eq_dysonInsertionTraceCoeff energy V t O
    (h0.trans (ht.trans hβ)) ha hb f hf ?_
  intro σ hσ
  rw [he]
  exact h σ hσ

end
end SecondQuantization.Common
