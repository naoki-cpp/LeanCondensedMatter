import LeanCondensedMatter.SecondQuantization.Fermionic.Diagrammatics.BilinearObservable
import LeanCondensedMatter.SecondQuantization.Common.ImaginaryTime.ExternalInsertionImaginaryTimeOrder
import LeanCondensedMatter.SecondQuantization.Common.Thermal.FiniteGibbsCoordinate
import LeanCondensedMatter.SecondQuantization.Common.Perturbation.AnalyticDysonInsertion
import LeanCondensedMatter.Math.Analysis.PowerSeries.AnalyticTaylor
import LeanCondensedMatter.Math.LinearAlgebra.FiniteAverage
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

set_option linter.style.header false

/-!
# Thermal trace coefficients of the observable Dyson series

The two-insertion coefficients agree with the unnormalized interacting trace
Taylor coefficients after multiplication by the free partition function.
The constant coefficient of the normalized connected series is the free grand-canonical Gibbs connected
correlation of the two observable insertions in stable imaginary-time order.
At equal times the first observable precedes the second, rather than using a
half-symmetrized product. The disconnected subtraction uses the same Gibbs
state as the two-observable expectation. The connected diagram series gives
the Taylor coefficients at zero coupling of the analytic connected thermal
trace. No global convergence or analytic continuation is assumed.
-/

namespace SecondQuantization.Fermionic

open scoped BigOperators

noncomputable section

variable {Mode : Type*} [LinearOrder Mode] [Fintype Mode]

private theorem interactionPicture_bilinearObservableInsertion_zero
    (ε : Mode → ℝ) (τ : ℝ) (kernel : Mode → Mode → ℂ) :
    Common.interactionPicture (fermionEnergy ε) (bilinearObservableInsertion ε 0 kernel) τ =
      bilinearObservableInsertion ε τ kernel := by
  change Common.heisenbergEvolve (fermionEnergy ε) τ (bilinearObservableInsertion ε 0 kernel) = _
  have hzero (X : OccupationFock Mode →ₗ[ℂ] OccupationFock Mode) :
      Common.heisenbergEvolve (fermionEnergy ε) 0 X = X :=
    Common.interactionPicture_zero (fermionEnergy ε) X
  simp only [bilinearObservableInsertion, externalFieldOperator_creation,
    externalFieldOperator_annihilation, imaginaryTimeEvolve, hzero, map_sum, map_smul, map_mul]

/-- At every order the free-partition-weighted composite Dyson coefficient
is the Taylor coefficient of the actual unnormalized two-insertion thermal
trace. The free energy includes the chemical potential, and both insertions
are number neutral. The ordering is stable, including coincident times. -/
theorem bilinearObservableDysonCoefficient_mul_partition_eq_trace
    (ε : Mode → ℝ) (β μ τ τ' : ℝ) (h0 : 0 ≤ τ') (horder : τ' ≤ τ) (hβ : τ ≤ β)
    (g : Common.QuarticVertexLabel Mode → ℂ) (leftKernel rightKernel : Mode → Mode → ℂ) (n : ℕ) :
    (QuantumTheory.eigenbasisPartitionFunction (fermionEnergy (fun i => ε i - μ)) β : ℂ) *
      bilinearObservableDysonCoefficient ε β μ τ τ' g leftKernel rightKernel n =
      Common.dysonTwoInsertionTraceCoeff (fermionEnergy (fun i => ε i - μ))
        (Common.fieldInteractionOn Finset.univ create annihilate Common.quarticLocalLeg g)
        (Common.finiteContinuousOperatorAlgEquiv (bilinearObservableInsertion ε 0 leftKernel))
        (Common.finiteContinuousOperatorAlgEquiv (bilinearObservableInsertion ε 0 rightKernel))
        (β - τ) (τ - τ') τ' n := by
  classical
  let δ : Mode → ℝ := fun i => ε i - μ
  let energy := fermionEnergy δ
  let V := Common.fieldInteractionOn Finset.univ create annihilate Common.quarticLocalLeg g
  let A := bilinearObservableInsertion δ 0 leftKernel
  let B := bilinearObservableInsertion δ 0 rightKernel
  let Z : ℂ := QuantumTheory.eigenbasisPartitionFunction energy β
  have hbare (kernel : Mode → Mode → ℂ) :
      bilinearObservableInsertion δ 0 kernel = bilinearObservableInsertion ε 0 kernel := by
    simp only [bilinearObservableInsertion, externalFieldOperator_creation,
      externalFieldOperator_annihilation, imaginaryTimeEvolve_create, imaginaryTimeEvolve_annihilate,
      Complex.ofReal_zero, zero_mul, neg_zero, Complex.exp_zero, one_smul]
  rw [bilinearObservableDysonCoefficient_eq_shiftedDispersion ε β μ,
    ← hbare leftKernel, ← hbare rightKernel]
  change Z * intervalIntegral.orderedSimplexIntegral n β
    (bilinearObservableDysonIntegrand δ β 0 τ τ' g leftKernel rightKernel) =
      Common.dysonTwoInsertionTraceCoeff energy V
        (Common.finiteContinuousOperatorAlgEquiv A) (Common.finiteContinuousOperatorAlgEquiv B)
        (β - τ) (τ - τ') τ' n
  rw [← intervalIntegral.orderedSimplexIntegral_smul]
  apply Common.orderedSimplexIntegral_eq_dysonTwoInsertionTraceCoeff energy V A B n h0 horder hβ
  · exact (intervalIntegral.measurableLocallyBounded_const Z).mul
      (measurableLocallyBounded_bilinearObservableDysonIntegrand δ β 0 τ τ' g leftKernel rightKernel)
  · intro σ hσ _
    let ext : Fin 2 → OccupationFock Mode →ₗ[ℂ] OccupationFock Mode := fun e =>
      if e = 0 then bilinearObservableInsertion δ τ leftKernel
      else bilinearObservableInsertion δ τ' rightKernel
    let vertex : Fin n → OccupationFock Mode →ₗ[ℂ] OccupationFock Mode :=
      fun i => -Common.interactionPicture energy V (σ i)
    let X := ((Common.orderedExternalInsertionTimedEvents (E := 1)
      (Common.twoPointExternalTimes τ τ') σ).map (Sum.elim ext vertex)).prod
    have hG : bilinearObservableDysonIntegrand δ β 0 τ τ' g leftKernel rightKernel σ =
        Common.finiteGibbsExpectation energy β X := by
      have h := congrArg (Common.finiteGibbsExpectationLinearMap energy β)
        (bilinearObservableTimedEventProduct_sum_eq_interaction δ τ τ'
          leftKernel rightKernel g σ)
      simpa only [bilinearObservableDysonIntegrand, sub_zero, Common.finiteGibbsExpectation,
        map_sum, map_smul, smul_eq_mul, energy, X, ext, vertex, V] using h
    have hZ : Z ≠ 0 := by
      change (QuantumTheory.eigenbasisPartitionFunction energy β : ℂ) ≠ 0
      rw [← Common.traceFock_diagonalEvolution_eq_eigenbasisPartitionFunction]
      exact Common.traceFock_diagonalEvolution_ne_zero energy β
    have htrace : Z * Common.finiteGibbsExpectation energy β X =
        ContinuousLinearMap.finiteDimensionalOperatorTrace
          (Common.continuousDiagonalEvolution energy (-β) *
            Common.finiteContinuousOperatorAlgEquiv X) := by
      rw [Common.finiteGibbsExpectation_eq_trace_div,
        Common.traceFock_diagonalEvolution_eq_eigenbasisPartitionFunction,
        Common.continuousDiagonalEvolution, ← map_mul,
        Common.finiteDimensionalOperatorTrace_finiteContinuousOperator]
      change Z * (_ / Z) = _
      rw [mul_comm Z, div_mul_cancel₀ _ hZ]
    change Z * bilinearObservableDysonIntegrand δ β 0 τ τ' g leftKernel rightKernel σ = _
    rw [hG, htrace]
    have hcut := Common.orderedExternalInsertionTimedEvents_prod_two_eq_cut τ' τ horder σ hσ ext vertex
    change X = _ at hcut
    rw [hcut]
    simp only [map_mul, map_list_prod, List.map_take, List.map_drop, List.map_ofFn,
      Function.comp_def, vertex, map_neg, Common.continuousInteractionPicture, ext,
      ite_eq_left (show (0 : Fin 2) = 0 from rfl), ite_eq_right (show (1 : Fin 2) ≠ 0 by decide),
      interactionPicture_bilinearObservableInsertion_zero, A, B, energy]

/-- The coincident creation-annihilation insertion has the actual
one-observable thermal trace coefficient, multiplied by the free partition
function on the diagrammatic side. The stable order fixes creation before
annihilation at the same time. -/
theorem externalInsertionVertexDysonCoefficient_mul_partition_eq_oneInsertionTrace
    (ε : Mode → ℝ) (β μ τ : ℝ) (h0 : 0 ≤ τ) (hβ : τ ≤ β)
    (g : Common.QuarticVertexLabel Mode → ℂ) (i j : Mode) (n : ℕ) :
    (QuantumTheory.eigenbasisPartitionFunction (fermionEnergy (fun k => ε k - μ)) β : ℂ) *
      externalInsertionVertexDysonCoefficient (E := 1) ε β μ g
        (fun e => if e = 0 then .creation i else .annihilation j) (fun _ => τ) n =
      Common.dysonOneInsertionTraceCoeff (fermionEnergy (fun k => ε k - μ))
        (Common.fieldInteractionOn Finset.univ create annihilate Common.quarticLocalLeg g)
        (Common.finiteContinuousOperatorAlgEquiv (create i * annihilate j))
        (β - τ) τ n := by
  classical
  let δ : Mode → ℝ := fun k => ε k - μ
  let energy := fermionEnergy δ
  let V := Common.fieldInteractionOn Finset.univ create annihilate Common.quarticLocalLeg g
  let A : Module.End ℂ (OccupationFock Mode) := create i * annihilate j
  let Z : ℂ := QuantumTheory.eigenbasisPartitionFunction energy β
  let labels : Fin 2 → Common.FieldLabel Mode := fun e =>
    if e = 0 then .creation i else .annihilation j
  have hphase : externalFieldFamilyChemicalPotentialFactor μ labels (fun _ => τ) = 1 := by
    simp [labels, externalFieldFamilyChemicalPotentialFactor, Fin.prod_univ_two,
      externalFieldChemicalPotentialFactor, ← Complex.exp_add]
  change Z * externalInsertionVertexDysonCoefficient (E := 1) ε β μ g labels (fun _ => τ) n = _
  rw [externalInsertionVertexDysonCoefficient_eq_shiftedDispersion (E := 1) ε β μ,
    hphase, one_mul]
  let f (σ : Fin n → ℝ) := (-1 : ℂ) ^ n *
    ∑ q : Fin n → Common.QuarticVertexLabel Mode,
      (∏ v, g (q v)) *
        Common.finiteGibbsExpectation energy β
          (externalInsertionMixedTimeOrderedVertexComp (E := 1) δ labels (fun _ => τ) q σ)
  have hf : intervalIntegral.MeasurableLocallyBounded f := by
    simpa only [f, energy, sub_zero] using
      (measurableLocallyBounded_externalInsertionVertexDysonIntegrand (E := 1) (n := n)
        δ β 0 g labels (fun _ => τ))
  change Z * intervalIntegral.orderedSimplexIntegral n β
    (fun σ => (-1 : ℂ) ^ n * ∑ q : Fin n → Common.QuarticVertexLabel Mode,
      (∏ v, g (q v)) * Common.finiteGibbsExpectation (fermionEnergy (fun k => δ k - 0)) β
        (externalInsertionMixedTimeOrderedVertexComp (E := 1) δ labels (fun _ => τ) q σ)) = _
  simp only [sub_zero]
  change Z * intervalIntegral.orderedSimplexIntegral n β f =
    Common.dysonOneInsertionTraceCoeff energy V (Common.finiteContinuousOperatorAlgEquiv A)
      (β - τ) τ n
  rw [← intervalIntegral.orderedSimplexIntegral_smul]
  apply Common.orderedSimplexIntegral_eq_dysonOneInsertionTraceCoeff energy V A n h0 hβ
  · exact (intervalIntegral.measurableLocallyBounded_const Z).mul hf
  · intro σ hσ _
    let ext : Fin 2 → Module.End ℂ (OccupationFock Mode) := fun e =>
      externalFieldOperator δ τ (labels e)
    let vertex : Fin n → Module.End ℂ (OccupationFock Mode) :=
      fun v => -Common.interactionPicture energy V (σ v)
    let L := Common.orderedExternalInsertionTimedEvents (E := 1)
      (Common.twoPointExternalTimes τ τ) σ
    let X := (L.map (Sum.elim ext vertex)).prod
    have ht : (fun _ : Fin 2 => τ) = Common.twoPointExternalTimes τ τ := by
      funext e
      simp [Common.twoPointExternalTimes]
    have hfixed (q : Fin n → Common.QuarticVertexLabel Mode) :
        externalInsertionMixedTimeOrderedVertexComp (E := 1) δ labels (fun _ => τ) q σ =
          (L.map (Sum.elim ext (fun v => Common.interactionPicture energy
            (Common.fieldVertexOperator create annihilate Common.quarticLocalLeg (q v))
            (σ v)))).prod := by
      unfold externalInsertionMixedTimeOrderedVertexComp
      rw [ht, externalInsertionMixedAtomicOrderSign_twoPoint]
      simp only [twoPointExternalOrderSign, lt_irrefl, ite_false, one_smul]
      apply congrArg List.prod
      apply List.map_congr_left
      intro event _
      cases event with
      | inl e => simp [externalInsertionTimedEventOperator, ext, Common.twoPointExternalTimes]
      | inr v => rfl
    have hG : f σ = Common.finiteGibbsExpectation energy β X := by
      have h := congrArg (Common.finiteGibbsExpectationLinearMap energy β)
        (externalInsertionTimedEvents_prod_sum_eq_interaction (E := 1)
          δ (Common.twoPointExternalTimes τ τ) ext g σ)
      simpa only [f, hfixed, Common.finiteGibbsExpectation, map_sum, map_smul,
        smul_eq_mul, X, L, vertex, energy, V] using h
    have hZ : Z ≠ 0 := by
      change (QuantumTheory.eigenbasisPartitionFunction energy β : ℂ) ≠ 0
      rw [← Common.traceFock_diagonalEvolution_eq_eigenbasisPartitionFunction]
      exact Common.traceFock_diagonalEvolution_ne_zero energy β
    have htrace : Z * Common.finiteGibbsExpectation energy β X =
        ContinuousLinearMap.finiteDimensionalOperatorTrace
          (Common.continuousDiagonalEvolution energy (-β) *
            Common.finiteContinuousOperatorAlgEquiv X) := by
      rw [Common.finiteGibbsExpectation_eq_trace_div,
        Common.traceFock_diagonalEvolution_eq_eigenbasisPartitionFunction,
        Common.continuousDiagonalEvolution, ← map_mul,
        Common.finiteDimensionalOperatorTrace_finiteContinuousOperator]
      change Z * (_ / Z) = _
      rw [mul_comm Z, div_mul_cancel₀ _ hZ]
    change Z * f σ = _
    rw [hG, htrace]
    have hcut := Common.orderedExternalInsertionTimedEvents_prod_two_eq_cut τ τ le_rfl σ hσ ext vertex
    change X = _ at hcut
    rw [hcut]
    have hA : ext 0 * ext 1 = Common.interactionPicture energy A τ := by
      change externalFieldOperator δ τ (labels 0) * externalFieldOperator δ τ (labels 1) =
        Common.heisenbergEvolve energy τ A
      simp only [labels, ite_eq_left (show (0 : Fin 2) = 0 from rfl),
        ite_eq_right (show (1 : Fin 2) ≠ 0 by decide), externalFieldOperator_creation,
        externalFieldOperator_annihilation, imaginaryTimeEvolve, energy, A, map_mul]
    simp only [Nat.sub_self, List.take_zero, List.prod_nil, one_mul, add_zero]
    rw [mul_assoc _ (ext 0), ← mul_assoc (ext 0), hA]
    simp only [map_mul, map_list_prod, List.map_take, List.map_drop, List.map_ofFn,
      Function.comp_def, vertex, map_neg, Common.continuousInteractionPicture, mul_assoc]

private theorem dysonOneInsertionTraceCoeff_bilinearObservableInsertion_zero
    (ε : Mode → ℝ) (energy : Occupation Mode → ℝ)
    (V : Module.End ℂ (OccupationFock Mode)) (kernel : Mode → Mode → ℂ)
    (a b : ℝ) (n : ℕ) :
    Common.dysonOneInsertionTraceCoeff energy V
      (Common.finiteContinuousOperatorAlgEquiv (bilinearObservableInsertion ε 0 kernel)) a b n =
      ∑ i : Mode, ∑ j : Mode, kernel i j *
        Common.dysonOneInsertionTraceCoeff energy V
          (Common.finiteContinuousOperatorAlgEquiv (create i * annihilate j)) a b n := by
  simp only [Common.dysonOneInsertionTraceCoeff, bilinearObservableInsertion,
    externalFieldOperator_creation, externalFieldOperator_annihilation,
    imaginaryTimeEvolve_create, imaginaryTimeEvolve_annihilate, Complex.ofReal_zero,
    zero_mul, neg_zero, Complex.exp_zero, one_smul, map_sum, map_smul, Finset.mul_sum,
    Finset.sum_mul, smul_mul_assoc, mul_smul_comm, smul_eq_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_comm]

/-- The kernel-weighted one-observable Dyson series, before vacuum
normalization, has the actual one-insertion trace coefficients divided by
the nonzero free partition function. -/
theorem singleObservableVertexDysonSeries_mul_partition_eq_traceSeries
    (ε : Mode → ℝ) (β μ τ : ℝ) (h0 : 0 ≤ τ) (hβ : τ ≤ β)
    (g : Common.QuarticVertexLabel Mode → ℂ) (kernel : Mode → Mode → ℂ) :
    PowerSeries.C (QuantumTheory.eigenbasisPartitionFunction
        (fermionEnergy (fun k => ε k - μ)) β : ℂ) *
      (∑ i : Mode, ∑ j : Mode, PowerSeries.C (kernel i j) *
        externalInsertionVertexDysonSeries (E := 1) ε β μ g
          (fun e => if e = 0 then .creation i else .annihilation j) (fun _ => τ)) =
      PowerSeries.mk (Common.dysonOneInsertionTraceCoeff (fermionEnergy (fun k => ε k - μ))
        (Common.fieldInteractionOn Finset.univ create annihilate Common.quarticLocalLeg g)
        (Common.finiteContinuousOperatorAlgEquiv (bilinearObservableInsertion ε 0 kernel))
        (β - τ) τ) := by
  ext n
  simp only [PowerSeries.coeff_C_mul, map_sum, PowerSeries.coeff_mk,
    externalInsertionVertexDysonSeries]
  rw [dysonOneInsertionTraceCoeff_bilinearObservableInsertion_zero]
  simp only [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [mul_left_comm, externalInsertionVertexDysonCoefficient_mul_partition_eq_oneInsertionTrace
    ε β μ τ h0 hβ g i j n]

/-- Free normalization cancels from the single-observable Dyson series.
The denominator is the full interacting partition trace series. -/
theorem normalizedSingleObservableDysonSeries_eq_traceSeries_mul_inv
    (ε : Mode → ℝ) (β μ τ : ℝ) (h0 : 0 ≤ τ) (hβ : τ ≤ β)
    (g : Common.QuarticVertexLabel Mode → ℂ) (kernel : Mode → Mode → ℂ) :
    normalizedSingleObservableDysonSeries ε β μ τ g kernel =
      PowerSeries.mk (Common.dysonOneInsertionTraceCoeff (fermionEnergy (fun k => ε k - μ))
        (Common.fieldInteractionOn Finset.univ create annihilate Common.quarticLocalLeg g)
        (Common.finiteContinuousOperatorAlgEquiv (bilinearObservableInsertion ε 0 kernel))
        (β - τ) τ) *
      (Common.dysonTraceSeries (fermionEnergy (fun k => ε k - μ)) β
        (Common.fieldInteractionOn Finset.univ create annihilate Common.quarticLocalLeg g))⁻¹ := by
  rw [← normalizedSingleObservableDysonSeries_eq_normalizedVertexSeries ε β μ τ (h0.trans hβ)]
  apply PowerSeries.mul_inv_normalizeByConstantCoeff
    (Common.constantCoeff_dysonTraceSeries_ne_zero _ _ _)
  rw [Common.constantCoeff_dysonTraceSeries]
  exact singleObservableVertexDysonSeries_mul_partition_eq_traceSeries ε β μ τ h0 hβ g kernel

/-- The vacuum-normalized two-observable Dyson series equals the ratio
of the unnormalized interacting insertion and partition trace series. -/
theorem partitionFunctionNormalizedBilinearObservableDysonSeries_eq_traceSeries_mul_inv
    (ε : Mode → ℝ) (β μ τ τ' : ℝ) (h0 : 0 ≤ τ') (horder : τ' ≤ τ) (hβ : τ ≤ β)
    (g : Common.QuarticVertexLabel Mode → ℂ) (leftKernel rightKernel : Mode → Mode → ℂ) :
    partitionFunctionNormalizedBilinearObservableDysonSeries ε β μ τ τ' g leftKernel rightKernel =
      PowerSeries.mk (Common.dysonTwoInsertionTraceCoeff (fermionEnergy (fun k => ε k - μ))
        (Common.fieldInteractionOn Finset.univ create annihilate Common.quarticLocalLeg g)
        (Common.finiteContinuousOperatorAlgEquiv (bilinearObservableInsertion ε 0 leftKernel))
        (Common.finiteContinuousOperatorAlgEquiv (bilinearObservableInsertion ε 0 rightKernel))
        (β - τ) (τ - τ') τ') *
      (Common.dysonTraceSeries (fermionEnergy (fun k => ε k - μ)) β
        (Common.fieldInteractionOn Finset.univ create annihilate Common.quarticLocalLeg g))⁻¹ := by
  unfold partitionFunctionNormalizedBilinearObservableDysonSeries
  apply PowerSeries.mul_inv_normalizeByConstantCoeff
    (Common.constantCoeff_dysonTraceSeries_ne_zero _ _ _)
  ext n
  simp only [PowerSeries.coeff_C_mul, Common.constantCoeff_dysonTraceSeries,
    bilinearObservableDysonSeries, PowerSeries.coeff_mk]
  exact bilinearObservableDysonCoefficient_mul_partition_eq_trace ε β μ τ τ'
    h0 horder hβ g leftKernel rightKernel n

/-- The formal series of the connected bilinear thermal correlation is
the normalized two-insertion trace minus the product of the two
normalized single-insertion traces, with a common partition denominator.
The operator ordering remains stable at coincident imaginary times. -/
theorem connectedBilinearObservableDysonSeries_eq_traceSeries
    (ε : Mode → ℝ) (β μ τ τ' : ℝ) (h0 : 0 ≤ τ') (horder : τ' ≤ τ) (hβ : τ ≤ β)
    (g : Common.QuarticVertexLabel Mode → ℂ) (leftKernel rightKernel : Mode → Mode → ℂ) :
    let energy := fermionEnergy (fun k => ε k - μ)
    let V := Common.fieldInteractionOn Finset.univ create annihilate Common.quarticLocalLeg g
    let A := Common.finiteContinuousOperatorAlgEquiv (bilinearObservableInsertion ε 0 leftKernel)
    let B := Common.finiteContinuousOperatorAlgEquiv (bilinearObservableInsertion ε 0 rightKernel)
    let Z := Common.dysonTraceSeries energy β V
    connectedBilinearObservableDysonSeries ε β μ τ τ' g leftKernel rightKernel =
      PowerSeries.mk (Common.dysonTwoInsertionTraceCoeff energy V A B (β - τ) (τ - τ') τ') * Z⁻¹ -
        (PowerSeries.mk (Common.dysonOneInsertionTraceCoeff energy V A (β - τ) τ) * Z⁻¹) *
          (PowerSeries.mk (Common.dysonOneInsertionTraceCoeff energy V B (β - τ') τ') * Z⁻¹) := by
  dsimp only
  rw [connectedBilinearObservableDysonSeries,
    partitionFunctionNormalizedBilinearObservableDysonSeries_eq_traceSeries_mul_inv
      ε β μ τ τ' h0 horder hβ,
    normalizedSingleObservableDysonSeries_eq_traceSeries_mul_inv ε β μ τ (h0.trans horder) hβ,
    normalizedSingleObservableDysonSeries_eq_traceSeries_mul_inv ε β μ τ' h0 (horder.trans hβ)]

/-- The normalized connected diagrammatic series is exactly the Taylor
series of the actual connected interacting thermal correlation at zero
coupling. The previously proved external-partition linked-cluster identity
therefore computes the Taylor coefficients of this correlation. -/
theorem taylorSeries_analyticConnectedTwoInsertionTrace_eq_connectedBilinearObservableDysonSeries
    (ε : Mode → ℝ) (β μ τ τ' : ℝ) (h0 : 0 ≤ τ') (horder : τ' ≤ τ) (hβ : τ ≤ β)
    (g : Common.QuarticVertexLabel Mode → ℂ) (leftKernel rightKernel : Mode → Mode → ℂ) :
    PowerSeries.taylorSeries (Common.analyticConnectedTwoInsertionTrace
      (fermionEnergy (fun k => ε k - μ))
      (Common.fieldInteractionOn Finset.univ create annihilate Common.quarticLocalLeg g)
      (Common.finiteContinuousOperatorAlgEquiv (bilinearObservableInsertion ε 0 leftKernel))
      (Common.finiteContinuousOperatorAlgEquiv (bilinearObservableInsertion ε 0 rightKernel))
      β τ τ') =
      connectedBilinearObservableDysonSeries ε β μ τ τ' g leftKernel rightKernel := by
  rw [Common.taylorSeries_analyticConnectedTwoInsertionTrace _ _ _ _ h0 horder hβ,
    connectedBilinearObservableDysonSeries_eq_traceSeries ε β μ τ τ' h0 horder hβ]

/-- The imaginary-time weighted response coefficient is obtained by
integrating the connected linked-cluster diagram coefficient. This
includes the positive bosonic Matsubara phase as a continuous weight. -/
theorem coeff_taylorSeries_integral_eq_connectedBilinearObservableDysonSeries
    (ε : Mode → ℝ) (β μ : ℝ) (hβ : 0 ≤ β)
    (g : Common.QuarticVertexLabel Mode → ℂ) (leftKernel rightKernel : Mode → Mode → ℂ)
    (w : ℝ → ℂ) (hw : Continuous w) (n : ℕ) :
    let energy := fermionEnergy (fun k => ε k - μ)
    let V := Common.fieldInteractionOn Finset.univ create annihilate Common.quarticLocalLeg g
    let A := Common.finiteContinuousOperatorAlgEquiv (bilinearObservableInsertion ε 0 leftKernel)
    let B := Common.finiteContinuousOperatorAlgEquiv (bilinearObservableInsertion ε 0 rightKernel)
    PowerSeries.coeff n (PowerSeries.taylorSeries (fun z =>
      ∫ t in (0 : ℝ)..β, w t *
        Common.analyticConnectedTwoInsertionTrace energy V A B β t 0 z)) =
      ∫ t in (0 : ℝ)..β, w t * PowerSeries.coeff n
        (connectedBilinearObservableDysonSeries ε β μ t 0 g leftKernel rightKernel) := by
  dsimp only
  rw [(Common.analyticAt_and_coeff_taylorSeries_integral_analyticConnectedTwoInsertionTrace
    _ _ _ _ hβ w hw n).2]
  apply intervalIntegral.integral_congr
  intro t ht
  rw [Set.uIcc_of_le hβ] at ht
  exact congrArg (fun S : PowerSeries ℂ => w t * PowerSeries.coeff n S)
    (taylorSeries_analyticConnectedTwoInsertionTrace_eq_connectedBilinearObservableDysonSeries
      ε β μ t 0 le_rfl ht.1 ht.2 g leftKernel rightKernel)

/-- The normalized single-observable diagram series is the Taylor series
of its actual thermal expectation at zero insertion time. In particular
this includes a one-body Peierls contact, independently of the connected
two-observable series. -/
theorem taylorSeries_analyticNormalizedOneInsertionTrace_eq_normalizedSingleObservableDysonSeries
    (ε : Mode → ℝ) (β μ : ℝ) (hβ : 0 ≤ β)
    (g : Common.QuarticVertexLabel Mode → ℂ) (kernel : Mode → Mode → ℂ) :
    PowerSeries.taylorSeries (Common.analyticNormalizedOneInsertionTrace
      (fermionEnergy (fun k => ε k - μ))
      (Common.fieldInteractionOn Finset.univ create annihilate Common.quarticLocalLeg g)
      (Common.finiteContinuousOperatorAlgEquiv (bilinearObservableInsertion ε 0 kernel)) β) =
      normalizedSingleObservableDysonSeries ε β μ 0 g kernel := by
  rw [Common.taylorSeries_analyticNormalizedOneInsertionTrace _ _ _ hβ,
    normalizedSingleObservableDysonSeries_eq_traceSeries_mul_inv ε β μ 0 le_rfl hβ]
  simp only [sub_zero]

/-- Finite configuration averaging commutes with the Taylor series of the
actual connected thermal correlation. Both the partition denominator and
the disconnected subtraction are evaluated at each configuration before
averaging. The coupling is the quartic perturbation parameter, not the
strength of the static configuration disorder. -/
theorem taylorSeries_finiteWeightedSum_analyticConnectedTwoInsertionTrace
    {Ω : Type*} [Fintype Ω] (w : Ω → ℂ)
    (ε : Ω → Mode → ℝ) (β μ τ τ' : ℝ)
    (h0 : 0 ≤ τ') (horder : τ' ≤ τ) (hβ : τ ≤ β)
    (g : Ω → Common.QuarticVertexLabel Mode → ℂ)
    (leftKernel rightKernel : Ω → Mode → Mode → ℂ) :
    PowerSeries.taylorSeries (fun lam => LinearMap.finiteWeightedSum w (fun ω =>
      Common.analyticConnectedTwoInsertionTrace
        (fermionEnergy (fun k => ε ω k - μ))
        (Common.fieldInteractionOn Finset.univ create annihilate Common.quarticLocalLeg (g ω))
        (Common.finiteContinuousOperatorAlgEquiv (bilinearObservableInsertion (ε ω) 0 (leftKernel ω)))
        (Common.finiteContinuousOperatorAlgEquiv (bilinearObservableInsertion (ε ω) 0 (rightKernel ω)))
        β τ τ' lam)) =
      LinearMap.finiteWeightedSum w (fun ω =>
        connectedBilinearObservableDysonSeries (ε ω) β μ τ τ' (g ω)
          (leftKernel ω) (rightKernel ω)) := by
  let F (ω : Ω) := Common.analyticConnectedTwoInsertionTrace
    (fermionEnergy (fun k => ε ω k - μ))
    (Common.fieldInteractionOn Finset.univ create annihilate Common.quarticLocalLeg (g ω))
    (Common.finiteContinuousOperatorAlgEquiv (bilinearObservableInsertion (ε ω) 0 (leftKernel ω)))
    (Common.finiteContinuousOperatorAlgEquiv (bilinearObservableInsertion (ε ω) 0 (rightKernel ω)))
    β τ τ'
  change PowerSeries.taylorSeries (fun lam => LinearMap.finiteWeightedSum w (fun ω => F ω lam)) = _
  rw [PowerSeries.taylorSeries_finiteWeightedSum w F
    (fun ω => Common.analyticAt_analyticConnectedTwoInsertionTrace _ _ _ _ h0 horder hβ)]
  apply congrArg (LinearMap.finiteWeightedSum w (E := PowerSeries ℂ))
  funext ω
  exact taylorSeries_analyticConnectedTwoInsertionTrace_eq_connectedBilinearObservableDysonSeries
    (ε ω) β μ τ τ' h0 horder hβ (g ω) (leftKernel ω) (rightKernel ω)

open Classical in
/-- Every Taylor coefficient of the configuration-wise normalized connected
thermal average is the finite weighted signed external-component sum.
The separated observable partition is excluded before configuration
averaging; no impurity Wick factorization is invoked. -/
theorem coeff_taylorSeries_finiteWeightedSum_analyticConnectedTwoInsertionTrace_eq_partitionSum
    {Ω : Type*} [Fintype Ω] (w : Ω → ℂ)
    (ε : Ω → Mode → ℝ) (β μ τ τ' : ℝ)
    (h0 : 0 ≤ τ') (horder : τ' ≤ τ) (hβ : τ ≤ β)
    (g : Ω → Common.QuarticVertexLabel Mode → ℂ)
    (leftKernel rightKernel : Ω → Mode → Mode → ℂ) (n : ℕ) :
    PowerSeries.coeff n (PowerSeries.taylorSeries (fun lam =>
      LinearMap.finiteWeightedSum w (fun ω =>
        Common.analyticConnectedTwoInsertionTrace
          (fermionEnergy (fun k => ε ω k - μ))
          (Common.fieldInteractionOn Finset.univ create annihilate Common.quarticLocalLeg (g ω))
          (Common.finiteContinuousOperatorAlgEquiv (bilinearObservableInsertion (ε ω) 0 (leftKernel ω)))
          (Common.finiteContinuousOperatorAlgEquiv (bilinearObservableInsertion (ε ω) 0 (rightKernel ω)))
          β τ τ' lam))) =
      LinearMap.finiteWeightedSum w (fun ω =>
        ∑ i : Mode, ∑ j : Mode, ∑ k : Mode, ∑ l : Mode,
          (leftKernel ω i j * rightKernel ω k l) *
            (∑ π ∈ (Finset.univ : Finset (Finpartition (Finset.univ : Finset (Fin 4)))).erase
              observablePairPartition,
              externalPartitionSourceSign (E := 2) π *
                PowerSeries.coeff n (Finpartition.partitionProduct
                  (externalSubsetConnectedDiagramSeries (E := 2) (fun m => ε ω m - μ) β (g ω)
                    (pairedObservableExternalLabels i j k l) (Common.pairedExternalTimes τ τ')) π))) := by
  rw [taylorSeries_finiteWeightedSum_analyticConnectedTwoInsertionTrace w ε β μ τ τ' h0 horder hβ]
  exact coeff_finiteWeightedSum_connectedBilinearObservableDysonSeries_eq_partitionSum
    w ε β μ τ τ' (h0.trans (horder.trans hβ)) g leftKernel rightKernel n

private theorem constantCoeff_bilinearObservableDysonSeries
    (ε : Mode → ℝ) (β μ τ τ' : ℝ)
    (g : Common.QuarticVertexLabel Mode → ℂ) (leftKernel rightKernel : Mode → Mode → ℂ) :
    PowerSeries.constantCoeff (bilinearObservableDysonSeries ε β μ τ τ' g leftKernel rightKernel) =
      Common.finiteGibbsExpectation (fermionEnergy (fun i => ε i - μ)) β
        (if τ < τ' then bilinearObservableInsertion ε τ' rightKernel * bilinearObservableInsertion ε τ leftKernel
          else bilinearObservableInsertion ε τ leftKernel * bilinearObservableInsertion ε τ' rightKernel) := by
  classical
  letI : Unique (Fin 0 → Common.QuarticVertexLabel Mode) := Pi.uniqueOfIsEmpty _
  rw [bilinearObservableDysonSeries, PowerSeries.constantCoeff_mk,
    bilinearObservableDysonCoefficient, intervalIntegral.orderedSimplexIntegral_zero]
  unfold bilinearObservableDysonIntegrand
  rw [Fintype.sum_unique]
  simp only [pow_zero, Finset.univ_eq_empty, Finset.prod_empty, one_mul]
  rw [Common.orderedExternalInsertionTimedEvents_two_zero]
  by_cases h : τ < τ' <;> simp [h, bilinearObservableTimedEventOperator]

private theorem constantCoeff_externalInsertionVertexDysonSeries_observablePair
    (ε : Mode → ℝ) (β μ τ : ℝ) (g : Common.QuarticVertexLabel Mode → ℂ) (i j : Mode) :
    PowerSeries.constantCoeff (externalInsertionVertexDysonSeries (E := 1) ε β μ g
        (fun e => if e = 0 then .creation i else .annihilation j) (fun _ => τ)) =
      Common.finiteGibbsExpectation (fermionEnergy (fun k => ε k - μ)) β
        ((externalFieldOperator ε τ (.creation i) * externalFieldOperator ε τ (.annihilation j))) := by
  classical
  letI : Unique (Fin 0 → Common.QuarticVertexLabel Mode) := Pi.uniqueOfIsEmpty _
  rw [externalInsertionVertexDysonSeries, PowerSeries.constantCoeff_mk,
    externalInsertionVertexDysonCoefficient, intervalIntegral.orderedSimplexIntegral_zero,
    Fintype.sum_unique]
  simp only [pow_zero, Finset.univ_eq_empty, Finset.prod_empty, one_mul]
  have ht : (fun _ : Fin 2 => τ) = Common.twoPointExternalTimes τ τ := by
    funext e
    simp [Common.twoPointExternalTimes]
  rw [ht, externalInsertionMixedTimeOrderedVertexComp,
    externalInsertionMixedAtomicOrderSign_twoPoint, Common.orderedExternalInsertionTimedEvents_two_zero]
  simp [twoPointExternalOrderSign, externalInsertionTimedEventOperator]

private theorem constantCoeff_normalizedSingleObservableDysonSeries
    (ε : Mode → ℝ) (β μ τ : ℝ) (hβ : 0 ≤ β)
    (g : Common.QuarticVertexLabel Mode → ℂ) (j : Mode → Mode → ℂ) :
    PowerSeries.constantCoeff (normalizedSingleObservableDysonSeries ε β μ τ g j) =
      Common.finiteGibbsExpectation (fermionEnergy (fun i => ε i - μ)) β
        (bilinearObservableInsertion ε τ j) := by
  rw [← normalizedSingleObservableDysonSeries_eq_normalizedVertexSeries ε β μ τ hβ g j,
    map_mul, PowerSeries.constantCoeff_inv,
    PowerSeries.constantCoeff_normalizeByConstantCoeff
      (Common.constantCoeff_dysonTraceSeries_ne_zero
        (fermionEnergy (fun i => ε i - μ)) β (Common.fieldInteractionOn Finset.univ create annihilate Common.quarticLocalLeg g)),
    inv_one, mul_one]
  simp only [map_sum, map_mul, PowerSeries.constantCoeff_C,
    constantCoeff_externalInsertionVertexDysonSeries_observablePair]
  exact (bilinearObservable_expectation_eq_two_fields ε τ
    (Common.finiteGibbsExpectationLinearMap (fermionEnergy (fun i => ε i - μ)) β) j).symm

/-- At zero perturbative order the normalized connected two-observable series
is the stable time-ordered free grand-canonical Gibbs cumulant. This uses
physical time evolution at the unshifted dispersion and the thermal energy
shifted by the chemical potential. -/
theorem constantCoeff_connectedBilinearObservableDysonSeries_eq_gibbs
    (ε : Mode → ℝ) (β μ τ τ' : ℝ) (hβ : 0 ≤ β)
    (g : Common.QuarticVertexLabel Mode → ℂ) (leftKernel rightKernel : Mode → Mode → ℂ) :
    PowerSeries.constantCoeff (connectedBilinearObservableDysonSeries ε β μ τ τ' g leftKernel rightKernel) =
      Common.finiteGibbsExpectation (fermionEnergy (fun i => ε i - μ)) β
        (if τ < τ' then bilinearObservableInsertion ε τ' rightKernel * bilinearObservableInsertion ε τ leftKernel
          else bilinearObservableInsertion ε τ leftKernel * bilinearObservableInsertion ε τ' rightKernel) -
        Common.finiteGibbsExpectation (fermionEnergy (fun i => ε i - μ)) β
          (bilinearObservableInsertion ε τ leftKernel) *
        Common.finiteGibbsExpectation (fermionEnergy (fun i => ε i - μ)) β
          (bilinearObservableInsertion ε τ' rightKernel) := by
  rw [connectedBilinearObservableDysonSeries, map_sub, map_mul,
    constantCoeff_normalizedSingleObservableDysonSeries ε β μ τ hβ,
    constantCoeff_normalizedSingleObservableDysonSeries ε β μ τ' hβ,
    partitionFunctionNormalizedBilinearObservableDysonSeries, map_mul,
    PowerSeries.constantCoeff_inv,
    PowerSeries.constantCoeff_normalizeByConstantCoeff
      (Common.constantCoeff_dysonTraceSeries_ne_zero
        (fermionEnergy (fun i => ε i - μ)) β (Common.fieldInteractionOn Finset.univ create annihilate Common.quarticLocalLeg g)),
    inv_one, mul_one, constantCoeff_bilinearObservableDysonSeries]

end
end SecondQuantization.Fermionic
