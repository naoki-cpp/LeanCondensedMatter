import LeanCondensedMatter.SecondQuantization.Fermionic.Diagrammatics.BilinearObservable
import LeanCondensedMatter.SecondQuantization.Common.ImaginaryTime.TwoPointImaginaryTimeOrder
import LeanCondensedMatter.SecondQuantization.Common.Thermal.FiniteGibbsExpectationBridge

set_option linter.style.header false

/-!
# Free thermal boundary of the connected observable Dyson series

The constant coefficient is the free grand-canonical Gibbs connected
correlation of the two observable insertions in stable imaginary-time order.
At equal times the first observable precedes the second, rather than using a
half-symmetrized product. The disconnected subtraction uses the same Gibbs
state as the two-observable expectation. No analytic continuation or
interacting-series convergence is assumed.
-/

namespace SecondQuantization.Fermionic

open scoped BigOperators

noncomputable section

variable {Mode : Type*} [LinearOrder Mode] [Fintype Mode]

private theorem orderedTwoPointTimedEvents_zero (τ τ' : ℝ) :
    Common.orderedTwoPointTimedEvents τ τ' (Fin.elim0 : Fin 0 → ℝ) =
      if τ < τ' then [Sum.inl 1, Sum.inl 0] else [Sum.inl 0, Sum.inl 1] := by
  classical
  have hrank : Common.twoPointTimedEventRank (n := 0) (Sum.inl 0) ≤
      Common.twoPointTimedEventRank (n := 0) (Sum.inl 1) := by decide
  have hrel : Common.twoPointTimedEventBeforeOrEqual τ τ'
      (Fin.elim0 : Fin 0 → ℝ) (Sum.inl 0) (Sum.inl 1) ↔ ¬ τ < τ' := by
    rw [Common.twoPointTimedEventBeforeOrEqual,
      Combinatorics.stableTimedEventBeforeOrEqual_iff]
    change τ' < τ ∨ (τ = τ' ∧ _) ↔ ¬ τ < τ'
    constructor
    · rintro (h | ⟨h, _⟩)
      · exact not_lt_of_gt h
      · exact not_lt_of_ge h.ge
    · intro h
      rcases lt_or_eq_of_le (le_of_not_gt h) with hlt | heq
      · exact Or.inl hlt
      · exact Or.inr ⟨heq.symm, hrank⟩
  by_cases h : τ < τ' <;>
    simp [Common.orderedTwoPointTimedEvents, Common.twoPointInteractionEventList,
      List.insertionSort_nil, hrel, h]

private theorem constantCoeff_bilinearObservableDysonSeries
    (ε : Mode → ℝ) (β μ τ τ' : ℝ)
    (g : QuarticVertexLabel Mode → ℂ) (leftKernel rightKernel : Mode → Mode → ℂ) :
    PowerSeries.constantCoeff (bilinearObservableDysonSeries ε β μ τ τ' g leftKernel rightKernel) =
      Common.finiteGibbsExpectation (fermionEnergy (fun i => ε i - μ)) β
        (if τ < τ' then bilinearObservableInsertion ε τ' rightKernel * bilinearObservableInsertion ε τ leftKernel
          else bilinearObservableInsertion ε τ leftKernel * bilinearObservableInsertion ε τ' rightKernel) := by
  classical
  letI : Unique (Fin 0 → QuarticVertexLabel Mode) := Pi.uniqueOfIsEmpty _
  rw [bilinearObservableDysonSeries, PowerSeries.constantCoeff_mk,
    bilinearObservableDysonCoefficient, intervalIntegral.orderedSimplexIntegral_zero,
    Fintype.sum_unique]
  simp only [pow_zero, Finset.univ_eq_empty, Finset.prod_empty, one_mul]
  have ht : (fun e : Fin 2 => if e = 0 then τ else τ') =
      Common.twoPointExternalTimes τ τ' := rfl
  rw [ht, ← Common.orderedTwoPointTimedEvents_eq_externalInsertion τ τ'
    (Fin.elim0 : Fin 0 → ℝ), orderedTwoPointTimedEvents_zero]
  by_cases h : τ < τ' <;> simp [h, bilinearObservableTimedEventOperator]

private theorem constantCoeff_externalInsertionVertexDysonSeries_observablePair
    (ε : Mode → ℝ) (β μ τ : ℝ) (g : QuarticVertexLabel Mode → ℂ) (i j : Mode) :
    PowerSeries.constantCoeff (externalInsertionVertexDysonSeries (E := 1) ε β μ g
        (fun e => if e = 0 then .creation i else .annihilation j) (fun _ => τ)) =
      Common.finiteGibbsExpectation (fermionEnergy (fun k => ε k - μ)) β
        ((externalFieldOperator ε τ (.creation i)).comp
          (externalFieldOperator ε τ (.annihilation j))) := by
  classical
  letI : Unique (Fin 0 → QuarticVertexLabel Mode) := Pi.uniqueOfIsEmpty _
  rw [externalInsertionVertexDysonSeries, PowerSeries.constantCoeff_mk,
    externalInsertionVertexDysonCoefficient, intervalIntegral.orderedSimplexIntegral_zero,
    Fintype.sum_unique]
  simp only [pow_zero, Finset.univ_eq_empty, Finset.prod_empty, one_mul]
  have ht : (fun _ : Fin 2 => τ) = Common.twoPointExternalTimes τ τ := by
    funext e
    simp [Common.twoPointExternalTimes]
  rw [ht, externalInsertionMixedTimeOrderedVertexComp,
    externalInsertionMixedAtomicOrderSign_twoPoint, ← Common.orderedTwoPointTimedEvents_eq_externalInsertion,
    orderedTwoPointTimedEvents_zero]
  simp [twoPointExternalOrderSign, externalInsertionTimedEventOperator, Module.End.mul_eq_comp]

private theorem constantCoeff_normalizedSingleObservableDysonSeries
    (ε : Mode → ℝ) (β μ τ : ℝ) (hβ : 0 ≤ β)
    (g : QuarticVertexLabel Mode → ℂ) (j : Mode → Mode → ℂ) :
    PowerSeries.constantCoeff (normalizedSingleObservableDysonSeries ε β μ τ g j) =
      Common.finiteGibbsExpectation (fermionEnergy (fun i => ε i - μ)) β
        (bilinearObservableInsertion ε τ j) := by
  rw [← normalizedSingleObservableDysonSeries_eq_normalizedVertexSeries ε β μ τ hβ g j,
    map_mul, PowerSeries.constantCoeff_inv,
    PowerSeries.constantCoeff_normalizeByConstantCoeff
      (Common.constantCoeff_dysonTraceSeries_ne_zero
        (fermionEnergy (fun i => ε i - μ)) β (quarticInteraction g)),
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
    (g : QuarticVertexLabel Mode → ℂ) (leftKernel rightKernel : Mode → Mode → ℂ) :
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
        (fermionEnergy (fun i => ε i - μ)) β (quarticInteraction g)),
    inv_one, mul_one, constantCoeff_bilinearObservableDysonSeries]

end
end SecondQuantization.Fermionic
