import LeanCondensedMatter.Math.Analysis.PowerSeries.AnalyticTaylor
import LeanCondensedMatter.Math.RingTheory.PowerSeries.Normalization
import LeanCondensedMatter.SecondQuantization.Common.Algebra.LadderLabel
import LeanCondensedMatter.SecondQuantization.Common.ImaginaryTime.LadderProduct
import LeanCondensedMatter.SecondQuantization.Common.Perturbation.AnalyticDysonInsertion
import LeanCondensedMatter.SecondQuantization.Common.Perturbation.ContinuousDyson
import LeanCondensedMatter.SecondQuantization.Common.Perturbation.DysonTraceSeries
import LeanCondensedMatter.SecondQuantization.Fermionic.Algebra.Hamiltonian
import LeanCondensedMatter.SecondQuantization.Fermionic.Diagrammatics.DysonDiagramExpansion.Series
import LeanCondensedMatter.SecondQuantization.Fermionic.Diagrammatics.DysonDiagramExpansion.VertexCoefficients
import LeanCondensedMatter.SecondQuantization.Fermionic.Diagrammatics.LinkedCluster.PartitionFactorization
import LeanCondensedMatter.SecondQuantization.Fermionic.Diagrammatics.LinkedCluster.VacuumCancellation
import LeanCondensedMatter.SecondQuantization.Fermionic.ImaginaryTime.MixedTimeOrdering
import LeanCondensedMatter.SecondQuantization.Fermionic.ImaginaryTime.OperatorInsertion

set_option linter.style.header false

/-!
# Thermal two-point trace and connected fermion diagrams

The dispersion includes any chemical-potential shift. The trace orders annihilation
before creation even at coincident times. It gives the correlation with no overall
Green-function minus sign.
-/

namespace SecondQuantization.Fermionic

open Common

variable {Mode : Type*} [LinearOrder Mode] [Fintype Mode] {r : ℕ}

private theorem twoPoint_mul_partition_eq_trace (ε : Mode → ℝ) (β τ τ' : ℝ)
    (h0 : 0 ≤ τ') (horder : τ' ≤ τ) (hβ : τ ≤ β)
    (g : NumberConservingVertexLabel Mode r → ℂ) (i j : Mode) (n : ℕ) :
    (QuantumTheory.eigenbasisPartitionFunction (fermionEnergy ε) β : ℂ) *
      sourceDysonCoefficient (E := 1) ε β g (twoPointExternalLabels i j)
        (twoPointExternalTimes τ τ') n =
      dysonInsertionTraceCoeff (fermionEnergy ε)
        (ladderInteractionOn Finset.univ create annihilate NumberConservingVertexLabel.localLeg g)
        [(β - τ, finiteContinuousOperatorAlgEquiv (annihilate i)),
          (τ - τ', finiteContinuousOperatorAlgEquiv (create j))] τ' n := by
  classical
  rw [← sourceVertexDysonCoefficient_eq_sourceDysonCoefficient]
  apply orderedGibbsIntegral_eq_dysonTwoInsertionTraceCoeff (fermionEnergy ε) _
    (annihilate i) (create j) n (twoPointExternalTimes τ τ') h0 horder hβ _
    (measurableLocallyBounded_sourceVertexDysonIntegrand (E := 1) ε β 0 g
      (twoPointExternalLabels i j) (twoPointExternalTimes τ τ'))
  intro σ _
  let ext : Fin 2 → Module.End ℂ (OccupationFock Mode) := fun e =>
    if e = 0 then interactionPicture (fermionEnergy ε) (annihilate i) τ
    else interactionPicture (fermionEnergy ε) (create j) τ'
  have hfixed (q : Fin n → NumberConservingVertexLabel Mode r) :
      sourceVertexProduct (E := 1) ε (twoPointExternalLabels i j) (twoPointExternalTimes τ τ') q σ =
        ((Combinatorics.stableEventOrder (twoPointExternalTimes τ τ') σ).map
          (Sum.elim ext (fun v => interactionPicture (fermionEnergy ε)
            (ladderProduct create annihilate (List.ofFn (q v).localLeg)) (σ v)))).prod := by
    rw [sourceVertexProduct, sourceOrderSign_twoPoint]
    simp only [twoPointExternalOrderSign, not_lt.mpr horder, ↓reduceIte, one_smul]
    apply congrArg List.prod
    apply List.map_congr_left
    rintro (e | v) _
    · by_cases he : e = 0 <;>
        simp [vertexEventOperator, twoPointExternalLabels, twoPointExternalTimes, he, ext,
          imaginaryTimeEvolve, interactionPicture]
    · rfl
  have h := congrArg (finiteGibbsExpectation (fermionEnergy ε) β)
    (stableEventOrder_prod_sum_eq_interaction ε (twoPointExternalTimes τ τ') ext g σ)
  simpa only [sourceVertexDysonIntegrand, sub_zero, hfixed, map_sum, map_smul,
    smul_eq_mul, ext, twoPointExternalTimes_zero, twoPointExternalTimes_one] using h

/-- Each Taylor coefficient of the normalized two-point trace equals the connected
diagram sum. With exactly two external legs, vacuum cancellation suffices for
connectedness because each component has an even number of external legs. -/
theorem taylorSeries_twoPointTrace_eq_connected (ε : Mode → ℝ) (β τ : ℝ)
    (hτ : 0 ≤ τ) (hβ : τ ≤ β) (g : NumberConservingVertexLabel Mode r → ℂ) (i j : Mode) :
    PowerSeries.taylorSeries (analyticNormalizedTwoInsertionTrace (fermionEnergy ε)
      (ladderInteractionOn Finset.univ create annihilate NumberConservingVertexLabel.localLeg g)
      (finiteContinuousOperatorAlgEquiv (annihilate i)) (finiteContinuousOperatorAlgEquiv (create j)) β τ) =
      connectedSourceDysonSeries (K := 1) ε β g (twoPointExternalLabels i j)
        (twoPointExternalTimes τ 0) := by
  let V := ladderInteractionOn Finset.univ create annihilate NumberConservingVertexLabel.localLeg g
  let D := sourceDysonSeries (E := 1) ε β g (twoPointExternalLabels i j) (twoPointExternalTimes τ 0)
  have h := hasFPowerSeriesAt_analyticNormalizedTwoInsertionTrace (fermionEnergy ε) V
    (finiteContinuousOperatorAlgEquiv (annihilate i)) (finiteContinuousOperatorAlgEquiv (create j)) hτ hβ
  rw [(PowerSeries.hasFPowerSeriesAt_coeff_iff.mp h).2]
  refine (PowerSeries.mul_inv_normalizeByConstantCoeff (D := D)
    (constantCoeff_dysonTraceSeries_ne_zero (fermionEnergy ε) β V) ?_).symm.trans ?_
  · ext n
    rw [PowerSeries.coeff_C_mul, constantCoeff_dysonTraceSeries, PowerSeries.coeff_mk]
    simpa only [D, sourceDysonSeries, PowerSeries.coeff_mk, sub_zero] using
      twoPoint_mul_partition_eq_trace ε β τ 0 le_rfl hτ hβ g i j n
  · rw [mul_inv_normalizedDysonTraceSeries_eq_iff, ← vacuumFreeSourceDysonSeries_eq_connected_two]
    exact sourceDysonSeries_eq_vacuumFree_mul_normalizedDysonPartitionSeries (E := 1)
      ε β (hτ.trans hβ) g (twoPointExternalLabels i j) (twoPointExternalTimes τ 0)

end SecondQuantization.Fermionic
