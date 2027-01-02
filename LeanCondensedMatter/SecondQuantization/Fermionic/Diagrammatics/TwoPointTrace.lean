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
import Mathlib.Tactic.FinCases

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
    classical
    simp only [PowerSeries.coeff_C_mul, constantCoeff_dysonTraceSeries, D, sourceDysonSeries,
      PowerSeries.coeff_mk, ← sourceVertexDysonCoefficient_eq_sourceDysonCoefficient]
    have h := orderedGibbsIntegral_eq_dysonTwoInsertionTraceCoeff (fermionEnergy ε) V
      (annihilate i) (create j) n (twoPointExternalTimes τ 0) le_rfl hτ hβ _
      (measurableLocallyBounded_sourceVertexDysonIntegrand (E := 1) ε β 0 g
        (twoPointExternalLabels i j) (twoPointExternalTimes τ 0))
    simp only [twoPointExternalTimes_zero, twoPointExternalTimes_one, sub_zero] at h
    apply h
    intro σ _
    rw [← stableEventOrder_prod_sum_eq_interaction]
    simp only [sourceVertexDysonIntegrand, sourceVertexProduct, sourceOrderSign_twoPoint,
      twoPointExternalOrderSign, not_lt.mpr hτ, ↓reduceIte, one_smul, sub_zero, map_sum, map_smul, smul_eq_mul]
    refine congrArg (_ * ·) (Finset.sum_congr rfl fun q _ => ?_)
    congr 4
    funext event
    rcases event with e | v
    · fin_cases e <;> rfl
    · rfl
  · rw [mul_inv_normalizedDysonTraceSeries_eq_iff, ← vacuumFreeSourceDysonSeries_eq_connected_two]
    exact sourceDysonSeries_eq_vacuumFree_mul_normalizedDysonPartitionSeries (E := 1)
      ε β (hτ.trans hβ) g (twoPointExternalLabels i j) (twoPointExternalTimes τ 0)

end SecondQuantization.Fermionic
