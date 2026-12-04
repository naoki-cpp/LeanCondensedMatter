import LeanCondensedMatter.Math.Analysis.OrderedSimplex.FamilyShuffle
import LeanCondensedMatter.SecondQuantization.Common.Diagrammatics.Quartic.Factorization.ComponentEvaluation
import LeanCondensedMatter.SecondQuantization.Bosonic.Diagrammatics.DysonDiagramExpansion.Pairing

set_option linter.style.header false

/-!
# Bosonic Dyson amplitude factorization over connected components

The component-local vertex orders and global shuffles are handled by the generic
finite-partition order decomposition. The ordered-simplex family-shuffle identity factors
the complete integrands, including Dyson signs, vertex weights, and static thermal pairing values.
-/

namespace SecondQuantization
namespace Bosonic

open Common Combinatorics

noncomputable section

variable {Mode : Type*}

/-- The scalar quartic imaginary-time factor of an assembled global order is the family-shuffle
integrand of the corresponding component-local time factors. -/
private theorem QuarticDiagram.sequenceTimeFactor_assembleVertexOrder
    (ε : Mode → ℝ) {N : ℕ} {S : Finset (Fin N)}
    (d : Common.QuarticDiagram (QuarticVertexLabel Mode) N S)
    (orders : d.vertexGraph.componentPartitionOn.PartOrders)
    (shuffle : d.vertexGraph.componentPartitionOn.PartShuffle)
    (τ : Fin S.card → ℝ) :
    Common.sequenceTimeFactor (Common.vertexTimeFactor ε Common.quarticLocalLeg)
        (fun i => d.vertexLabel (d.vertexGraph.componentPartitionOn.assembleOrder orders shuffle i)) τ =
      shuffle.ambientIntegrand
        (fun B : d.vertexGraph.componentPartitionOn.parts =>
          Common.sequenceTimeFactor (Common.vertexTimeFactor ε Common.quarticLocalLeg)
            (fun i => (d.restrictComponent B.2).vertexLabel (orders B i))) τ := by
  classical
  unfold Common.sequenceTimeFactor Combinatorics.FamilySlotShuffleTo.ambientIntegrand
  rw [← Equiv.prod_comp shuffle.slotEquiv]
  rw [Finset.prod_sigma']
  apply Fintype.prod_congr
  intro x
  obtain ⟨B, i⟩ := x
  simp only [Combinatorics.FamilySlotShuffleTo.timeAssignment_apply]
  rw [← d.restrictComponent_vertexLabel_assembleOrder orders shuffle B i]

/-- Complete fixed-order integrand, with the time-independent Dyson prefactor and
thermal pairing value included in the scalar multiplying the time factor. -/
private noncomputable def QuarticDiagram.dysonThermalIntegrand
    (ε : Mode → ℝ) (β μ : ℝ) (g : QuarticVertexLabel Mode → ℂ)
    {N : ℕ} {S : Finset (Fin N)}
    (d : Common.QuarticDiagram (QuarticVertexLabel Mode) N S)
    (order : Common.QuarticVertexOrder S) (τ : Fin S.card → ℝ) : ℂ :=
  ((-1 : ℂ) ^ S.card * d.vertexWeight g *
    QuarticDiagram.orderedThermalPairingValue ε β μ d order) *
      Common.sequenceTimeFactor (Common.vertexTimeFactor ε Common.quarticLocalLeg) (fun i => d.vertexLabel (order i)) τ

private theorem QuarticDiagram.orderedDysonThermalAmplitude_eq_integral
    (ε : Mode → ℝ) (β μ : ℝ) (g : QuarticVertexLabel Mode → ℂ)
    {N : ℕ} {S : Finset (Fin N)}
    (d : Common.QuarticDiagram (QuarticVertexLabel Mode) N S)
    (order : Common.QuarticVertexOrder S) (t : ℝ) :
    QuarticDiagram.orderedDysonThermalAmplitude ε β μ g d order t =
      intervalIntegral.orderedSimplexIntegral S.card t
        (QuarticDiagram.dysonThermalIntegrand ε β μ g d order) := by
  unfold QuarticDiagram.orderedDysonThermalAmplitude Common.dysonSequenceCoeff
    QuarticDiagram.dysonThermalIntegrand
  rw [intervalIntegral.orderedSimplexIntegral_smul,
    Combinatorics.VertexDiagram.vertexWeight_eq_prod_vertexLabel_order d g order]
  ring

/-- The physical bosonic quartic Dyson diagram amplitude factors over the connected components of
the diagram. The proof reindexes global vertex orders into component-local orders and shuffles, then
uses the finite-family ordered-simplex shuffle identity for the time integrals. -/
theorem QuarticDiagram.dysonThermalAmplitude_eq_prod_components
    (ε : Mode → ℝ) (β μ : ℝ) (g : QuarticVertexLabel Mode → ℂ)
    {N : ℕ} {S : Finset (Fin N)}
    (d : Common.QuarticDiagram (QuarticVertexLabel Mode) N S) (t : ℝ) :
    QuarticDiagram.dysonThermalAmplitude ε β μ g d t =
      ∏ B : d.vertexGraph.componentPartitionOn.parts,
        QuarticDiagram.dysonThermalAmplitude ε β μ g (d.restrictComponent B.2) t := by
  classical
  unfold QuarticDiagram.dysonThermalAmplitude
  simp_rw [QuarticDiagram.orderedDysonThermalAmplitude_eq_integral]
  exact Finpartition.sum_order_orderedSimplexIntegral_eq_prod_sum_partOrders
    d.vertexGraph.componentPartitionOn t
    (fun order => QuarticDiagram.dysonThermalIntegrand ε β μ g d order)
    (fun B order => QuarticDiagram.dysonThermalIntegrand ε β μ g
      (d.restrictComponent B.2) order)
    (fun orders shuffle => by
      change QuarticDiagram.dysonThermalIntegrand ε β μ g d
          (d.vertexGraph.componentPartitionOn.assembleOrder orders shuffle) =
        shuffle.ambientIntegrand
          (fun B : d.vertexGraph.componentPartitionOn.parts =>
            QuarticDiagram.dysonThermalIntegrand ε β μ g (d.restrictComponent B.2) (orders B))
      funext τ
      have hpair :
        QuarticDiagram.orderedThermalPairingValue ε β μ d (d.vertexGraph.componentPartitionOn.assembleOrder orders shuffle) =
          ∏ B : d.vertexGraph.componentPartitionOn.parts,
            QuarticDiagram.orderedThermalPairingValue ε β μ (d.restrictComponent B.2) (orders B) := by
        simpa only [QuarticDiagram.orderedThermalPairingValue] using
          d.pairingInOrder_evaluation_eq_prod_components Statistics.boson orders shuffle
            (fun a b => freeThermalPairValue (fun i => ε i - μ) β
              (quarticFreeThermalFieldFamily
                (fun i => d.vertexLabel (d.vertexGraph.componentPartitionOn.assembleOrder orders shuffle i)) a)
              (quarticFreeThermalFieldFamily
                (fun i => d.vertexLabel (d.vertexGraph.componentPartitionOn.assembleOrder orders shuffle i)) b))
            (fun B a b => freeThermalPairValue (fun i => ε i - μ) β
              (quarticFreeThermalFieldFamily (fun i => (d.restrictComponent B.2).vertexLabel (orders B i)) a)
              (quarticFreeThermalFieldFamily (fun i => (d.restrictComponent B.2).vertexLabel (orders B i)) b))
            (fun B a b => by
              dsimp only
              unfold quarticFreeThermalFieldFamily
                Common.orderedQuarticLegFamily
              simp only [Common.orderedQuarticLegEquiv, FiniteIndex.blockEquiv_blockMap,
                d.restrictComponent_vertexLabel_assembleOrder orders shuffle B])
      dsimp only [QuarticDiagram.dysonThermalIntegrand]
      rw [d.pow_card_mul_vertexWeight_eq_prod_components (-1 : ℂ) g,
        hpair,
        QuarticDiagram.sequenceTimeFactor_assembleVertexOrder ε d orders shuffle τ]
      simp only [FamilySlotShuffleTo.ambientIntegrand, QuarticDiagram.dysonThermalIntegrand,
        Finset.prod_mul_distrib])
    (fun B order => intervalIntegral.Continuous.measurableLocallyBounded
      (continuous_const.mul
        (Common.continuous_sequenceTimeFactor (Common.vertexTimeFactor ε Common.quarticLocalLeg)
          (Common.continuous_vertexTimeFactor ε Common.quarticLocalLeg)
          (fun i => (d.restrictComponent B.2).vertexLabel (order i)))))

end
end Bosonic
end SecondQuantization
