import LeanCondensedMatter.SecondQuantization.Bosonic.Diagrammatics.Quartic.Thermal.Amplitude
import LeanCondensedMatter.SecondQuantization.Common.Diagrammatics.Quartic.Factorization.ComponentEvaluation

set_option linter.style.header false

/-!
# Connected-component factorization of bosonic thermal quartic amplitudes

The free thermal field attached to a component-local ordered leg agrees with the field attached to
its image in an assembled global order. Common's Statistics-generic pairing-evaluation theorem then
factors the bosonic thermal pairing value over connected components.
-/

namespace SecondQuantization
namespace Bosonic

open Common Combinatorics

noncomputable section

variable {Mode : Type*} {N : ℕ}

/-- File-local classical equality matches the concrete free-thermal kernel. -/
local instance instDecidableEqQuarticThermalComponentFactorization : DecidableEq Mode :=
  Classical.decEq Mode

/-- The bosonic thermal contraction value of an assembled pairing is the product of the thermal
contraction values of its connected-component restrictions. -/
theorem QuarticDiagram.orderedThermalPairingValue_eq_prod_components
    (ε : Mode → ℝ) (β μ : ℝ) {S : Finset (Fin N)}
    (d : Common.QuarticDiagram (Common.QuarticVertexLabel Mode) N S)
    (orders : d.vertexGraph.componentPartitionOn.PartOrders)
    (shuffle : d.vertexGraph.componentPartitionOn.PartShuffle) :
    QuarticDiagram.orderedThermalPairingValue ε β μ d (d.vertexGraph.componentPartitionOn.assembleOrder orders shuffle) =
      ∏ B : d.vertexGraph.componentPartitionOn.parts,
        QuarticDiagram.orderedThermalPairingValue ε β μ (d.restrictComponent B.2) (orders B) := by
  classical
  simpa only [QuarticDiagram.orderedThermalPairingValue] using
    d.pairingInOrder_evaluation_eq_prod_components Statistics.boson orders shuffle
      (fun a b => freeThermalPairValue (fun i => ε i - μ) β
        (QuarticDiagram.orderedFreeThermalFieldFamily d
          (d.vertexGraph.componentPartitionOn.assembleOrder orders shuffle) a)
        (QuarticDiagram.orderedFreeThermalFieldFamily d
          (d.vertexGraph.componentPartitionOn.assembleOrder orders shuffle) b))
      (fun B a b => freeThermalPairValue (fun i => ε i - μ) β
        (QuarticDiagram.orderedFreeThermalFieldFamily (d.restrictComponent B.2) (orders B) a)
        (QuarticDiagram.orderedFreeThermalFieldFamily (d.restrictComponent B.2) (orders B) b))
      (fun B a b => by
        dsimp only
        unfold QuarticDiagram.orderedFreeThermalFieldFamily quarticFreeThermalFieldFamily
          Common.orderedQuarticLegFamily
        simp only [Common.orderedQuarticLegEquiv, FiniteIndex.blockEquiv_blockMap,
          d.restrictComponent_vertexLabel_assembleOrder orders shuffle B])

end
end Bosonic
end SecondQuantization
