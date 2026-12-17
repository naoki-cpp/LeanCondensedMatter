import LeanCondensedMatter.Math.Analysis.OrderedSimplex.FamilyShuffle
import LeanCondensedMatter.Math.Combinatorics.Shuffle.FamilyOrderShuffle
import LeanCondensedMatter.SecondQuantization.Common.Diagrammatics.InteractionSector
import LeanCondensedMatter.SecondQuantization.Common.Diagrammatics.ExternalInsertion.Components.BlockConnectivity
import LeanCondensedMatter.SecondQuantization.Common.Diagrammatics.ExternalInsertion.Components.MixedOrderData
import LeanCondensedMatter.SecondQuantization.Fermionic.Diagrammatics.ExternalInsertion.Integral
import LeanCondensedMatter.SecondQuantization.Fermionic.Diagrammatics.ExternalInsertion.ComponentAmplitude
import LeanCondensedMatter.SecondQuantization.Fermionic.Diagrammatics.ExternalInsertion.Amplitude
import LeanCondensedMatter.SecondQuantization.Fermionic.Diagrammatics.ExternalInsertion.ComponentSign

set_option linter.style.header false

/-!
# Ordered-simplex component factorization for external insertions

Component diagrams and their ambient diagram use consecutive interaction slots.
Their orders are permutations, so the finite-family integral theorem applies
directly, including components containing only external fields.
-/

namespace SecondQuantization
namespace Fermionic

open Combinatorics
open Common
open scoped BigOperators

variable {Mode : Type*} [LinearOrder Mode] [Fintype Mode]

/-- Integrate only the interaction vertices, summing over every order on that
finite support. The full selected-time integral factors into the ordinary
ordered Dyson amplitudes of the actual standardized connected components,
with the external source regrouping sign. No factorial normalization is included. -/
theorem ExternalInsertionWickDiagram.sum_orderedDysonAmplitude_eq_mul_prod_componentIntegrals
    {E n : ℕ} (d : ExternalInsertionWickDiagram Mode E n)
    (ε : Mode → ℝ) (β : ℝ) (g : QuarticVertexLabel Mode → ℂ)
    (externalTime : Fin (2 * E) → ℝ)
    (blockOrder : d.vertexGraph.componentPartition.parts ≃
      Fin (Fintype.card d.vertexGraph.componentPartition.parts)) :
    (∑ order, d.orderedDysonAmplitude ε β g externalTime order) =
      componentExternalOrderSign d blockOrder *
        ∏ B : d.vertexGraph.componentPartition.parts,
          ∑ order, ExternalInsertionWickDiagram.orderedDysonAmplitude
            (d.componentOrderedDiagram B) ε β g (d.componentExternalTime externalTime B) order := by
  classical
  let size := fun B : d.vertexGraph.componentPartition.parts => (interactionSector B.1).card
  let slots : Fin n ≃ Σ B, Fin (size B) :=
    (Equiv.subtypeUnivEquiv (fun i : Fin n => Finset.mem_univ i)).symm.trans
      ((interactionSectorComponentEquiv d.vertexGraph).trans
        (Equiv.sigmaCongrRight fun B => ((interactionSector B.1).orderIsoOfFin rfl).symm.toEquiv))
  refine sum_order_orderedSimplexIntegral_eq_mul_prod_sum_familyOrders
    (fun B => Fin (size B)) size (fun B => Fintype.card_fin _)
    (by simpa only [Finset.card_univ, Fintype.card_fin] using sum_interactionSector_card_eq d.vertexGraph)
    slots β
    (fun order τ => d.dysonFixedTimeAmplitude ε β g externalTime (τ ∘ order.symm))
    (fun B order τ => ExternalInsertionWickDiagram.dysonFixedTimeAmplitude
      (d.componentOrderedDiagram B) ε β g (d.componentExternalTime externalTime B) (τ ∘ order.symm))
    (componentExternalOrderSign d blockOrder) ?_ ?_
  · intro orders shuffle
    funext τ
    rw [d.dysonFixedTimeAmplitude_eq_componentExternalOrderSign_mul_prod_components
      ε β g externalTime _ blockOrder]
    apply congrArg (componentExternalOrderSign d blockOrder * ·)
    unfold FamilySlotShuffleTo.ambientIntegrand
    refine Finset.prod_congr rfl (fun B _ => ?_)
    apply congrArg (ExternalInsertionWickDiagram.dysonFixedTimeAmplitude
      (d.componentOrderedDiagram B) ε β g (d.componentExternalTime externalTime B))
    funext j
    have h := assembleFamilyOrderOfSize_symm_apply (fun B => Fin (size B)) size slots orders
      shuffle B ((orders B).symm j)
    rw [Equiv.apply_symm_apply] at h
    exact congrArg τ h
  · intro B order
    exact (ExternalInsertionWickDiagram.measurableLocallyBounded_dysonFixedTimeAmplitude
      (d.componentOrderedDiagram B) ε β g (d.componentExternalTime externalTime B)
      ).comp_finCoordinateSelection order.symm

end Fermionic
end SecondQuantization
