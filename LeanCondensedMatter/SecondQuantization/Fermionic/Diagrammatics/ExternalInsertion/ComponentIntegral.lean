import LeanCondensedMatter.Math.Analysis.OrderedSimplex.FamilyShuffle
import LeanCondensedMatter.SecondQuantization.Common.Diagrammatics.ExternalInsertion.Components.InteractionOrder
import LeanCondensedMatter.SecondQuantization.Common.Diagrammatics.ExternalInsertion.Components.BlockConnectivity
import LeanCondensedMatter.SecondQuantization.Common.Diagrammatics.ExternalInsertion.Components.MixedOrderData
import LeanCondensedMatter.SecondQuantization.Fermionic.Diagrammatics.ExternalInsertion.Integral
import LeanCondensedMatter.SecondQuantization.Fermionic.Diagrammatics.ExternalInsertion.ComponentAmplitude
import LeanCondensedMatter.SecondQuantization.Fermionic.Diagrammatics.ExternalInsertion.Amplitude
import LeanCondensedMatter.SecondQuantization.Fermionic.Diagrammatics.ExternalInsertion.ComponentSign

set_option linter.style.header false

/-!
# Ordered-simplex component factorization for external insertions

The fixed-time Dyson amplitude already provides standalone connected-component integrands. This
module consumes their basic ordered-simplex amplitudes and applies the finite-family shuffle theorem to the
component-local integrands. The product of standalone component integrals is recovered after summing
over all order-preserving interleavings of the component-local interaction slots.
-/

namespace SecondQuantization
namespace Fermionic

open Combinatorics
open Common
open scoped BigOperators

variable {Mode : Type*} [LinearOrder Mode] [Fintype Mode]

/-- With external times fixed, interleaving arbitrary local interaction orders
factors the integrated diagram into the external regrouping sign and the
ordered integrals of its connected components. Only interaction vertices are
integrated; no canonical local order is required. -/
theorem ExternalInsertionWickDiagram.sum_componentInteractionOrderShuffle_orderedDysonAmplitude_eq_mul_prod_orderedIntegrals
    {E n : ℕ} (d : ExternalInsertionWickDiagram Mode E n)
    (ε : Mode → ℝ) (β : ℝ) (g : QuarticVertexLabel Mode → ℂ)
    (externalTime : Fin (2 * E) → ℝ)
    (blockOrder : d.vertexGraph.componentPartition.parts ≃
      Fin (Fintype.card d.vertexGraph.componentPartition.parts))
    (orders : d.ComponentInteractionOrders) :
    (∑ shuffle : d.ComponentInteractionOrderShuffle,
      d.orderedDysonAmplitude ε β g externalTime
        (d.assembleInteractionOrder orders shuffle)) =
      componentExternalOrderSign d blockOrder *
        ∏ B : d.vertexGraph.componentPartition.parts,
          intervalIntegral.orderedSimplexIntegral (interactionSector B.1).card β
            (fun τ => ExternalInsertionWickDiagram.dysonFixedTimeAmplitude
              (d.componentOrderedDiagram B) ε β g (d.componentExternalTime externalTime B)
              (fun j => τ ((orders B).symm (d.canonicalComponentInteractionOrders B j)))) := by
  classical
  let size : d.vertexGraph.componentPartition.parts → ℕ :=
    fun B => (interactionSector B.1).card
  let localIntegrand : ∀ B : d.vertexGraph.componentPartition.parts,
      (Fin (size B) → ℝ) → ℂ :=
    fun B τ =>
      ExternalInsertionWickDiagram.dysonFixedTimeAmplitude
        (d.componentOrderedDiagram B) ε β g (d.componentExternalTime externalTime B)
        (fun j => τ ((orders B).symm (d.canonicalComponentInteractionOrders B j)))
  have hfactor (shuffle : d.ComponentInteractionOrderShuffle) :
      (fun τ =>
        d.dysonFixedTimeAmplitude ε β g externalTime
          (fun v => τ ((d.assembleInteractionOrder orders shuffle).symm
            ⟨v, Finset.mem_univ v⟩))) =
        (fun τ => componentExternalOrderSign d blockOrder *
          shuffle.ambientIntegrand localIntegrand τ) := by
    funext τ
    rw [d.dysonFixedTimeAmplitude_eq_componentExternalOrderSign_mul_prod_components
      ε β g externalTime _ blockOrder]
    apply congrArg (fun z : ℂ => componentExternalOrderSign d blockOrder * z)
    unfold FamilySlotShuffleTo.ambientIntegrand
    apply Finset.prod_congr rfl
    intro B _
    congr 1
    funext j
    have h := d.assembleInteractionOrder_symm_apply orders shuffle B
      ((orders B).symm (d.canonicalComponentInteractionOrders B j))
    rw [Equiv.apply_symm_apply] at h
    exact congrArg τ h
  have hlocal (B : d.vertexGraph.componentPartition.parts) :
      intervalIntegral.MeasurableLocallyBounded (localIntegrand B) :=
    (ExternalInsertionWickDiagram.measurableLocallyBounded_dysonFixedTimeAmplitude
      (d.componentOrderedDiagram B) ε β g (d.componentExternalTime externalTime B)
      ).comp_finCoordinateSelection
        (fun j => (orders B).symm (d.canonicalComponentInteractionOrders B j))
  exact FamilySlotShuffleTo.sum_integral_eq_mul_prod size
    (Finset.univ : Finset (Fin n)).card (sum_interactionSector_card_eq d.vertexGraph)
    β localIntegrand _ (componentExternalOrderSign d blockOrder) hfactor hlocal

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
    (∑ order : Fin (Finset.univ : Finset (Fin n)).card ≃
        ↥(Finset.univ : Finset (Fin n)),
      d.orderedDysonAmplitude ε β g externalTime order) =
      componentExternalOrderSign d blockOrder *
        ∏ B : d.vertexGraph.componentPartition.parts,
          ∑ order : Fin (Finset.univ : Finset
              (Fin (interactionSector B.1).card)).card ≃
                ↥(Finset.univ : Finset (Fin (interactionSector B.1).card)),
            ExternalInsertionWickDiagram.orderedDysonAmplitude (d.componentOrderedDiagram B) ε β g
              (d.componentExternalTime externalTime B) order := by
  classical
  rw [sum_order_eq_mul_prod_sum_familyOrders
    (fun B : d.vertexGraph.componentPartition.parts => ↥(interactionSector B.1))
    (fun B => (interactionSector B.1).card)
    (fun B => Fintype.card_coe (interactionSector B.1))
    (interactionSectorComponentEquiv d.vertexGraph)
    (d.orderedDysonAmplitude ε β g externalTime)
    (fun B order => intervalIntegral.orderedSimplexIntegral (interactionSector B.1).card β
      (fun τ => ExternalInsertionWickDiagram.dysonFixedTimeAmplitude
        (d.componentOrderedDiagram B) ε β g (d.componentExternalTime externalTime B)
        (fun j => τ (order.symm (d.canonicalComponentInteractionOrders B j)))))
    (componentExternalOrderSign d blockOrder)
    (fun orders => d.sum_componentInteractionOrderShuffle_orderedDysonAmplitude_eq_mul_prod_orderedIntegrals
      ε β g externalTime blockOrder orders)]
  apply congrArg (fun z : ℂ => componentExternalOrderSign d blockOrder * z)
  apply Finset.prod_congr rfl
  intro B _
  let T := interactionSector B.1
  let m := T.card
  let U : Finset (Fin m) := Finset.univ
  let c : Fin m ≃ ↥T := d.canonicalComponentInteractionOrders B
  let u : ↥U ≃ Fin m := Equiv.subtypeUnivEquiv (fun i : Fin m => Finset.mem_univ i)
  let h : U.card = m := by simp [U]
  let e : (Fin m ≃ ↥T) ≃ (Fin U.card ≃ ↥U) :=
    Equiv.equivCongr (finCongr h.symm) (c.symm.trans u.symm)
  refine Fintype.sum_equiv e _ _ (fun order => ?_)
  unfold ExternalInsertionWickDiagram.orderedDysonAmplitude
  rw [intervalIntegral.orderedSimplexIntegral_cast h β _]
  apply intervalIntegral.orderedSimplexIntegral_congr
  intro τ
  apply congrArg (ExternalInsertionWickDiagram.dysonFixedTimeAmplitude (d.componentOrderedDiagram B)
    ε β g (d.componentExternalTime externalTime B))
  funext j
  apply congrArg τ
  change order.symm (c j) =
    Fin.cast h (Fin.cast h.symm (order.symm (c j)))
  simp

end Fermionic
end SecondQuantization
