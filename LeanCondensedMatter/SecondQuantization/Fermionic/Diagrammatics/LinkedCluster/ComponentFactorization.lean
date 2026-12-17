import LeanCondensedMatter.Math.Analysis.OrderedSimplex.FamilyShuffle
import LeanCondensedMatter.Math.Combinatorics.Order.Finite
import LeanCondensedMatter.Math.Combinatorics.PerfectPairing.Core
import LeanCondensedMatter.Math.Combinatorics.PerfectPairing.CrossingParity
import LeanCondensedMatter.Math.Combinatorics.Shuffle.FamilyOrderShuffle
import LeanCondensedMatter.Math.Combinatorics.Shuffle.FamilySlotShuffleInversions
import LeanCondensedMatter.SecondQuantization.Common.Diagrammatics.ExternalComponents.Restriction
import LeanCondensedMatter.SecondQuantization.Common.Diagrammatics.ExternalComponents.TimeOrder
import LeanCondensedMatter.SecondQuantization.Common.Diagrammatics.InteractionSector
import LeanCondensedMatter.SecondQuantization.Common.Diagrammatics.LegOrder
import LeanCondensedMatter.SecondQuantization.Common.Diagrammatics.MixedTimePairing
import LeanCondensedMatter.Math.Combinatorics.PerfectPairing.VertexDiagram
import LeanCondensedMatter.SecondQuantization.Fermionic.Diagrammatics.DysonDiagramExpansion.Amplitude
import LeanCondensedMatter.SecondQuantization.Fermionic.Diagrammatics.LinkedCluster.ComponentSign
import LeanCondensedMatter.SecondQuantization.Fermionic.ImaginaryTime.MixedTimeOrdering
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.GroupTheory.OrderOfElement

set_option linter.style.header false

/-!
# Factorization of fermionic diagram amplitudes

Transport each ordered pair to its unique connected component, preserving the
orientation of its endpoints. The relative component shuffle converts the
crossing parity into the residual fermionic sign of regrouping the external
fields. Consequently the fixed-time weight factors at all times, including ties.
Summing over all orders of the supported interaction vertices integrates that
product by the finite-family shuffle identity, retaining empty interaction fibers.
-/

namespace SecondQuantization
namespace Fermionic

open Combinatorics Common
open scoped BigOperators

section FixedTime

variable {Mode : Type*}

variable [LinearOrder Mode] [Fintype Mode]

/-- Multiplying the mixed pairing value by the sign that carries fixed component-leg order to
mixed-time component-leg order leaves the fixed external-component sign times the component-local
mixed pairing values. This is a pairing-level identity; it does not assert factorization of the
full fixed-time amplitude. -/
theorem QuarticWickDiagram.relativeComponentShuffleSign_mul_mixedPairingValue_eq_componentExternalOrderSign_mul_prod_components
    {E n : ℕ}
    (d : QuarticWickDiagram Mode E n)
    (ε : Mode → ℝ) (β : ℝ)
    (externalTime : Fin (2 * E) → ℝ) (σ : Fin n → ℝ)
    (blockOrder : d.vertexGraph.componentPartition.parts ≃
      Fin (Fintype.card d.vertexGraph.componentPartition.parts)) :
    (((Equiv.Perm.sign (d.relativeComponentShuffle externalTime σ) : ℤ) : ℂ)) *
        d.mixedPairingValue ε β externalTime σ =
      componentExternalOrderSign d blockOrder *
        ∏ B : d.vertexGraph.componentPartition.parts,
          QuarticWickDiagram.mixedPairingValue (d.componentOrderedDiagram B) ε β
            (d.componentExternalTime externalTime B)
            (d.componentInteractionTime σ B) := by
  let fixedShuffle :=
    FamilySlotShuffleTo.castTotalEquiv
      (m := 2 * (2 * (Finset.univ : Finset (Fin n)).card + E))
      (n := 2 * (2 * n + E)) (by simp) d.componentLegShuffle
  have hfixed :=
    d.componentLegShuffle_orderedBlockInversionCount_mod_two_eq_external blockOrder
  change fixedShuffle.orderedBlockInversionCount blockOrder % 2 =
    d.componentExternalShuffle.orderedBlockInversionCount blockOrder % 2 at hfixed
  let mixedShuffle := d.componentMixedPositionShuffle externalTime σ
  have hmixed : (d.pairingInMixedOrder externalTime σ).interComponentCrossingCount
      (d.componentMixedPairEquiv externalTime σ) % 2 =
        mixedShuffle.orderedBlockInversionCount blockOrder % 2 := by
    refine (PairingOn.interComponentCrossingCount_mod_two_eq_orderedPositionInversions
      (d.pairingInMixedOrder externalTime σ)
      (d.componentMixedPairEquiv externalTime σ)
      (fun B =>
        ((d.componentOrderedDiagram B).pairingInMixedOrder
          (d.componentExternalTime externalTime B)
          (d.componentInteractionTime σ B)).pairEndpointEquiv)
      (fun B p => mixedShuffle.slotEquiv ⟨B, p⟩)
      (fun B p => Or.inl (by
        apply Prod.ext <;>
          simp [mixedShuffle,
            PairingOn.pairEndpointEquiv_apply, pairEndpointAt,
            d.componentMixedPairEquiv_apply externalTime σ]))
      blockOrder blockOrder.injective).trans ?_
    congr 1
    unfold FamilySlotShuffleTo.orderedBlockInversionCount
    apply Finset.sum_congr rfl
    intro BC hBC
    rw [mixedShuffle.blockInversionCount_of_ne (Finset.mem_offDiag.mp hBC).2.2]
  have hsign :
      (((Equiv.Perm.sign (d.relativeComponentShuffle externalTime σ) : ℤ) : ℂ)) =
        componentExternalOrderSign d blockOrder *
          (Common.Statistics.fermion.zetaInt : ℂ) ^
            mixedShuffle.orderedBlockInversionCount blockOrder := by
    change (((Equiv.Perm.sign (fixedShuffle.ambientRelabel mixedShuffle) : ℤ) : ℂ)) = _
    rw [FamilySlotShuffleTo.ambientRelabel_sign_eq_orderedBlockInversionCount_add
      fixedShuffle mixedShuffle blockOrder]
    simp only [Units.val_pow_eq_pow_val, Units.val_neg, Units.val_one,
      Int.cast_pow, Int.cast_neg, Int.cast_one]
    rw [pow_add, pow_eq_pow_of_modEq (n := 2) hfixed (show (-1 : ℂ) ^ 2 = 1 by norm_num)]
    simp only [componentExternalOrderSign, Common.Statistics.zetaInt_fermion,
      Int.cast_neg, Int.cast_one]
  rw [hsign, mul_assoc]
  apply congrArg (fun z : ℂ => componentExternalOrderSign d blockOrder * z)
  let pairing := d.pairingInMixedOrder externalTime σ
  let localPairing := fun B : d.vertexGraph.componentPartition.parts =>
    (d.componentOrderedDiagram B).pairingInMixedOrder
      (d.componentExternalTime externalTime B)
      (d.componentInteractionTime σ B)
  let pairValue :=
    timeOrderedPairValue ε β
      d.externalLabel externalTime d.vertexLabelSequence σ
  let localPairValue := fun B : d.vertexGraph.componentPartition.parts =>
    timeOrderedPairValue ε β
      (d.componentOrderedDiagram B).externalLabel
      (d.componentExternalTime externalTime B)
      (d.componentOrderedDiagram B).vertexLabelSequence
      (d.componentInteractionTime σ B)
  have hcross : pairing.crossingCount =
      (∑ B, (localPairing B).crossingCount) +
        pairing.interComponentCrossingCount (d.componentMixedPairEquiv externalTime σ) := by
    refine PairingOn.crossingCount_eq_sum_localCrossingCount_add_inter
      pairing localPairing (d.componentMixedPairEquiv externalTime σ)
      (fun B p => mixedShuffle.slotEquiv ⟨B, p⟩)
      mixedShuffle.strictMono ?_
    intro B pr
    rw [d.componentMixedPairEquiv_apply externalTime σ B pr]
  have hparity : pairing.crossingCount % 2 =
      ((∑ B, (localPairing B).crossingCount) +
        mixedShuffle.orderedBlockInversionCount blockOrder) % 2 := by
    rw [hcross]
    exact (Nat.ModEq.refl _).add hmixed
  exact PairingOn.pow_mul_evaluation_pow_crossingCount_eq_prod_components
    (Common.Statistics.fermion.zetaInt : ℂ) (by norm_num)
    pairing localPairing (d.componentMixedPairEquiv externalTime σ)
    (mixedShuffle.orderedBlockInversionCount blockOrder) pairValue localPairValue
    hparity
    (fun B pr => by
      rw [d.componentMixedPairEquiv_apply externalTime σ B pr]
      simp only [VertexDiagram.EvenBlocks.componentMixedPositionShuffle_apply]
      let fExternal : Fin (2 * d.externalPairCount B) → Fin (2 * E) :=
        fun e => ((B.1.toLeft.evenOrderIso (d.externalSector_card_even B)) e).1
      let fInteraction := fun v =>
        ((interactionSector
          (B : Finset ((Fin (2 * E) ⊕ ↥(Finset.univ : Finset (Fin n)))))).orderIsoOfFin
            rfl v).1
      exact timeOrderedPairValue_map
        (E₁ := d.externalPairCount B) ε β fExternal fInteraction
        d.externalLabel externalTime d.vertexLabelSequence σ pr.1.1 pr.1.2)

private theorem QuarticWickDiagram.mixedAtomicOrderSign_mul_mixedPairingValue_eq_components
    {E n : ℕ}
    (d : QuarticWickDiagram Mode E n)
    (ε : Mode → ℝ) (β : ℝ)
    (externalTime : Fin (2 * E) → ℝ) (σ : Fin n → ℝ)
    (blockOrder : d.vertexGraph.componentPartition.parts ≃
      Fin (Fintype.card d.vertexGraph.componentPartition.parts)) :
    sourceOrderSign externalTime σ *
        d.mixedPairingValue ε β externalTime σ =
      componentExternalOrderSign d blockOrder *
        ∏ B : d.vertexGraph.componentPartition.parts,
          sourceOrderSign
              (d.componentExternalTime externalTime B)
              (d.componentInteractionTime σ B) *
            QuarticWickDiagram.mixedPairingValue (d.componentOrderedDiagram B) ε β
              (d.componentExternalTime externalTime B)
              (d.componentInteractionTime σ B) := by
  classical
  let localSign : d.vertexGraph.componentPartition.parts → ℂ := fun B =>
    sourceOrderSign
      (d.componentExternalTime externalTime B)
      (d.componentInteractionTime σ B)
  have hglobalUnits :
      Equiv.Perm.sign
          (legOrderPerm externalTime σ) =
        Equiv.Perm.sign (d.relativeComponentShuffle externalTime σ) *
          ∏ B : d.vertexGraph.componentPartition.parts,
            Equiv.Perm.sign
              (legOrderPerm
                (d.componentExternalTime externalTime B)
                (d.componentInteractionTime σ B)) := by
    rw [d.relativeComponentShuffle_sign_eq_mixedAtomic_mul_prod_components,
      mul_assoc, Int.units_mul_self, mul_one]
  have hglobal :
      sourceOrderSign externalTime σ =
        (((Equiv.Perm.sign (d.relativeComponentShuffle externalTime σ) : ℤ) : ℂ)) *
          ∏ B, localSign B := by
    simpa only [sourceOrderSign, localSign,
      Units.val_mul, Units.coe_prod, Int.cast_mul, Int.cast_prod] using
      congrArg (fun u : ℤˣ => (((u : ℤ) : ℂ))) hglobalUnits
  calc
    _ = (∏ B, localSign B) *
        ((((Equiv.Perm.sign (d.relativeComponentShuffle externalTime σ) : ℤ) : ℂ)) *
          d.mixedPairingValue ε β externalTime σ) := by rw [hglobal]; ring
    _ = _ := by
      rw [d.relativeComponentShuffleSign_mul_mixedPairingValue_eq_componentExternalOrderSign_mul_prod_components
        ε β externalTime σ blockOrder, Finset.prod_mul_distrib]
      ring

/-- The Dyson-signed fixed-time amplitude factors into the fixed external regrouping sign and the
product of the standalone Dyson-signed component amplitudes. -/
theorem QuarticWickDiagram.dysonFixedTimeAmplitude_eq_componentExternalOrderSign_mul_prod_components
    {E n : ℕ}
    (d : QuarticWickDiagram Mode E n)
    (ε : Mode → ℝ) (β : ℝ) (g : QuarticVertexLabel Mode → ℂ)
    (externalTime : Fin (2 * E) → ℝ) (σ : Fin n → ℝ)
    (blockOrder : d.vertexGraph.componentPartition.parts ≃
      Fin (Fintype.card d.vertexGraph.componentPartition.parts)) :
    d.dysonFixedTimeAmplitude ε β g externalTime σ =
      componentExternalOrderSign d blockOrder *
        ∏ B : d.vertexGraph.componentPartition.parts,
          QuarticWickDiagram.dysonFixedTimeAmplitude (d.componentOrderedDiagram B) ε β g
            (d.componentExternalTime externalTime B)
            (d.componentInteractionTime σ B) := by
  classical
  have horderPairing :=
    d.mixedAtomicOrderSign_mul_mixedPairingValue_eq_components ε β externalTime σ blockOrder
  unfold QuarticWickDiagram.dysonFixedTimeAmplitude QuarticWickDiagram.fixedTimeAmplitude
  rw [mul_right_comm, horderPairing, d.vertexWeight_eq_prod_componentOrderedDiagram]
  simp only [Finset.prod_mul_distrib]
  ac_rfl

/-- At arbitrary time assignments, split the connected-component amplitude product into
externally supported and vacuum components. The residual fermionic regrouping sign is
determined entirely by the external sector, even when several components meet it. -/
theorem QuarticWickDiagram.dysonFixedTimeAmplitude_eq_supported_mul_prod_vacuum
    {E n : ℕ} (d : QuarticWickDiagram Mode E n)
    (ε : Mode → ℝ) (β : ℝ) (g : QuarticVertexLabel Mode → ℂ)
    (externalTime : Fin (2 * E) → ℝ) (σ : Fin n → ℝ)
    (blockOrder : d.vertexGraph.componentPartition.parts ≃
      Fin (Fintype.card d.vertexGraph.componentPartition.parts)) :
    let f := fun B : d.vertexGraph.componentPartition.parts =>
      QuarticWickDiagram.dysonFixedTimeAmplitude (d.componentOrderedDiagram B)
        ε β g (d.componentExternalTime externalTime B) (d.componentInteractionTime σ B)
    d.dysonFixedTimeAmplitude ε β g externalTime σ =
      (componentExternalOrderSign d blockOrder *
        (externallySupportedComponentParts d.vertexGraph).prod f) *
        (vacuumComponentParts d.vertexGraph).prod f := by
  intro f
  rw [d.dysonFixedTimeAmplitude_eq_componentExternalOrderSign_mul_prod_components
    ε β g externalTime σ blockOrder, vacuumComponentParts, mul_assoc,
    Finset.prod_mul_prod_compl (externallySupportedComponentParts d.vertexGraph) f]

/-- If all external vertices belong to a single component, the full Dyson
amplitude is its standalone amplitude times the standalone amplitudes of
the vacuum components. This holds at arbitrary time assignments, including
coincident times; no ordered chamber or injectivity assumption is needed. -/
theorem QuarticWickDiagram.dysonFixedTimeAmplitude_eq_external_mul_prod_vacuum
    {E n : ℕ} (d : QuarticWickDiagram Mode E n)
    (ε : Mode → ℝ) (β : ℝ) (g : QuarticVertexLabel Mode → ℂ)
    (externalTime : Fin (2 * E) → ℝ) (σ : Fin n → ℝ)
    (anchor : Fin (2 * E))
    (hconnected : AllExternalVerticesConnected d.vertexGraph) :
    let A : d.vertexGraph.componentPartition.parts :=
      ⟨d.vertexGraph.componentBlock (Sum.inl anchor),
        d.vertexGraph.componentBlock_mem_componentPartition (Sum.inl anchor)⟩
    let f := fun B : d.vertexGraph.componentPartition.parts =>
      QuarticWickDiagram.dysonFixedTimeAmplitude (d.componentOrderedDiagram B)
        ε β g (d.componentExternalTime externalTime B) (d.componentInteractionTime σ B)
    d.dysonFixedTimeAmplitude ε β g externalTime σ =
      f A * (vacuumComponentParts d.vertexGraph).prod f := by
  classical
  intro A f
  let order := Fintype.equivFin d.vertexGraph.componentPartition.parts
  rw [d.dysonFixedTimeAmplitude_eq_supported_mul_prod_vacuum ε β g externalTime σ order,
    componentExternalOrderSign_eq_one_of_allExternalVerticesConnected
      d anchor hconnected order, one_mul,
    (allExternalVerticesConnected_iff_supportedComponentParts_eq_singleton
      d.vertexGraph anchor).mp hconnected, Finset.prod_singleton]

end FixedTime

section Integrated

variable {Mode : Type*} [LinearOrder Mode] [Fintype Mode]

/-- Integrate only the interaction vertices, summing over every order on that
finite support. The full selected-time integral factors into the ordinary
ordered Dyson amplitudes of the actual standardized connected components,
with the external source regrouping sign. No factorial normalization is included. -/
theorem QuarticWickDiagram.sum_orderedDysonAmplitude_eq_mul_prod_componentIntegrals
    {E n : ℕ} (d : QuarticWickDiagram Mode E n)
    (ε : Mode → ℝ) (β : ℝ) (g : QuarticVertexLabel Mode → ℂ)
    (externalTime : Fin (2 * E) → ℝ)
    (blockOrder : d.vertexGraph.componentPartition.parts ≃
      Fin (Fintype.card d.vertexGraph.componentPartition.parts)) :
    (∑ order, d.orderedDysonAmplitude ε β g externalTime order) =
      componentExternalOrderSign d blockOrder *
        ∏ B : d.vertexGraph.componentPartition.parts,
          ∑ order, QuarticWickDiagram.orderedDysonAmplitude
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
    (fun B order τ => QuarticWickDiagram.dysonFixedTimeAmplitude
      (d.componentOrderedDiagram B) ε β g (d.componentExternalTime externalTime B) (τ ∘ order.symm))
    (componentExternalOrderSign d blockOrder) ?_ ?_
  · intro orders shuffle
    funext τ
    rw [d.dysonFixedTimeAmplitude_eq_componentExternalOrderSign_mul_prod_components
      ε β g externalTime _ blockOrder]
    apply congrArg (componentExternalOrderSign d blockOrder * ·)
    unfold FamilySlotShuffleTo.ambientIntegrand
    refine Finset.prod_congr rfl (fun B _ => ?_)
    apply congrArg (QuarticWickDiagram.dysonFixedTimeAmplitude
      (d.componentOrderedDiagram B) ε β g (d.componentExternalTime externalTime B))
    funext j
    have h := assembleFamilyOrderOfSize_symm_apply (fun B => Fin (size B)) size slots orders
      shuffle B ((orders B).symm j)
    rw [Equiv.apply_symm_apply] at h
    exact congrArg τ h
  · intro B order
    exact (QuarticWickDiagram.measurableLocallyBounded_dysonFixedTimeAmplitude
      (d.componentOrderedDiagram B) ε β g (d.componentExternalTime externalTime B)
      ).comp_finCoordinateSelection order.symm

end Integrated

end Fermionic
end SecondQuantization
