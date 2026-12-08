import Mathlib.GroupTheory.OrderOfElement
import LeanCondensedMatter.Math.Combinatorics.PerfectPairing.PairEndpoints
import LeanCondensedMatter.SecondQuantization.Common.Diagrammatics.ExternalInsertion.Factorization.MixedComponentShuffle
import LeanCondensedMatter.SecondQuantization.Common.Diagrammatics.ExternalInsertion.Factorization.ComponentShuffleParity
import LeanCondensedMatter.SecondQuantization.Common.Diagrammatics.ExternalInsertion.Pairing.ComponentMixedPairEquiv
import LeanCondensedMatter.Math.Combinatorics.PerfectPairing.CrossingParity
import LeanCondensedMatter.Math.Combinatorics.Shuffle.FamilySlotShuffleInversions
import LeanCondensedMatter.SecondQuantization.Fermionic.Diagrammatics.ExternalInsertion.ComponentSign
import LeanCondensedMatter.SecondQuantization.Fermionic.Diagrammatics.ExternalInsertion.Amplitude
import LeanCondensedMatter.SecondQuantization.Common.Diagrammatics.ExternalInsertion.Components.MixedOrderData

set_option linter.style.header false

/-!
# Component factorization of external-insertion amplitudes

## Component factorization of arbitrary-external mixed pair contractions

The mixed-order component pair equivalence identifies every ambient normalized pair with exactly one
component-local normalized pair. The concrete free-Gibbs pair kernel is local under the corresponding
mixed-position embedding, as shown here by specializing timed-field transport. The canonical
`PairingOn.evaluation_eq_mul_prod_components` theorem then
factors the mixed pairing value into its inter-component exchange sign and local evaluations.
The relative fixed/mixed component shuffle sign then cancels the inter-component exchange sign
when forming the componentwise pairing factorization.

## Component factorization of external-insertion fixed-time amplitudes

The mixed pairing value already factors after multiplying by the relative component-shuffle sign.
The remaining permutation identity compares that relative sign with the ambient and component-local
mixed-time ordering signs. Combining the two identities with the component decomposition of the
quartic vertex product gives the fixed-time amplitude product over connected components.

The residual component external-order sign is the fermionic sign for regrouping the fixed external
insertions by connected component; it cannot in general be dropped.
-/

namespace SecondQuantization
namespace Fermionic

open Combinatorics
open Common
open scoped BigOperators

variable {Mode : Type*}

variable [LinearOrder Mode] [Fintype Mode]

/-- Multiplying the mixed pairing value by the sign that carries fixed component-leg order to
mixed-time component-leg order leaves the fixed external-component sign times the component-local
mixed pairing values. This is a pairing-level identity; it does not assert factorization of the
full fixed-time amplitude. -/
theorem ExternalInsertionWickDiagram.relativeComponentShuffleSign_mul_mixedPairingValue_eq_componentExternalOrderSign_mul_prod_components
    {E n : ℕ}
    (d : ExternalInsertionWickDiagram Mode E n)
    (ε : Mode → ℝ) (β : ℝ)
    (externalTime : Fin (2 * E) → ℝ) (σ : Fin n → ℝ)
    (blockOrder : d.vertexGraph.componentPartition.parts ≃
      Fin (Fintype.card d.vertexGraph.componentPartition.parts)) :
    (((Equiv.Perm.sign (d.relativeComponentShuffle externalTime σ) : ℤ) : ℂ)) *
        d.mixedPairingValue ε β externalTime σ =
      componentExternalOrderSign d blockOrder *
        ∏ B : d.vertexGraph.componentPartition.parts,
          ExternalInsertionWickDiagram.mixedPairingValue (d.componentOrderedDiagram B) ε β
            (d.componentExternalTime externalTime B)
            (d.componentInteractionTime σ B) := by
  classical
  let pairing : PairingOn (Fin (2 * (2 * n + E))) :=
    d.pairingInMixedOrder externalTime σ
  let localPairing (B : d.vertexGraph.componentPartition.parts) :
      PairingOn (Fin (2 * (2 * (interactionSector B.1).card + d.externalPairCount B))) :=
    (d.componentOrderedDiagram B).pairingInMixedOrder
      (d.componentExternalTime externalTime B)
      (d.componentInteractionTime σ B)
  let pairValue :=
    externalInsertionMixedTimeOrderedAtomicPairValue ε β
      d.externalLabel externalTime d.vertexLabelSequence σ
  let localPairValue := fun B : d.vertexGraph.componentPartition.parts =>
    externalInsertionMixedTimeOrderedAtomicPairValue ε β
      (d.componentOrderedDiagram B).externalLabel
      (d.componentExternalTime externalTime B)
      (d.componentOrderedDiagram B).vertexLabelSequence
      (d.componentInteractionTime σ B)
  let fixedShuffle := FamilySlotShuffleTo.castTotalEquiv
    (m := 2 * (2 * (Finset.univ : Finset (Fin n)).card + E))
    (n := 2 * (2 * n + E)) (by simp) d.componentLegShuffle
  let mixedShuffle := d.componentMixedPositionShuffle externalTime σ
  let pairEquiv : (Σ B : d.vertexGraph.componentPartition.parts,
      (localPairing B).NormalizedPair) ≃ pairing.NormalizedPair :=
    d.componentMixedPairEquiv externalTime σ
  let position (B : d.vertexGraph.componentPartition.parts) :
      Fin (2 * (2 * (interactionSector B.1).card + d.externalPairCount B)) →
        Fin (2 * (2 * n + E)) :=
    d.componentMixedPosition externalTime σ B
  have hpair (B : d.vertexGraph.componentPartition.parts) (pr : (localPairing B).NormalizedPair) :
      (pairEquiv ⟨B, pr⟩).1 = (position B pr.1.1, position B pr.1.2) :=
    d.componentMixedPairEquiv_apply externalTime σ B pr
  have hvalue (B : d.vertexGraph.componentPartition.parts) (pr : (localPairing B).NormalizedPair) :
      pairValue (pairEquiv ⟨B, pr⟩).1.1 (pairEquiv ⟨B, pr⟩).1.2 =
        localPairValue B pr.1.1 pr.1.2 := by
      rw [hpair B pr]
      let a := pr.1.1
      let b := pr.1.2
      let fExternal : Fin (2 * d.externalPairCount B) → Fin (2 * E) :=
        fun e => (d.externalSectorOrderIso B e).1
      let fInteraction := fun v =>
        ((interactionSector
          (B : Finset (ExternalInsertionVertex E (Finset.univ : Finset (Fin n))))).orderIsoOfFin
            rfl v).1
      have hExternalLabel :
          d.externalLabel ∘ fExternal = (d.componentOrderedDiagram B).externalLabel := rfl
      have hExternalTime :
          externalTime ∘ fExternal = d.componentExternalTime externalTime B := rfl
      have hVertexLabel :
          d.vertexLabelSequence ∘ fInteraction =
            (d.componentOrderedDiagram B).vertexLabelSequence := rfl
      have hInteractionTime :
          σ ∘ fInteraction = d.componentInteractionTime σ B := rfl
      have h :=
        externalInsertionMixedTimeOrderedAtomicPairValue_map ε β fExternal fInteraction
          d.externalLabel externalTime d.vertexLabelSequence σ
          (externalInsertionMixedTimeOrderedAtomicLegEquiv
            (d.componentExternalTime externalTime B) (d.componentInteractionTime σ B) a)
          (externalInsertionMixedTimeOrderedAtomicLegEquiv
            (d.componentExternalTime externalTime B) (d.componentInteractionTime σ B) b)
      rw [hExternalLabel, hExternalTime, hVertexLabel, hInteractionTime] at h
      simp only [externalInsertionMixedTimeOrderedAtomicLegPosition,
        Equiv.symm_apply_apply] at h
      exact h
  have hmono (B : d.vertexGraph.componentPartition.parts) : StrictMono (position B) :=
    d.componentMixedPosition_strictMono externalTime σ B
  have heval := BlochDeDominicis.PairingOn.evaluation_mul_positionInversions_eq_prod_components
    (ι := ↥d.vertexGraph.componentPartition.parts) (α := Fin (2 * (2 * n + E)))
    (δ := fun B => Fin (2 * (2 * (interactionSector B.1).card + d.externalPairCount B)))
    Common.Statistics.fermion pairing localPairing pairEquiv position
    hmono (fun B pr => hpair B pr)
    blockOrder blockOrder.injective pairValue localPairValue (fun B pr => hvalue B pr)
  have hinv :
      (∑ BC ∈ (Finset.univ : Finset d.vertexGraph.componentPartition.parts).offDiag,
        if blockOrder BC.1 < blockOrder BC.2 then
          ∑ p, ∑ q, if d.componentMixedPosition externalTime σ BC.2 q <
            d.componentMixedPosition externalTime σ BC.1 p then 1 else 0
        else 0) = mixedShuffle.orderedBlockInversionCount blockOrder := by
    unfold FamilySlotShuffleTo.orderedBlockInversionCount
    apply Finset.sum_congr rfl
    intro BC hBC
    rw [mixedShuffle.blockInversionCount_of_ne (Finset.mem_offDiag.mp hBC).2.2] <;> rfl
  dsimp only [position] at heval
  rw [hinv] at heval
  have hfixed := d.componentLegShuffle_orderedBlockInversionCount_mod_two_eq_external blockOrder
  change fixedShuffle.orderedBlockInversionCount blockOrder % 2 =
    d.componentExternalShuffle.orderedBlockInversionCount blockOrder % 2 at hfixed
  change (((Equiv.Perm.sign (fixedShuffle.ambientRelabel mixedShuffle) : ℤ) : ℂ)) * _ = _
  rw [FamilySlotShuffleTo.ambientRelabel_sign_eq_orderedBlockInversionCount_add
    fixedShuffle mixedShuffle blockOrder]
  simp only [Units.val_pow_eq_pow_val, Units.val_neg, Units.val_one,
    Int.cast_pow, Int.cast_neg, Int.cast_one]
  rw [pow_add, mul_assoc,
    pow_eq_pow_of_modEq (n := 2) hfixed (show (-1 : ℂ) ^ 2 = 1 by norm_num)]
  unfold componentExternalOrderSign
  congr 1
  simpa only [Common.Statistics.zetaInt_fermion, Int.cast_neg, Int.cast_one] using heval


end Fermionic
end SecondQuantization

namespace SecondQuantization
namespace Fermionic

open Common
open scoped BigOperators

variable {Mode : Type*}

variable [LinearOrder Mode] [Fintype Mode]

private theorem ExternalInsertionWickDiagram.mixedAtomicOrderSign_mul_mixedPairingValue_eq_components
    {E n : ℕ}
    (d : ExternalInsertionWickDiagram Mode E n)
    (ε : Mode → ℝ) (β : ℝ)
    (externalTime : Fin (2 * E) → ℝ) (σ : Fin n → ℝ)
    (blockOrder : d.vertexGraph.componentPartition.parts ≃
      Fin (Fintype.card d.vertexGraph.componentPartition.parts)) :
    externalInsertionMixedAtomicOrderSign externalTime σ *
        d.mixedPairingValue ε β externalTime σ =
      componentExternalOrderSign d blockOrder *
        ∏ B : d.vertexGraph.componentPartition.parts,
          externalInsertionMixedAtomicOrderSign
              (d.componentExternalTime externalTime B)
              (d.componentInteractionTime σ B) *
            ExternalInsertionWickDiagram.mixedPairingValue (d.componentOrderedDiagram B) ε β
              (d.componentExternalTime externalTime B)
              (d.componentInteractionTime σ B) := by
  classical
  let localSign : d.vertexGraph.componentPartition.parts → ℂ := fun B =>
    externalInsertionMixedAtomicOrderSign
      (d.componentExternalTime externalTime B)
      (d.componentInteractionTime σ B)
  let localValue : d.vertexGraph.componentPartition.parts → ℂ := fun B =>
    ExternalInsertionWickDiagram.mixedPairingValue (d.componentOrderedDiagram B) ε β
      (d.componentExternalTime externalTime B)
      (d.componentInteractionTime σ B)
  let relativeSign : ℂ :=
    ((Equiv.Perm.sign (d.relativeComponentShuffle externalTime σ) : ℤ) : ℂ)
  have hglobalUnits :
      Equiv.Perm.sign
          (externalInsertionStandardToMixedAtomicPositionEquiv externalTime σ) =
        Equiv.Perm.sign (d.relativeComponentShuffle externalTime σ) *
          ∏ B : d.vertexGraph.componentPartition.parts,
            Equiv.Perm.sign
              (externalInsertionStandardToMixedAtomicPositionEquiv
                (d.componentExternalTime externalTime B)
                (d.componentInteractionTime σ B)) := by
    rw [d.relativeComponentShuffle_sign_eq_mixedAtomic_mul_prod_components,
      mul_assoc, Int.units_mul_self, mul_one]
  have hglobal :
      externalInsertionMixedAtomicOrderSign externalTime σ =
        relativeSign * ∏ B, localSign B := by
    have h := congrArg (fun u : ℤˣ => (((u : ℤ) : ℂ))) hglobalUnits
    simpa only [externalInsertionMixedAtomicOrderSign, relativeSign, localSign,
      Units.val_mul, Units.coe_prod, Int.cast_mul, Int.cast_prod] using h
  have hlocal :
      relativeSign * d.mixedPairingValue ε β externalTime σ =
        componentExternalOrderSign d blockOrder * ∏ B, localValue B :=
    d.relativeComponentShuffleSign_mul_mixedPairingValue_eq_componentExternalOrderSign_mul_prod_components
      ε β externalTime σ blockOrder
  change externalInsertionMixedAtomicOrderSign externalTime σ *
      d.mixedPairingValue ε β externalTime σ =
    componentExternalOrderSign d blockOrder *
      ∏ B, localSign B * localValue B
  calc
    _ = (∏ B, localSign B) *
        (relativeSign * d.mixedPairingValue ε β externalTime σ) := by
      rw [hglobal]
      ring
    _ = _ := by
      rw [hlocal, Finset.prod_mul_distrib]
      ring

/-- A fixed-time external-insertion amplitude is the fixed external regrouping sign times the
product of the standalone fixed-time amplitudes of all full connected components. -/
theorem ExternalInsertionWickDiagram.fixedTimeAmplitude_eq_componentExternalOrderSign_mul_prod_components
    {E n : ℕ}
    (d : ExternalInsertionWickDiagram Mode E n)
    (ε : Mode → ℝ) (β : ℝ) (g : QuarticVertexLabel Mode → ℂ)
    (externalTime : Fin (2 * E) → ℝ) (σ : Fin n → ℝ)
    (blockOrder : d.vertexGraph.componentPartition.parts ≃
      Fin (Fintype.card d.vertexGraph.componentPartition.parts)) :
    d.fixedTimeAmplitude ε β g externalTime σ =
      componentExternalOrderSign d blockOrder *
        ∏ B : d.vertexGraph.componentPartition.parts,
          ExternalInsertionWickDiagram.fixedTimeAmplitude (d.componentOrderedDiagram B) ε β g
            (d.componentExternalTime externalTime B)
            (d.componentInteractionTime σ B) := by
  classical
  have horderPairing :=
    d.mixedAtomicOrderSign_mul_mixedPairingValue_eq_components
      ε β externalTime σ blockOrder
  unfold ExternalInsertionWickDiagram.fixedTimeAmplitude
  calc
    _ = d.vertexWeight g *
          (externalInsertionMixedAtomicOrderSign externalTime σ *
            d.mixedPairingValue ε β externalTime σ) := by
      ring
    _ = componentExternalOrderSign d blockOrder *
          ((∏ B : d.vertexGraph.componentPartition.parts,
              (d.componentOrderedDiagram B).vertexWeight g) *
            ∏ B : d.vertexGraph.componentPartition.parts,
              externalInsertionMixedAtomicOrderSign
                  (d.componentExternalTime externalTime B)
                  (d.componentInteractionTime σ B) *
                ExternalInsertionWickDiagram.mixedPairingValue (d.componentOrderedDiagram B) ε β
                  (d.componentExternalTime externalTime B)
                  (d.componentInteractionTime σ B)) := by
      rw [d.vertexWeight_eq_prod_componentOrderedDiagram g, horderPairing]
      ring
    _ = _ := by
      rw [← Finset.prod_mul_distrib]
      apply congrArg (fun z : ℂ => componentExternalOrderSign d blockOrder * z)
      apply Finset.prod_congr rfl
      intro B _
      ring

/-- The Dyson-signed fixed-time amplitude factors into the fixed external regrouping sign and the
product of the standalone Dyson-signed component amplitudes. -/
theorem ExternalInsertionWickDiagram.dysonFixedTimeAmplitude_eq_componentExternalOrderSign_mul_prod_components
    {E n : ℕ}
    (d : ExternalInsertionWickDiagram Mode E n)
    (ε : Mode → ℝ) (β : ℝ) (g : QuarticVertexLabel Mode → ℂ)
    (externalTime : Fin (2 * E) → ℝ) (σ : Fin n → ℝ)
    (blockOrder : d.vertexGraph.componentPartition.parts ≃
      Fin (Fintype.card d.vertexGraph.componentPartition.parts)) :
    d.dysonFixedTimeAmplitude ε β g externalTime σ =
      componentExternalOrderSign d blockOrder *
        ∏ B : d.vertexGraph.componentPartition.parts,
          ExternalInsertionWickDiagram.dysonFixedTimeAmplitude (d.componentOrderedDiagram B) ε β g
            (d.componentExternalTime externalTime B)
            (d.componentInteractionTime σ B) := by
  classical
  have hdyson :
      (-1 : ℂ) ^ n =
        ∏ B : d.vertexGraph.componentPartition.parts,
          (-1 : ℂ) ^ (interactionSector
            (B : Finset (ExternalInsertionVertex E
              (Finset.univ : Finset (Fin n))))).card := by
    have hcount :
        (∑ B : d.vertexGraph.componentPartition.parts,
          (interactionSector
            (B : Finset (ExternalInsertionVertex E
              (Finset.univ : Finset (Fin n))))).card) = n := by
      simpa using (sum_interactionSector_card_eq d.vertexGraph)
    rw [Finset.prod_pow_eq_pow_sum, hcount]
  unfold ExternalInsertionWickDiagram.dysonFixedTimeAmplitude
  rw [d.fixedTimeAmplitude_eq_componentExternalOrderSign_mul_prod_components
    ε β g externalTime σ blockOrder, hdyson, Finset.prod_mul_distrib]
  ring

/-- If all external vertices belong to a single component, the full Dyson
amplitude is its standalone amplitude times the standalone amplitudes of
the vacuum components. This holds at arbitrary time assignments, including
coincident times; no ordered chamber or injectivity assumption is needed. -/
theorem ExternalInsertionWickDiagram.dysonFixedTimeAmplitude_eq_external_mul_prod_vacuum
    {E n : ℕ} (d : ExternalInsertionWickDiagram Mode E n)
    (ε : Mode → ℝ) (β : ℝ) (g : QuarticVertexLabel Mode → ℂ)
    (externalTime : Fin (2 * E) → ℝ) (σ : Fin n → ℝ)
    (anchor : Fin (2 * E))
    (hconnected : AllExternalVerticesConnected d.vertexGraph) :
    let A : d.vertexGraph.componentPartition.parts :=
      ⟨d.vertexGraph.componentBlock (Sum.inl anchor),
        d.vertexGraph.componentBlock_mem_componentPartition (Sum.inl anchor)⟩
    let f := fun B : d.vertexGraph.componentPartition.parts =>
      ExternalInsertionWickDiagram.dysonFixedTimeAmplitude (d.componentOrderedDiagram B)
        ε β g (d.componentExternalTime externalTime B) (d.componentInteractionTime σ B)
    d.dysonFixedTimeAmplitude ε β g externalTime σ =
      f A * (vacuumComponentParts d.vertexGraph).prod f := by
  classical
  intro A f
  let order := Fintype.equivFin d.vertexGraph.componentPartition.parts
  calc
    _ = ∏ B : d.vertexGraph.componentPartition.parts, f B := by
      rw [d.dysonFixedTimeAmplitude_eq_componentExternalOrderSign_mul_prod_components
        ε β g externalTime σ order,
        componentExternalOrderSign_eq_one_of_allExternalVerticesConnected
          d anchor hconnected order, one_mul]
    _ = _ := prod_componentParts_eq_external_mul_prod_vacuum
      d.vertexGraph anchor hconnected f

end Fermionic
end SecondQuantization
