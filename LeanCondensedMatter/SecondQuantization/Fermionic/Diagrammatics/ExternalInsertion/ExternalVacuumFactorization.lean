import LeanCondensedMatter.Math.Combinatorics.PerfectPairing.Core
import LeanCondensedMatter.Math.Combinatorics.PerfectPairing.PairEndpoints
import LeanCondensedMatter.Math.Combinatorics.PerfectPairing.SplitNormalizedPairs
import LeanCondensedMatter.SecondQuantization.Common.Diagrammatics.ExternalInsertion.Factorization.SlotSplitMixedSign
import LeanCondensedMatter.SecondQuantization.Fermionic.Diagrammatics.DysonDiagramExpansion.Pairing
import LeanCondensedMatter.SecondQuantization.Fermionic.Diagrammatics.ExternalInsertion.Amplitude
import LeanCondensedMatter.SecondQuantization.Common.Diagrammatics.ExternalInsertion.SlotSplit.SupportStandardization

set_option linter.style.header false

/-!
# External-support and vacuum amplitude factorization

## Pairing transport and factorization for external insertions and a vacuum complement

Thermal pair kernels restrict to the external-support and quartic vacuum sectors. Transporting
normalized endpoints preserves their actual orientation; vacuum order hypotheses are explicit.
The resulting contraction products, crossing weights, and pairing evaluations factor with their
inter-sector signs. Analytic shuffle integrals are proved separately.

## Standalone Dyson factorization of external support and vacuum components

The mixed atomic ordering sign and inter-sector pairing crossings cancel before
Dyson signs and vertex couplings are split. The external-support sector first
factors in local mixed-time pairing coordinates; increasing enumeration of
the supported interaction slots identifies that local factor with a canonical
standalone external-insertion amplitude. Missing ambient interaction slots
introduce neither an extra pairing reindexing nor a fermionic sign.
-/

namespace SecondQuantization
namespace Fermionic

open Combinatorics
open Common

variable {Mode : Type*} [LinearOrder Mode] [Fintype Mode]

/-- The concrete mixed-time free-Gibbs contraction on the external half of an assembled
slot split equals the contraction of its standalone external half. This compares the ordered
endpoints, before normalized pair orientation and crossing signs are transported. -/
private theorem externalInsertionMixedTimeOrderedAtomicPairValue_ofSlotSplit_left
    (ε : Mode → ℝ) (β : ℝ) {E n : ℕ} (T : Finset (Fin n))
    (ext : ExternalInsertionDiagram (Common.FieldLabel Mode)
      (QuarticVertexLabel Mode) E n T)
    (vac : QuarticDiagram (QuarticVertexLabel Mode) n
      ((Finset.univ : Finset (Fin n)) \ T))
    (externalTime : Fin (2 * E) → ℝ) (σ : Fin n → ℝ)
    (a b : Fin (2 * (2 * T.card + E))) :
    let f : Fin T.card → Fin n := fun i => (T.orderIsoOfFin rfl i).1
    let d : ExternalInsertionWickDiagram Mode E n :=
      ExternalInsertionDiagram.ofSlotSplit (Finset.subset_univ T) ext vac
    let leg := externalInsertionMixedTimeOrderedAtomicLegEquiv externalTime (σ ∘ f)
    externalInsertionMixedTimeOrderedAtomicPairValue ε β
        d.externalLabel externalTime d.vertexLabelSequence σ
        (externalInsertionMixedTimeOrderedAtomicLegPosition externalTime σ
          (orderedExternalInsertionLegMap (fun e => e) f (leg a)))
        (externalInsertionMixedTimeOrderedAtomicLegPosition externalTime σ
          (orderedExternalInsertionLegMap (fun e => e) f (leg b))) =
      externalInsertionMixedTimeOrderedAtomicPairValue ε β
        ext.externalLabel externalTime
        (fun v => ext.vertexLabel (T.orderIsoOfFin rfl v)) (σ ∘ f)
        a b := by
  let f : Fin T.card → Fin n := fun i => (T.orderIsoOfFin rfl i).1
  let d : ExternalInsertionWickDiagram Mode E n :=
    ExternalInsertionDiagram.ofSlotSplit (Finset.subset_univ T) ext vac
  have hlabel : d.externalLabel = ext.externalLabel := rfl
  have hvertices :
      d.vertexLabelSequence ∘ f =
        (fun v => ext.vertexLabel (T.orderIsoOfFin rfl v)) := by
    funext v
    exact ExternalInsertionDiagram.ofSlotSplit_vertexLabel_of_mem
      (Finset.subset_univ T) ext vac
      ⟨(T.orderIsoOfFin rfl v).1, Finset.mem_univ _⟩
      (T.orderIsoOfFin rfl v).2
  have hLabelComp :
      d.externalLabel ∘ (fun e : Fin (2 * E) => e) = ext.externalLabel := rfl
  have hTimeComp :
      externalTime ∘ (fun e : Fin (2 * E) => e) = externalTime := rfl
  let leg := externalInsertionMixedTimeOrderedAtomicLegEquiv externalTime (σ ∘ f)
  have hmap :=
    externalInsertionMixedTimeOrderedAtomicPairValue_map
      ε β (fun e : Fin (2 * E) => e) f
      d.externalLabel externalTime d.vertexLabelSequence σ (leg a) (leg b)
  rw [hLabelComp, hTimeComp, hvertices, hlabel] at hmap
  have hpos (p : Fin (2 * (2 * T.card + E))) :
      externalInsertionMixedTimeOrderedAtomicLegPosition externalTime (σ ∘ f) (leg p) = p :=
    leg.symm_apply_apply p
  rw [hpos, hpos] at hmap
  exact hmap


/-- The actual physical mixed-time pairing evaluation splits into its standalone
external-support and ordered-vacuum evaluations, up to the fermionic sign of
the right-before-left inter-sector positions. The external pairing is first
transported into its own mixed-time atomic order; the vacuum vertices are in
a strictly antitone chamber. Neither kernel is assumed symmetric under
reversal of the pair endpoints. -/
theorem externalInsertionOfSlotSplit_mixedPairingEvaluation_eq_positionInversions_mul_of_strictAnti
    (ε : Mode → ℝ) (β : ℝ) {E n : ℕ} (T : Finset (Fin n))
    (ext : ExternalInsertionDiagram (Common.FieldLabel Mode)
      (QuarticVertexLabel Mode) E n T)
    (vac : QuarticDiagram (QuarticVertexLabel Mode) n
      ((Finset.univ : Finset (Fin n)) \ T))
    (externalTime : Fin (2 * E) → ℝ) (σ : Fin n → ℝ) :
    let S := (Finset.univ : Finset (Fin n)) \ T
    let order : QuarticVertexOrder S := (S.orderIsoOfFin rfl).toEquiv
    let f : Fin S.card → Fin n := fun i => (S.orderIsoOfFin rfl i).1
    let fT : Fin T.card → Fin n := fun i => (T.orderIsoOfFin rfl i).1
    let localFixed := (externalInsertionStandardToMixedAtomicPositionEquiv externalTime
        (σ ∘ fun i : Fin T.card => (T.orderIsoOfFin rfl i).1)).symm
    let split :=
      ((Equiv.sumCongr (Equiv.refl (Fin (2 * (2 * T.card + E))))
        (orderedLegToDiagramLeg S order)).trans
        (externalInsertionSlotLegSplitting (E := E) (Finset.subset_univ T))).trans
        (externalInsertionMixedTimeAmbientPositionEquiv externalTime σ).symm
    let mixedSplit :=
      (Equiv.sumCongr localFixed (Equiv.refl (Fin (2 * (2 * S.card))))).trans split
    let localPairing : Pairing (2 * T.card + E) := ext.pairing.transport localFixed
    let d : ExternalInsertionWickDiagram Mode E n :=
      ExternalInsertionDiagram.ofSlotSplit (Finset.subset_univ T) ext vac
    let kernel := externalInsertionMixedTimeOrderedAtomicPairValue ε β
      d.externalLabel externalTime d.vertexLabelSequence σ
    let leftKernel := externalInsertionMixedTimeOrderedAtomicPairValue ε β
      ext.externalLabel externalTime
      (fun v => ext.vertexLabel (T.orderIsoOfFin rfl v)) (σ ∘ fT)
    let rightKernel := flatVertexLegPairValue ε β
      (fun v => vac.vertexLabel (S.orderIsoOfFin rfl v)) (σ ∘ f)
    StrictAnti (σ ∘ f) →
      (d.pairingInMixedOrder externalTime σ).evaluation
          ((d.pairingInMixedOrder externalTime σ).weight Common.Statistics.fermion)
          kernel =
        (Common.Statistics.fermion.zetaInt : ℂ) ^
          (∑ i : Fin (2 * (2 * T.card + E)),
            ∑ j : Fin (2 * (2 * S.card)),
              if mixedSplit (Sum.inr j) < mixedSplit (Sum.inl i) then 1 else 0) *
          (localPairing.evaluation (localPairing.weight Common.Statistics.fermion)
              leftKernel *
            (vac.pairingInOrder order).evaluation
              ((vac.pairingInOrder order).weight Common.Statistics.fermion)
              rightKernel) := by
  intro S order f fT localFixed split mixedSplit localPairing d kernel
    leftKernel rightKernel htime
  have hleftMono :
      StrictMono (fun p : Fin (2 * (2 * T.card + E)) =>
        mixedSplit (Sum.inl p)) :=
    externalInsertionLeftMixedPosition_split_strictMono T externalTime σ
  have hright0 :=
    externalInsertionSlotLegSplitting_right_strictMono_of_localOrder T externalTime σ
      (externalInsertionMixedTimeOrderedAtomicLegPosition_zero_strictMono_of_strictAnti
        (σ ∘ f) htime)
  have hrightMono :
      StrictMono (fun q : Fin (2 * (2 * S.card)) =>
        mixedSplit (Sum.inr q)) := by
    simpa only [mixedSplit, split, Equiv.trans_apply, Equiv.sumCongr_apply,
      Sum.map_inr, Equiv.refl_apply] using hright0
  have hposLeft (p : Fin (2 * (2 * T.card + E))) :
      mixedSplit (Sum.inl p) =
        externalInsertionMixedTimeOrderedAtomicLegPosition externalTime σ
          (orderedExternalInsertionLegMap (fun e => e) fT
            (externalInsertionMixedTimeOrderedAtomicLegEquiv
              externalTime (σ ∘ fT) p)) := by
    apply (externalInsertionMixedTimeAmbientPositionEquiv externalTime σ).injective
    simpa only [mixedSplit, split, Equiv.trans_apply, Equiv.sumCongr_apply,
      Sum.map_inl, Equiv.refl_apply, Equiv.apply_symm_apply] using
        (externalInsertionLeftMixedPosition_fixed T externalTime σ p).symm
  have hposRight (q : Fin (2 * (2 * S.card))) :
      mixedSplit (Sum.inr q) =
        externalInsertionMixedTimeOrderedAtomicLegPosition externalTime σ
          (Sum.inr
            (⟨(order (orderedQuarticLegEquiv S.card q).1).1, Finset.mem_univ _⟩,
              (orderedQuarticLegEquiv S.card q).2)) := by
    simpa only [mixedSplit, split, Equiv.trans_apply, Equiv.sumCongr_apply,
      Sum.map_inr, Equiv.refl_apply] using
        (externalInsertionSlotLegSplitting_right_orderedMixedPosition
          T externalTime σ q)
  have hleft : ∀ pr : localPairing.NormalizedPair,
      kernel (mixedSplit (Sum.inl pr.1.1))
        (mixedSplit (Sum.inl pr.1.2)) = leftKernel pr.1.1 pr.1.2 := by
    intro pr
    rw [hposLeft, hposLeft]
    exact externalInsertionMixedTimeOrderedAtomicPairValue_ofSlotSplit_left
      ε β T ext vac externalTime σ pr.1.1 pr.1.2
  have hright : ∀ pr : (vac.pairingInOrder order).NormalizedPair,
      kernel (mixedSplit (Sum.inr pr.1.1))
        (mixedSplit (Sum.inr pr.1.2)) = rightKernel pr.1.1 pr.1.2 := by
    intro pr
    rw [hposRight, hposRight]
    have hvertices :
        d.vertexLabelSequence ∘ f =
          (fun v => vac.vertexLabel (S.orderIsoOfFin rfl v)) := by
      funext v
      let w := S.orderIsoOfFin rfl v
      exact ExternalInsertionDiagram.ofSlotSplit_vertexLabel_of_not_mem
        (Finset.subset_univ T) ext vac
        ⟨w.1, Finset.mem_univ _⟩ (Finset.mem_sdiff.mp w.2).2
    change externalInsertionMixedTimeOrderedAtomicPairValue ε β
      d.externalLabel externalTime d.vertexLabelSequence σ _ _ =
        flatVertexLegPairValue ε β
          (fun v => vac.vertexLabel (S.orderIsoOfFin rfl v)) (σ ∘ f) pr.1.1 pr.1.2
    rw [← hvertices]
    simp only [externalInsertionMixedTimeOrderedAtomicPairValue,
      externalInsertionMixedTimeOrderedAtomicFieldFamily,
      externalInsertionMixedTimeOrderedAtomicLegEquiv_position,
      flatVertexLegPairValue]
    rfl
  have hpairing :
      d.pairingInMixedOrder externalTime σ =
        PairingOn.ofSplit mixedSplit localPairing (vac.pairingInOrder order) :=
    externalInsertionOfSlotSplit_pairingInMixedOrder_eq_ofSplit_mixedExternal
      T ext vac externalTime σ
  rw [hpairing]
  exact Common.BlochDeDominicis.Pairing.evaluation_ofSplit_eq_positionInversions_mul
    Common.Statistics.fermion mixedSplit localPairing (vac.pairingInOrder order)
    kernel leftKernel rightKernel hleftMono hrightMono hleft hright

/-- The ambient mixed-time permutation sign cancels the inter-sector pairing
crossing sign on a strictly antitone vacuum chamber. The remaining sign is
exactly the genuine external-support local reordering sign; the two standalone
pairing evaluations keep their normalized endpoint orientations. -/
theorem externalInsertionOfSlotSplit_globalSign_mul_mixedPairingEvaluation_eq_localSign_mul
    (ε : Mode → ℝ) (β : ℝ) {E n : ℕ} (T : Finset (Fin n))
    (ext : ExternalInsertionDiagram (Common.FieldLabel Mode)
      (QuarticVertexLabel Mode) E n T)
    (vac : QuarticDiagram (QuarticVertexLabel Mode) n
      ((Finset.univ : Finset (Fin n)) \ T))
    (externalTime : Fin (2 * E) → ℝ) (σ : Fin n → ℝ) :
    let S := (Finset.univ : Finset (Fin n)) \ T
    let order : QuarticVertexOrder S := (S.orderIsoOfFin rfl).toEquiv
    let f : Fin S.card → Fin n := fun i => (S.orderIsoOfFin rfl i).1
    let fT : Fin T.card → Fin n := fun i => (T.orderIsoOfFin rfl i).1
    let localFixed := (externalInsertionStandardToMixedAtomicPositionEquiv externalTime
        (σ ∘ fun i : Fin T.card => (T.orderIsoOfFin rfl i).1)).symm
    let localPairing : Pairing (2 * T.card + E) := ext.pairing.transport localFixed
    let d : ExternalInsertionWickDiagram Mode E n :=
      ExternalInsertionDiagram.ofSlotSplit (Finset.subset_univ T) ext vac
    let kernel := externalInsertionMixedTimeOrderedAtomicPairValue ε β
      d.externalLabel externalTime d.vertexLabelSequence σ
    let leftKernel := externalInsertionMixedTimeOrderedAtomicPairValue ε β
      ext.externalLabel externalTime
      (fun v => ext.vertexLabel (T.orderIsoOfFin rfl v)) (σ ∘ fT)
    let rightKernel := flatVertexLegPairValue ε β
      (fun v => vac.vertexLabel (S.orderIsoOfFin rfl v)) (σ ∘ f)
    StrictAnti (σ ∘ f) →
      (((Equiv.Perm.sign
          (externalInsertionStandardToMixedAtomicPositionEquiv externalTime σ) : ℤ) : ℂ)) *
        (d.pairingInMixedOrder externalTime σ).evaluation
          ((d.pairingInMixedOrder externalTime σ).weight Common.Statistics.fermion)
          kernel =
        (((Equiv.Perm.sign
            (Equiv.sumCongr localFixed (Equiv.refl (Fin (2 * (2 * S.card))))) :
            ℤ) : ℂ)) *
          (localPairing.evaluation (localPairing.weight Common.Statistics.fermion)
              leftKernel *
            (vac.pairingInOrder order).evaluation
              ((vac.pairingInOrder order).weight Common.Statistics.fermion)
              rightKernel) := by
  intro S order f fT localFixed localPairing d kernel leftKernel rightKernel htime
  let split :=
    ((Equiv.sumCongr (Equiv.refl (Fin (2 * (2 * T.card + E))))
      (orderedLegToDiagramLeg S order)).trans
      (externalInsertionSlotLegSplitting (E := E) (Finset.subset_univ T))).trans
      (externalInsertionMixedTimeAmbientPositionEquiv externalTime σ).symm
  let mixedSplit :=
    (Equiv.sumCongr localFixed (Equiv.refl (Fin (2 * (2 * S.card))))).trans split
  let inversions : ℕ :=
    ∑ i : Fin (2 * (2 * T.card + E)),
      ∑ j : Fin (2 * (2 * S.card)),
        if mixedSplit (Sum.inr j) < mixedSplit (Sum.inl i) then 1 else 0
  have hsign :
      (((Equiv.Perm.sign
          (externalInsertionStandardToMixedAtomicPositionEquiv externalTime σ) : ℤ) : ℂ)) *
        (Common.Statistics.fermion.zetaInt : ℂ) ^ inversions =
      (((Equiv.Perm.sign
          (Equiv.sumCongr localFixed (Equiv.refl (Fin (2 * (2 * S.card))))) :
          ℤ) : ℂ)) := by
    have hunits :=
      externalInsertionMixedSplit_global_sign_mul_mixedInversionSign_eq_local
        T externalTime σ htime
    have h := congrArg (fun u : ℤˣ => ((u : ℤ) : ℂ)) hunits
    simpa only [Units.val_mul, Units.val_pow_eq_pow_val, Units.val_neg, Units.val_one,
      Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one,
      Common.Statistics.zetaInt_fermion] using h
  have hpair :
      (d.pairingInMixedOrder externalTime σ).evaluation
          ((d.pairingInMixedOrder externalTime σ).weight Common.Statistics.fermion)
          kernel =
        (Common.Statistics.fermion.zetaInt : ℂ) ^ inversions *
          (localPairing.evaluation (localPairing.weight Common.Statistics.fermion)
              leftKernel *
            (vac.pairingInOrder order).evaluation
              ((vac.pairingInOrder order).weight Common.Statistics.fermion)
              rightKernel) :=
    externalInsertionOfSlotSplit_mixedPairingEvaluation_eq_positionInversions_mul_of_strictAnti
      ε β T ext vac externalTime σ htime
  rw [hpair, ← mul_assoc, hsign]

end Fermionic
end SecondQuantization

namespace SecondQuantization
namespace Fermionic

open Common

variable {Mode : Type*} [LinearOrder Mode] [Fintype Mode]

open Combinatorics

/-- The external-support Dyson factor in a slot split is precisely the Dyson
amplitude of the canonical standalone diagram on its consecutive support slots.
The complementary vacuum sector occurs only in the identity permutation used
to express the local fermionic sign. -/
theorem externalInsertionSupport_dysonFactor_eq_standardizedAmplitude
    (ε : Mode → ℝ) (β : ℝ) (g : QuarticVertexLabel Mode → ℂ)
    {E n : ℕ} (T : Finset (Fin n))
    (ext : ExternalInsertionDiagram (Common.FieldLabel Mode)
      (QuarticVertexLabel Mode) E n T)
    (externalTime : Fin (2 * E) → ℝ) (σ : Fin n → ℝ) :
    let fT : Fin T.card → Fin n := fun i => (T.orderIsoOfFin rfl i).1
    let localFixed :=
      (externalInsertionStandardToMixedAtomicPositionEquiv externalTime (σ ∘ fT)).symm
    let localPairing : Pairing (2 * T.card + E) :=
      ext.pairing.transport localFixed
    let localSign : ℂ :=
      ((Equiv.Perm.sign
        (Equiv.sumCongr localFixed
          (Equiv.refl (Fin (2 * (2 * ((Finset.univ : Finset (Fin n)) \ T).card))))) : ℤ) : ℂ)
    let localKernel := externalInsertionMixedTimeOrderedAtomicPairValue ε β
      ext.externalLabel externalTime
      (fun v => ext.vertexLabel (T.orderIsoOfFin rfl v)) (σ ∘ fT)
    let localValue : ℂ :=
      localPairing.evaluation (localPairing.weight Statistics.fermion) localKernel
    let e : ↥T ≃ ↥(Finset.univ : Finset (Fin T.card)) :=
      (T.orderIsoOfFin rfl).toEquiv.symm.trans
        (Equiv.subtypeUnivEquiv
          (fun i : Fin T.card => Finset.mem_univ i)).symm
    ((-1 : ℂ) ^ T.card * ext.vertexWeight g) * (localSign * localValue) =
      ExternalInsertionWickDiagram.dysonFixedTimeAmplitude (ext.slotCongr e) ε β g externalTime (σ ∘ fT) := by
  intro fT localFixed localPairing localSign localKernel localValue e
  have hpair :
      (ext.slotCongr e).pairingInMixedOrder externalTime (σ ∘ fT) =
        localPairing :=
    ext.supportSlotCongr_pairingInMixedOrder T externalTime σ
  have hvertices :
      (ext.slotCongr e).vertexLabelSequence =
        (fun v => ext.vertexLabel (T.orderIsoOfFin rfl v)) :=
    funext (fun v => rfl)
  have hkernel :
      externalInsertionMixedTimeOrderedAtomicPairValue ε β
          (ext.slotCongr e).externalLabel externalTime
          (ext.slotCongr e).vertexLabelSequence (σ ∘ fT) = localKernel := by
    simp only [localKernel, ExternalInsertionDiagram.slotCongr_externalLabel, hvertices]
  have hvalue :
      ExternalInsertionWickDiagram.mixedPairingValue (ext.slotCongr e) ε β externalTime (σ ∘ fT) =
        localValue := by
    simp only [ExternalInsertionWickDiagram.mixedPairingValue, hpair, hkernel, localValue]
  have hweight : (ext.slotCongr e).vertexWeight g = ext.vertexWeight g :=
    ext.slotCongr_vertexWeight e g
  have hsign :
      localSign = externalInsertionMixedAtomicOrderSign externalTime (σ ∘ fT) := by
    simp only [localSign, externalInsertionMixedAtomicOrderSign, localFixed,
      Equiv.Perm.sign_sumCongr, Equiv.Perm.sign_refl, mul_one, Equiv.Perm.sign_symm]
  unfold ExternalInsertionWickDiagram.dysonFixedTimeAmplitude
    ExternalInsertionWickDiagram.fixedTimeAmplitude
  rw [← hsign, hweight, hvalue]
  ring


/-- Pointwise Dyson factorization with the external-support sector expressed as
a standalone diagram on its canonical consecutive slots. The vacuum factor
retains its increasing complementary slot order and oriented Wick evaluation.
The vacuum-time chamber hypothesis preserves the orientation of the vacuum pairing. -/
theorem externalInsertionOfSlotSplit_dysonFixedTimeAmplitude_eq_standalone_mul_vacuum
    (ε : Mode → ℝ) (β : ℝ) (g : QuarticVertexLabel Mode → ℂ)
    {E n : ℕ} (T : Finset (Fin n))
    (ext : ExternalInsertionDiagram (Common.FieldLabel Mode)
      (QuarticVertexLabel Mode) E n T)
    (vac : QuarticDiagram (QuarticVertexLabel Mode) n
      ((Finset.univ : Finset (Fin n)) \ T))
    (externalTime : Fin (2 * E) → ℝ) (σ : Fin n → ℝ) :
    let S := (Finset.univ : Finset (Fin n)) \ T
    let order : QuarticVertexOrder S := (S.orderIsoOfFin rfl).toEquiv
    let f : Fin S.card → Fin n := fun i => (S.orderIsoOfFin rfl i).1
    let fT : Fin T.card → Fin n := fun i => (T.orderIsoOfFin rfl i).1
    let e : ↥T ≃ ↥(Finset.univ : Finset (Fin T.card)) :=
      (T.orderIsoOfFin rfl).toEquiv.symm.trans
        (Equiv.subtypeUnivEquiv
          (fun i : Fin T.card => Finset.mem_univ i)).symm
    let vacuumKernel := flatVertexLegPairValue ε β
      (fun v => vac.vertexLabel (S.orderIsoOfFin rfl v)) (σ ∘ f)
    let vacuumValue : ℂ :=
      (vac.pairingInOrder order).evaluation
        ((vac.pairingInOrder order).weight Statistics.fermion) vacuumKernel
    let d : ExternalInsertionWickDiagram Mode E n :=
      ExternalInsertionDiagram.ofSlotSplit (Finset.subset_univ T) ext vac
    StrictAnti (σ ∘ f) →
      d.dysonFixedTimeAmplitude ε β g externalTime σ =
        ExternalInsertionWickDiagram.dysonFixedTimeAmplitude
          (ext.slotCongr e) ε β g externalTime (σ ∘ fT) *
        (((-1 : ℂ) ^ S.card * vac.vertexWeight g) * vacuumValue) := by
  intro S order f fT e vacuumKernel vacuumValue d htime
  let localFixed :=
    (externalInsertionStandardToMixedAtomicPositionEquiv externalTime (σ ∘ fT)).symm
  let localPairing : Pairing (2 * T.card + E) := ext.pairing.transport localFixed
  let localSign : ℂ :=
    ((Equiv.Perm.sign
      (Equiv.sumCongr localFixed (Equiv.refl (Fin (2 * (2 * S.card))))) : ℤ) : ℂ)
  let localKernel := externalInsertionMixedTimeOrderedAtomicPairValue ε β
    ext.externalLabel externalTime
    (fun v => ext.vertexLabel (T.orderIsoOfFin rfl v)) (σ ∘ fT)
  let localValue : ℂ :=
    localPairing.evaluation (localPairing.weight Statistics.fermion) localKernel
  rw [← externalInsertionSupport_dysonFactor_eq_standardizedAmplitude
    ε β g T ext externalTime σ]
  have hpair :
      externalInsertionMixedAtomicOrderSign externalTime σ *
          d.mixedPairingValue ε β externalTime σ =
        localSign * (localValue * vacuumValue) := by
    simpa only [externalInsertionMixedAtomicOrderSign,
      ExternalInsertionWickDiagram.mixedPairingValue] using
      (externalInsertionOfSlotSplit_globalSign_mul_mixedPairingEvaluation_eq_localSign_mul
        ε β T ext vac externalTime σ htime)
  have hweight :
      (-1 : ℂ) ^ n * d.vertexWeight g =
        ((-1 : ℂ) ^ T.card * ext.vertexWeight g) *
          ((-1 : ℂ) ^ S.card * vac.vertexWeight g) := by
    have hcard : n = T.card + S.card := by
      simpa only [S, Fintype.card_sum, Fintype.card_coe,
        Finset.card_univ, Fintype.card_fin] using
        (Fintype.card_congr
          (Combinatorics.subsetSumSdiffEquiv (Finset.subset_univ T))).symm
    change (-1 : ℂ) ^ n *
      (ExternalInsertionDiagram.ofSlotSplit (Finset.subset_univ T) ext vac).vertexWeight g = _
    have hpow : (-1 : ℂ) ^ n =
        (-1 : ℂ) ^ T.card * (-1 : ℂ) ^ S.card := by
      simpa only [pow_add] using
        (congrArg (fun k : ℕ => (-1 : ℂ) ^ k) hcard)
    rw [hpow, ExternalInsertionDiagram.ofSlotSplit_vertexWeight]
    ring
  change (-1 : ℂ) ^ n *
      (externalInsertionMixedAtomicOrderSign externalTime σ *
        d.vertexWeight g * d.mixedPairingValue ε β externalTime σ) =
    (((-1 : ℂ) ^ T.card * ext.vertexWeight g) * (localSign * localValue)) *
      (((-1 : ℂ) ^ S.card * vac.vertexWeight g) * vacuumValue)
  calc
    _ = ((-1 : ℂ) ^ n * d.vertexWeight g) *
        (externalInsertionMixedAtomicOrderSign externalTime σ *
          d.mixedPairingValue ε β externalTime σ) := by ring
    _ = (((-1 : ℂ) ^ T.card * ext.vertexWeight g) *
          ((-1 : ℂ) ^ S.card * vac.vertexWeight g)) *
        (localSign * (localValue * vacuumValue)) := by
          rw [hweight, hpair]
    _ = _ := by ring

end Fermionic
end SecondQuantization
