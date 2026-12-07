import LeanCondensedMatter.Math.Combinatorics.PerfectPairing.Core
import LeanCondensedMatter.Math.Combinatorics.PerfectPairing.PairEndpoints
import LeanCondensedMatter.Math.Combinatorics.PerfectPairing.Split
import LeanCondensedMatter.SecondQuantization.Common.Diagrammatics.ExternalInsertion.Factorization.SlotSplitMixedSign
import LeanCondensedMatter.SecondQuantization.Fermionic.Diagrammatics.DysonDiagramExpansion.OrderedVacuum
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
    (vac : Combinatorics.VertexDiagram (fun _ : QuarticVertexLabel Mode => Fin 4)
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
private theorem externalInsertionOfSlotSplit_mixedPairingEvaluation_eq_positionInversions_mul_of_strictAnti
    (ε : Mode → ℝ) (β : ℝ) {E n : ℕ} (T : Finset (Fin n))
    (ext : ExternalInsertionDiagram (Common.FieldLabel Mode)
      (QuarticVertexLabel Mode) E n T)
    (vac : Combinatorics.VertexDiagram (fun _ : QuarticVertexLabel Mode => Fin 4)
      ((Finset.univ : Finset (Fin n)) \ T))
    (externalTime : Fin (2 * E) → ℝ) (σ : Fin n → ℝ) :
    let S := (Finset.univ : Finset (Fin n)) \ T
    let order : (Fin S.card ≃ ↥S) := (S.orderIsoOfFin rfl).toEquiv
    let f : Fin S.card → Fin n := fun i => (S.orderIsoOfFin rfl i).1
    let fT : Fin T.card → Fin n := fun i => (T.orderIsoOfFin rfl i).1
    let localFixed := (externalInsertionStandardToMixedAtomicPositionEquiv externalTime
        (σ ∘ fun i : Fin T.card => (T.orderIsoOfFin rfl i).1)).symm
    let split :=
      ((Equiv.sumCongr (Equiv.refl (Fin (2 * (2 * T.card + E))))
        (FiniteIndex.evenBlockReindex 2 S order)).trans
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
            orderedVacuumPairingEvaluation Common.quarticLocalLeg ε β
              (VertexDiagram.orderedDataEquiv order vac) (σ ∘ f)) := by
  intro S order f fT localFixed split mixedSplit localPairing d kernel
    leftKernel htime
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
            (⟨(order (FiniteIndex.evenBlockEquiv 2 S.card q).1).1, Finset.mem_univ _⟩,
              (FiniteIndex.evenBlockEquiv 2 S.card q).2)) := by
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
  let R := Lex (Σ _ : Fin S.card, Fin 4)
  let e : Fin (2 * (2 * S.card)) ≃ R :=
    (FiniteIndex.evenBlockEquiv 2 S.card).trans
      ((Equiv.sigmaEquivProd (Fin S.card) (Fin 4)).symm.trans toLex)
  have he : StrictMono e := by
    intro p q hpq
    change Sigma.Lex (· < ·) (fun _ : Fin S.card => (· < ·))
      (⟨(FiniteIndex.evenBlockEquiv 2 S.card p).1, (FiniteIndex.evenBlockEquiv 2 S.card p).2⟩ : Σ _ : Fin S.card, Fin 4)
      (⟨(FiniteIndex.evenBlockEquiv 2 S.card q).1, (FiniteIndex.evenBlockEquiv 2 S.card q).2⟩ : Σ _ : Fin S.card, Fin 4)
    rcases (FiniteIndex.blockEquiv_lt_iff
      (by ring : 2 * (2 * S.card) = S.card * (2 * 2)) p q).1 hpq with h | ⟨h, hl⟩
    · exact Sigma.Lex.left _ _ h
    · change (FiniteIndex.evenBlockEquiv 2 S.card p).1 = (FiniteIndex.evenBlockEquiv 2 S.card q).1 at h
      rw [h]
      exact Sigma.Lex.right _ _ hl
  let x := VertexDiagram.orderedDataEquiv order vac
  let rightKernel : R → R → ℂ := fun a b =>
    grandCanonicalTimedFieldPairContraction ε β 0
      ⟨σ (f a.1), Common.quarticLocalLeg (x.1 a.1) a.2⟩
      ⟨σ (f b.1), Common.quarticLocalLeg (x.1 b.1) b.2⟩
  let depSplit := (Equiv.sumCongr (Equiv.refl (Fin (2 * (2 * T.card + E)))) e.symm).trans mixedSplit
  have hmono : StrictMono (fun j : R => depSplit (Sum.inr j)) := by
    intro a b hab
    apply hrightMono
    apply he.lt_iff_lt.mp
    simpa only [Equiv.apply_symm_apply] using hab
  have hright : ∀ pr : x.2.NormalizedPair,
      kernel (depSplit (Sum.inr pr.1.1))
        (depSplit (Sum.inr pr.1.2)) = rightKernel pr.1.1 pr.1.2 := by
    intro pr
    change kernel (mixedSplit (Sum.inr (e.symm pr.1.1)))
      (mixedSplit (Sum.inr (e.symm pr.1.2))) = _
    rw [hposRight, hposRight]
    have hvertices :
        d.vertexLabelSequence ∘ f =
          (fun v => vac.vertexLabel (S.orderIsoOfFin rfl v)) := by
      funext v
      let w := S.orderIsoOfFin rfl v
      exact ExternalInsertionDiagram.ofSlotSplit_vertexLabel_of_not_mem
        (Finset.subset_univ T) ext vac
        ⟨w.1, Finset.mem_univ _⟩ (Finset.mem_sdiff.mp w.2).2
    have hcoord (z : R) : FiniteIndex.evenBlockEquiv 2 S.card (e.symm z) = (z.1, z.2) := by
      have hz := e.apply_symm_apply z
      exact congrArg (fun p : R => (p.1, p.2)) hz
    change externalInsertionMixedTimeOrderedAtomicPairValue ε β
      d.externalLabel externalTime d.vertexLabelSequence σ _ _ = _
    rw [hcoord, hcoord]
    simp only [externalInsertionMixedTimeOrderedAtomicPairValue,
      externalInsertionMixedTimeOrderedAtomicFieldFamily,
      externalInsertionMixedTimeOrderedAtomicLegEquiv_position, rightKernel]
    change grandCanonicalTimedFieldPairContraction ε β 0
      ⟨σ (f pr.1.1.1), Common.quarticLocalLeg ((d.vertexLabelSequence ∘ f) pr.1.1.1) pr.1.1.2⟩
      ⟨σ (f pr.1.2.1), Common.quarticLocalLeg ((d.vertexLabelSequence ∘ f) pr.1.2.1) pr.1.2.2⟩ = _
    rw [hvertices]
    rfl
  have hpairing :
      d.pairingInMixedOrder externalTime σ =
        PairingOn.ofSplit depSplit localPairing x.2 := by
    rw [externalInsertionOfSlotSplit_pairingInMixedOrder_eq_ofSplit_mixedExternal
      T ext vac externalTime σ]
    have htransport : (vac.pairingInOrder 2 order).transport e.symm = x.2 := by
      change (x.2.transport e).transport e.symm = x.2
      apply PairingOn.ext
      apply Equiv.ext
      intro j
      simp only [PairingOn.transport_partner, Equiv.symm_symm,
        Equiv.apply_symm_apply, Equiv.symm_apply_apply]
    have hlocal : localPairing.transport (Equiv.refl _) = localPairing := by
      apply PairingOn.ext
      apply Equiv.ext
      intro j
      rfl
    have h := PairingOn.ofSplit_reindex mixedSplit localPairing (vac.pairingInOrder 2 order)
      (Equiv.refl _) e.symm
    rw [htransport, hlocal] at h
    exact h.symm
  rw [hpairing]
  have h := Common.BlochDeDominicis.PairingOn.evaluation_ofSplit_eq_positionInversions_mul
    Common.Statistics.fermion depSplit localPairing x.2 kernel leftKernel rightKernel
    hleftMono hmono hleft hright
  have hinversions (i : Fin (2 * (2 * T.card + E))) :
      (∑ j : R, if depSplit (Sum.inr j) < depSplit (Sum.inl i) then 1 else 0 : ℕ) =
        ∑ j : Fin (2 * (2 * S.card)),
          if mixedSplit (Sum.inr j) < mixedSplit (Sum.inl i) then 1 else 0 := by
    exact Equiv.sum_comp e.symm (fun j : Fin (2 * (2 * S.card)) =>
      if mixedSplit (Sum.inr j) < mixedSplit (Sum.inl i) then (1 : ℕ) else 0)
  simp_rw [hinversions] at h
  exact h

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
    (vac : Combinatorics.VertexDiagram (fun _ : QuarticVertexLabel Mode => Fin 4)
      ((Finset.univ : Finset (Fin n)) \ T))
    (externalTime : Fin (2 * E) → ℝ) (σ : Fin n → ℝ) :
    let S := (Finset.univ : Finset (Fin n)) \ T
    let order : (Fin S.card ≃ ↥S) := (S.orderIsoOfFin rfl).toEquiv
    let f : Fin S.card → Fin n := fun i => (S.orderIsoOfFin rfl i).1
    let fT : Fin T.card → Fin n := fun i => (T.orderIsoOfFin rfl i).1
    let e : ↥T ≃ ↥(Finset.univ : Finset (Fin T.card)) :=
      (T.orderIsoOfFin rfl).toEquiv.symm.trans
        (Equiv.subtypeUnivEquiv
          (fun i : Fin T.card => Finset.mem_univ i)).symm
    let d : ExternalInsertionWickDiagram Mode E n :=
      ExternalInsertionDiagram.ofSlotSplit (Finset.subset_univ T) ext vac
    StrictAnti (σ ∘ f) →
      d.dysonFixedTimeAmplitude ε β g externalTime σ =
        ExternalInsertionWickDiagram.dysonFixedTimeAmplitude
          (ext.slotCongr e) ε β g externalTime (σ ∘ fT) *
        (((-1 : ℂ) ^ S.card * vac.vertexWeight g) *
          orderedVacuumPairingEvaluation Common.quarticLocalLeg ε β
            (VertexDiagram.orderedDataEquiv order vac) (σ ∘ f)) := by
  intro S order f fT e d htime
  let vacuumValue := orderedVacuumPairingEvaluation Common.quarticLocalLeg ε β
    (VertexDiagram.orderedDataEquiv order vac) (σ ∘ f)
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
    let kernel := externalInsertionMixedTimeOrderedAtomicPairValue ε β
      d.externalLabel externalTime d.vertexLabelSequence σ
    let leftKernel := localKernel
    change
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
            vacuumValue)
    let split :=
      ((Equiv.sumCongr (Equiv.refl (Fin (2 * (2 * T.card + E))))
        (FiniteIndex.evenBlockReindex 2 S order)).trans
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
    have hpairingEval :
        (d.pairingInMixedOrder externalTime σ).evaluation
            ((d.pairingInMixedOrder externalTime σ).weight Common.Statistics.fermion)
            kernel =
          (Common.Statistics.fermion.zetaInt : ℂ) ^ inversions *
            (localPairing.evaluation (localPairing.weight Common.Statistics.fermion)
                leftKernel *
              vacuumValue) :=
      externalInsertionOfSlotSplit_mixedPairingEvaluation_eq_positionInversions_mul_of_strictAnti
        ε β T ext vac externalTime σ htime
    rw [hpairingEval, ← mul_assoc, hsign]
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
