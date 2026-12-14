import LeanCondensedMatter.SecondQuantization.Common.Diagrammatics.ExternalInsertion.Pairing.MixedOrder
import LeanCondensedMatter.Math.Combinatorics.PerfectPairing.Core
import LeanCondensedMatter.Math.Combinatorics.PerfectPairing.Restriction
import LeanCondensedMatter.SecondQuantization.Common.Diagrammatics.ExternalInsertion.SlotSplit.VacuumDecomposition
import LeanCondensedMatter.SecondQuantization.Fermionic.ImaginaryTime.MixedTimeOrdering
import LeanCondensedMatter.SecondQuantization.Common.Thermal.BlochDeDominicis.PairingWeight
import LeanCondensedMatter.SecondQuantization.Fermionic.Diagrammatics.DysonDiagramExpansion.OrderedVacuum
import LeanCondensedMatter.SecondQuantization.Fermionic.Diagrammatics.ExternalInsertion.Amplitude
import LeanCondensedMatter.SecondQuantization.Common.Diagrammatics.ExternalInsertion.Core.SlotCongr
import LeanCondensedMatter.Math.Combinatorics.PerfectPairing.VertexDiagram
import LeanCondensedMatter.Math.Combinatorics.FintypeProduct

set_option linter.style.header false

/-!
# External-support and vacuum amplitude factorization

## Pairing transport and factorization for external insertions and a vacuum complement

Thermal pair kernels restrict to the external-support and quartic vacuum sectors. Transporting
normalized endpoints preserves their actual orientation; vacuum order hypotheses are explicit.
The resulting contraction products, crossing weights, and pairing evaluations factor with their
inter-sector signs. Analytic shuffle integrals are proved separately.

## Standalone Dyson factorization of external support and vacuum components

Vacuum event blocks have even inter-sector inversion count, and the mixed atomic
ordering sign depends only on external times. Dyson signs and vertex couplings then split. The external-support sector first
factors in local mixed-time pairing coordinates; increasing enumeration of
the supported interaction slots identifies that local factor with a canonical
standalone external-insertion amplitude. Missing ambient interaction slots
introduce neither an extra pairing reindexing nor a fermionic sign.
-/

namespace SecondQuantization
namespace Fermionic

open Combinatorics
open Common

section MixedSplit

variable {ExternalLabel InternalLabel : Type*} {E N : ℕ}

/-- Canonical mixed-time leg equivalence for an external support and its ordered quartic
complement. The left coordinate is the standalone mixed-time position; the right coordinate
is the lexicographic vertex/local-leg coordinate. -/
private noncomputable def externalInsertionMixedSlotLegSplitting
    {E n : ℕ} (T : Finset (Fin n))
    (externalTime : Fin (2 * E) → ℝ) (σ : Fin n → ℝ) :
    Fin (2 * (2 * T.card + E)) ⊕
      Lex (Σ _ : Fin ((Finset.univ : Finset (Fin n)) \ T).card, Fin 4) ≃
        Fin (2 * (2 * n + E)) :=
  let S := (Finset.univ : Finset (Fin n)) \ T
  let localFixed := (externalInsertionStandardToMixedAtomicPositionEquiv externalTime
    (σ ∘ fun i : Fin T.card => (T.orderIsoOfFin rfl i).1)).symm
  let order : Fin S.card ≃ ↥S := (S.orderIsoOfFin rfl).toEquiv
  let ordered : Lex (Σ _ : Fin S.card, Fin 4) ≃ (Σ _ : ↥S, Fin 4) :=
    ofLex.trans (Equiv.sigmaCongrLeft (β := fun _ : ↥S => Fin 4) order)
  (Equiv.sumCongr localFixed ordered).trans
    ((externalInsertionSlotLegSplitting (E := E) (Finset.subset_univ T)).trans
      (externalInsertionMixedTimeAmbientPositionEquiv externalTime σ).symm)

/-- The increasing vertex order of the vacuum complement gives the exact
ambient mixed-time position of every ordered quartic vacuum leg. -/
private theorem externalInsertionSlotLegSplitting_right_orderedMixedPosition
    {E N : ℕ} (T : Finset (Fin N))
    (externalTime : Fin (2 * E) → ℝ) (σ : Fin N → ℝ)
    (p : Lex (Σ _ : Fin ((Finset.univ : Finset (Fin N)) \ T).card, Fin 4)) :
    let S := (Finset.univ : Finset (Fin N)) \ T
    let order : (Fin S.card ≃ ↥S) := (S.orderIsoOfFin rfl).toEquiv
    let splitting := externalInsertionMixedSlotLegSplitting T externalTime σ
    splitting (Sum.inr p) =
      externalInsertionMixedTimeOrderedAtomicLegPosition externalTime σ
        (Sum.inr
          (⟨(order p.1).1, Finset.mem_univ _⟩, p.2)) := by
  intro S order splitting
  apply (externalInsertionMixedTimeAmbientPositionEquiv externalTime σ).injective
  change (externalInsertionMixedTimeAmbientPositionEquiv externalTime σ)
    ((externalInsertionMixedTimeAmbientPositionEquiv externalTime σ).symm
      (externalInsertionSlotLegSplitting (E := E) (Finset.subset_univ T)
        (Sum.inr ⟨order p.1, p.2⟩))) = _
  rw [Equiv.apply_symm_apply, externalInsertionSlotLegSplitting_right_interaction,
    externalInsertionMixedTimeAmbientPositionEquiv_legPosition]
  rfl

/-- Every vacuum event contributes an even number of inter-sector inversions,
regardless of the times or order of the other events. -/
private theorem externalInsertionMixedSlotLegSplitting_inversions_mod_two
    {E n : ℕ} (T : Finset (Fin n))
    (externalTime : Fin (2 * E) → ℝ) (σ : Fin n → ℝ) :
    let S := (Finset.univ : Finset (Fin n)) \ T
    let split := externalInsertionMixedSlotLegSplitting T externalTime σ
    (∑ i : Fin (2 * (2 * T.card + E)), ∑ j : Lex (Σ _ : Fin S.card, Fin 4),
      if split (Sum.inr j) < split (Sum.inl i) then 1 else 0) % 2 = 0 := by
  classical
  intro S split
  apply Nat.mod_eq_zero_of_dvd
  refine Finset.dvd_sum fun i _ => ?_
  refine Fintype.dvd_sum_equiv_sigma_of_dvd_card
    (ofLex : Lex (Σ _ : Fin S.card, Fin 4) ≃ (Σ _ : Fin S.card, Fin 4))
    _ ?_ (fun _ => by decide)
  rintro ⟨w, k⟩ ⟨w', l⟩ h
  change w = w' at h
  subst w'
  let v := ((S.orderIsoOfFin rfl).toEquiv w).1
  let atomic := externalInsertionMixedTimeOrderedAtomicLegEquiv externalTime σ
  let a := atomic (split (Sum.inl i))
  have hpos (q : Fin 4) :
      split (Sum.inr (toLex ⟨w, q⟩)) =
        externalInsertionMixedTimeOrderedAtomicLegPosition externalTime σ
          (Sum.inr (⟨v, Finset.mem_univ v⟩, q)) :=
    externalInsertionSlotLegSplitting_right_orderedMixedPosition T externalTime σ
      (toLex ⟨w, q⟩)
  have ha : externalInsertionMixedTimeOrderedAtomicLegPosition externalTime σ a =
      split (Sum.inl i) := atomic.symm_apply_apply _
  have hne (q : Fin 4) : a ≠ Sum.inr (⟨v, Finset.mem_univ v⟩, q) := by
    intro hEq
    have hp := congrArg (externalInsertionMixedTimeOrderedAtomicLegPosition externalTime σ) hEq
    rw [ha, ← hpos q] at hp
    cases split.injective hp
  change (if split (Sum.inr (toLex ⟨w, k⟩)) < split (Sum.inl i) then (1 : ℕ) else 0) =
    (if split (Sum.inr (toLex ⟨w, l⟩)) < split (Sum.inl i) then 1 else 0)
  rw [hpos k, hpos l, ← ha]
  simp only [externalInsertionMixedTimeOrderedAtomicLegPosition_interaction_lt_iff
    externalTime σ v a hne k l]

/-- If the standalone vacuum-only mixed ordering preserves the flattened quartic-leg
order, its embedding into the full mixed-time family also preserves that order.
This separates the local vacuum time-chamber condition from arbitrary external event times. -/
private theorem externalInsertionSlotLegSplitting_right_strictMono_of_localOrder
    {E N : ℕ} (T : Finset (Fin N))
    (externalTime : Fin (2 * E) → ℝ) (σ : Fin N → ℝ) :
    let S := (Finset.univ : Finset (Fin N)) \ T
    let f : Fin S.card → Fin N := fun i => (S.orderIsoOfFin rfl i).1
    let splitting := externalInsertionMixedSlotLegSplitting T externalTime σ
    let localPosition : Fin (2 * (2 * S.card)) → Fin (2 * (2 * S.card)) :=
      fun q =>
        externalInsertionMixedTimeOrderedAtomicLegPosition (E := 0)
          (Fin.elim0 : Fin 0 → ℝ) (σ ∘ f)
          (Sum.inr
            (⟨(FiniteIndex.evenBlockEquiv 2 S.card q).1, Finset.mem_univ _⟩,
              (FiniteIndex.evenBlockEquiv 2 S.card q).2))
    StrictMono localPosition →
      StrictMono (fun q : Lex (Σ _ : Fin S.card, Fin 4) => splitting (Sum.inr q)) := by
  intro S f splitting localPosition hlocal
  let e := FiniteIndex.evenBlockLexEquiv 2 S.card
  have he : StrictMono e := FiniteIndex.evenBlockLexEquiv_strictMono 2 S.card
  have hzero :
      externalTime ∘ (Fin.elim0 : Fin 0 → Fin (2 * E)) =
        (Fin.elim0 : Fin 0 → ℝ) := Subsingleton.elim _ _
  have hembed :=
    externalInsertionMixedTimeOrderedAtomicLegPosition_map_strictMono
      (E₁ := 0) (E₂ := E) (m := S.card) (n := N)
      (fExternal := (Fin.elim0 : Fin 0 → Fin (2 * E)))
      (fInteraction := f)
      (fun a _ _ => a.elim0)
      (S.orderIsoOfFin rfl).strictMono externalTime σ
  simp only [hzero, Nat.add_zero] at hembed
  have hposition (q : Fin (2 * (2 * S.card))) :
      splitting (Sum.inr (e q)) =
        externalInsertionMixedTimeOrderedAtomicLegPosition externalTime σ
          (orderedExternalInsertionLegMap
            (Fin.elim0 : Fin 0 → Fin (2 * E)) f
            (externalInsertionMixedTimeOrderedAtomicLegEquiv (E := 0)
              (Fin.elim0 : Fin 0 → ℝ) (σ ∘ f) (localPosition q))) := by
    rw [externalInsertionMixedTimeOrderedAtomicLegEquiv_position]
    exact externalInsertionSlotLegSplitting_right_orderedMixedPosition
      T externalTime σ (e q)
  intro p q hpq
  obtain ⟨p, rfl⟩ := e.surjective p
  obtain ⟨q, rfl⟩ := e.surjective q
  change splitting (Sum.inr (e p)) < splitting (Sum.inr (e q))
  rw [hposition p, hposition q]
  exact hembed (hlocal (he.lt_iff_lt.mp hpq))

/-- The left coordinate of the mixed split is the canonical embedding of the
standalone mixed-time leg. -/
private theorem externalInsertionMixedSlotLegSplitting_left
    {E n : ℕ} (T : Finset (Fin n))
    (externalTime : Fin (2 * E) → ℝ) (σ : Fin n → ℝ)
    (p : Fin (2 * (2 * T.card + E))) :
    let f : Fin T.card → Fin n := fun i => (T.orderIsoOfFin rfl i).1
    externalInsertionMixedSlotLegSplitting T externalTime σ (Sum.inl p) =
      externalInsertionMixedTimeOrderedAtomicLegPosition externalTime σ
        (orderedExternalInsertionLegMap (fun e => e) f
          (externalInsertionMixedTimeOrderedAtomicLegEquiv
            externalTime (σ ∘ f) p)) := by
  intro f
  apply (externalInsertionMixedTimeAmbientPositionEquiv externalTime σ).injective
  symm
  simp only [externalInsertionMixedSlotLegSplitting, Equiv.trans_apply,
    Equiv.sumCongr_apply, Sum.map_inl, Equiv.apply_symm_apply]
  let leg := externalInsertionMixedTimeOrderedAtomicLegEquiv externalTime (σ ∘ f) p
  have hcast := congrArg Equiv.symm (externalInsertionLegCongr_standardize (E := E) T)
  have hfixed := congrArg
    (fun e => e ((externalInsertionLegEquiv E
      (Finset.univ : Finset (Fin T.card))).symm leg)) hcast
  change _ = (externalInsertionStandardToMixedAtomicPositionEquiv
    externalTime (σ ∘ f)).symm p at hfixed
  rw [← hfixed, ← externalInsertionLegCongr_symm,
    externalInsertionMixedTimeAmbientPositionEquiv_legPosition]
  simp only [externalInsertionLegCongr, Equiv.trans_apply, Equiv.apply_symm_apply]
  change (externalInsertionLegEquiv E (Finset.univ : Finset (Fin n))).symm
      (orderedExternalInsertionLegMap (fun e => e) f leg) =
    externalInsertionSlotLegSplitting (E := E) (Finset.subset_univ T)
      (Sum.inl ((externalInsertionLegEquiv E T).symm
        ((Equiv.sumCongr (Equiv.refl (Fin (2 * E)))
          ((standardSlotEquiv T).symm.prodCongr (Equiv.refl (Fin 4)))) leg)))
  cases leg with
  | inl e =>
      exact (externalInsertionSlotLegSplitting_external (Finset.subset_univ T) e).symm
  | inr v =>
      rcases v with ⟨v, l⟩
      exact (externalInsertionSlotLegSplitting_left_interaction (E := E)
        (Finset.subset_univ T) (T.orderIsoOfFin rfl v.1) l).symm

/-- Reassemble the mixed-time pairing using the external half's own mixed-time positions
and the vacuum half's dependent ordered legs. -/
private theorem externalInsertionOfSlotSplit_pairingInMixedOrder_eq_ofSplit_mixedExternal
    {E n : ℕ} (T : Finset (Fin n))
    (ext : ExternalInsertionDiagram ExternalLabel InternalLabel E n T)
    (vac : Combinatorics.VertexDiagram (fun _ : InternalLabel => Fin 4)
      ((Finset.univ : Finset (Fin n)) \ T))
    (externalTime : Fin (2 * E) → ℝ) (σ : Fin n → ℝ) :
    let S := (Finset.univ : Finset (Fin n)) \ T
    let order : (Fin S.card ≃ ↥S) := (S.orderIsoOfFin rfl).toEquiv
    let localFixed := (externalInsertionStandardToMixedAtomicPositionEquiv externalTime
        (σ ∘ fun i : Fin T.card => (T.orderIsoOfFin rfl i).1)).symm
    let mixedSplit := externalInsertionMixedSlotLegSplitting T externalTime σ
    (ExternalInsertionDiagram.ofSlotSplit (Finset.subset_univ T) ext vac).pairingInMixedOrder
        externalTime σ =
      PairingOn.ofSplit mixedSplit (ext.pairing.transport localFixed)
        (VertexDiagram.orderedDataEquiv order vac).2 := by
  intro S order localFixed mixedSplit
  let fixed := externalInsertionMixedTimeAmbientPositionEquiv externalTime σ
  let ordered := VertexDiagram.orderedLegEquiv
    (Leg := fun _ : InternalLabel => Fin 4) vac.vertexLabel order
  let ambient := (externalInsertionSlotLegSplitting (E := E) (Finset.subset_univ T)).trans fixed.symm
  simp only [ExternalInsertionDiagram.pairingInMixedOrder, ExternalInsertionDiagram.ofSlotSplit_pairing]
  change (PairingOn.ofSplit (externalInsertionSlotLegSplitting (E := E)
    (Finset.subset_univ T)) ext.pairing vac.pairing).transport fixed =
      PairingOn.ofSplit ((Equiv.sumCongr localFixed ordered).trans ambient)
        (ext.pairing.transport localFixed) (vac.pairing.transport ordered)
  calc
    _ = PairingOn.ofSplit ambient ext.pairing vac.pairing := by
      rw [PairingOn.ofSplit, PairingOn.transport_trans]
      rfl
    _ = _ :=
      (PairingOn.ofSplit_reindex ambient ext.pairing vac.pairing localFixed ordered).symm

end MixedSplit

variable {Mode : Type*} [LinearOrder Mode] [Fintype Mode]

/-- The actual physical mixed-time pairing evaluation splits into its standalone
external-support and ordered-vacuum evaluations without a residual sign.
The external pairing is first
transported into its own mixed-time atomic order; the vacuum vertices are in
a strictly antitone chamber. Neither kernel is assumed symmetric under
reversal of the pair endpoints. -/
private theorem externalInsertionOfSlotSplit_mixedPairingEvaluation_eq_mul_of_strictAnti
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
    let d : ExternalInsertionWickDiagram Mode E n :=
      ExternalInsertionDiagram.ofSlotSplit (Finset.subset_univ T) ext vac
    let kernel := externalInsertionMixedTimeOrderedAtomicPairValue ε β
      d.externalLabel externalTime d.vertexLabelSequence σ
    StrictAnti (σ ∘ f) →
      (d.pairingInMixedOrder externalTime σ).evaluation
          ((d.pairingInMixedOrder externalTime σ).weight Common.Statistics.fermion)
          kernel =
        ExternalInsertionWickDiagram.mixedPairingValue (ext.slotCongr (standardSlotEquiv T))
          ε β externalTime (σ ∘ fT) *
        orderedVacuumPairingEvaluation Common.quarticLocalLeg ε β
          (VertexDiagram.orderedDataEquiv order vac) (σ ∘ f) := by
  intro S order f fT d kernel htime
  let localFixed := (externalInsertionStandardToMixedAtomicPositionEquiv externalTime
      (σ ∘ fun i : Fin T.card => (T.orderIsoOfFin rfl i).1)).symm
  let localPairing : Pairing (2 * T.card + E) := ext.pairing.transport localFixed
  let leftKernel := externalInsertionMixedTimeOrderedAtomicPairValue ε β
    ext.externalLabel externalTime
    (fun v => ext.vertexLabel (T.orderIsoOfFin rfl v)) (σ ∘ fT)
  let mixedSplit := externalInsertionMixedSlotLegSplitting T externalTime σ
  have hleftMono :
      StrictMono (fun p : Fin (2 * (2 * T.card + E)) =>
        mixedSplit (Sum.inl p)) := by
    intro a b hab
    change externalInsertionMixedSlotLegSplitting T externalTime σ (Sum.inl a) <
      externalInsertionMixedSlotLegSplitting T externalTime σ (Sum.inl b)
    rw [externalInsertionMixedSlotLegSplitting_left T externalTime σ a,
      externalInsertionMixedSlotLegSplitting_left T externalTime σ b]
    exact externalInsertionMixedTimeOrderedAtomicLegPosition_map_strictMono
      (fExternal := fun e => e) (fInteraction := fT)
      strictMono_id (T.orderIsoOfFin rfl).strictMono externalTime σ hab
  have hrightMono :
      StrictMono (fun q : Lex (Σ _ : Fin S.card, Fin 4) =>
        mixedSplit (Sum.inr q)) :=
    externalInsertionSlotLegSplitting_right_strictMono_of_localOrder T externalTime σ
      (externalInsertionMixedTimeOrderedAtomicLegPosition_zero_strictMono_of_strictAnti
        (σ ∘ f) htime)
  have hleft : ∀ pr : localPairing.NormalizedPair,
      kernel (mixedSplit (Sum.inl pr.1.1))
        (mixedSplit (Sum.inl pr.1.2)) = leftKernel pr.1.1 pr.1.2 := by
    intro pr
    change kernel (externalInsertionMixedSlotLegSplitting T externalTime σ (Sum.inl pr.1.1))
      (externalInsertionMixedSlotLegSplitting T externalTime σ (Sum.inl pr.1.2)) = _
    rw [externalInsertionMixedSlotLegSplitting_left, externalInsertionMixedSlotLegSplitting_left]
    have hlabel : d.externalLabel = ext.externalLabel := rfl
    have hvertices :
        d.vertexLabelSequence ∘ fT =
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
    let leg := externalInsertionMixedTimeOrderedAtomicLegEquiv externalTime (σ ∘ fT)
    have hmap :=
      externalInsertionMixedTimeOrderedAtomicPairValue_map
        ε β (fun e : Fin (2 * E) => e) fT
        d.externalLabel externalTime d.vertexLabelSequence σ (leg pr.1.1) (leg pr.1.2)
    rw [hLabelComp, hTimeComp, hvertices, hlabel] at hmap
    have hpos (p : Fin (2 * (2 * T.card + E))) :
        externalInsertionMixedTimeOrderedAtomicLegPosition externalTime (σ ∘ fT) (leg p) = p :=
      leg.symm_apply_apply p
    rw [hpos, hpos] at hmap
    exact hmap
  let R := Lex (Σ _ : Fin S.card, Fin 4)
  let x := VertexDiagram.orderedDataEquiv order vac
  let rightKernel : R → R → ℂ := fun a b =>
    grandCanonicalTimedFieldPairContraction ε β 0
      ⟨σ (f a.1), Common.quarticLocalLeg (x.1 a.1) a.2⟩
      ⟨σ (f b.1), Common.quarticLocalLeg (x.1 b.1) b.2⟩
  have hright : ∀ pr : x.2.NormalizedPair,
      kernel (mixedSplit (Sum.inr pr.1.1))
        (mixedSplit (Sum.inr pr.1.2)) = rightKernel pr.1.1 pr.1.2 := by
    intro pr
    change kernel (externalInsertionMixedSlotLegSplitting T externalTime σ (Sum.inr pr.1.1))
      (externalInsertionMixedSlotLegSplitting T externalTime σ (Sum.inr pr.1.2)) = _
    rw [externalInsertionSlotLegSplitting_right_orderedMixedPosition,
      externalInsertionSlotLegSplitting_right_orderedMixedPosition]
    have hvertices :
        d.vertexLabelSequence ∘ f =
          (fun v => vac.vertexLabel (S.orderIsoOfFin rfl v)) := by
      funext v
      let w := S.orderIsoOfFin rfl v
      exact ExternalInsertionDiagram.ofSlotSplit_vertexLabel_of_not_mem
        (Finset.subset_univ T) ext vac
        ⟨w.1, Finset.mem_univ _⟩ (Finset.mem_sdiff.mp w.2).2
    change externalInsertionMixedTimeOrderedAtomicPairValue ε β
      d.externalLabel externalTime d.vertexLabelSequence σ _ _ = _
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
        PairingOn.ofSplit mixedSplit localPairing x.2 :=
    externalInsertionOfSlotSplit_pairingInMixedOrder_eq_ofSplit_mixedExternal
      T ext vac externalTime σ
  rw [hpairing]
  have h := PairingOn.evaluation_ofSplit_pow_crossingCount_eq_positionInversions_mul
    (Common.Statistics.fermion.zetaInt : ℂ) (by norm_num) mixedSplit localPairing x.2 kernel leftKernel rightKernel
    hleftMono hrightMono hleft hright
  have heven := externalInsertionMixedSlotLegSplitting_inversions_mod_two T externalTime σ
  change (∑ i : Fin (2 * (2 * T.card + E)), ∑ j : R,
    if mixedSplit (Sum.inr j) < mixedSplit (Sum.inl i) then 1 else 0) % 2 = 0 at heven
  rw [Common.BlochDeDominicis.zetaInt_pow_eq_of_mod_two_eq Common.Statistics.fermion
    (b := 0) heven, pow_zero, one_mul] at h
  rw [ExternalInsertionWickDiagram.mixedPairingValue_eq,
    ext.supportSlotCongr_pairingInMixedOrder T externalTime σ,
    ExternalInsertionDiagram.slotCongr_externalLabel]
  exact h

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
    let e := standardSlotEquiv T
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
  have hpair :
      d.mixedPairingValue ε β externalTime σ =
        ExternalInsertionWickDiagram.mixedPairingValue (ext.slotCongr e)
          ε β externalTime (σ ∘ fT) * vacuumValue := by
    rw [ExternalInsertionWickDiagram.mixedPairingValue_eq d]
    exact externalInsertionOfSlotSplit_mixedPairingEvaluation_eq_mul_of_strictAnti
      ε β T ext vac externalTime σ htime
  have hsign :
      externalInsertionMixedAtomicOrderSign externalTime σ =
        externalInsertionMixedAtomicOrderSign externalTime (σ ∘ fT) :=
    externalInsertionMixedAtomicOrderSign_eq_of_externalTimes externalTime σ (σ ∘ fT)
  have hweight :
      (-1 : ℂ) ^ n * d.vertexWeight g =
        ((-1 : ℂ) ^ T.card * ext.vertexWeight g) *
          ((-1 : ℂ) ^ S.card * vac.vertexWeight g) := by
    simpa only [ExternalInsertionDiagram.vertexWeight, VertexDiagram.vertexWeight,
      Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_coe,
      Fintype.card_fin] using
      (ExternalInsertionDiagram.ofSlotSplit_vertexWeight
        (Finset.subset_univ T) ext vac (fun q => (-1 : ℂ) * g q))
  unfold ExternalInsertionWickDiagram.dysonFixedTimeAmplitude
    ExternalInsertionWickDiagram.fixedTimeAmplitude
  rw [hpair, hsign, ext.slotCongr_vertexWeight e g]
  calc
    _ = ((-1 : ℂ) ^ n * d.vertexWeight g) *
        (externalInsertionMixedAtomicOrderSign externalTime (σ ∘ fT) *
          (ExternalInsertionWickDiagram.mixedPairingValue (ext.slotCongr e)
            ε β externalTime (σ ∘ fT) * vacuumValue)) := by ring
    _ = _ := by rw [hweight]; ring

end Fermionic
end SecondQuantization
