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
normalized endpoints preserves their actual orientation. Both factors use mixed atomic positions; the
ordered vacuum representation is recovered on its time chamber.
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

/-- The ordered quartic legs are precisely the canonical atomic legs of a diagram
with no external insertions. -/
private def orderedQuarticVacuumLegEquiv (k : ℕ) :
    Lex (Σ _ : Fin k, Fin 4) ≃ OrderedExternalInsertionLeg 0 k where
  toFun p := Sum.inr (⟨p.1, Finset.mem_univ _⟩, p.2)
  invFun p := match p with
    | Sum.inl e => Fin.elim0 e
    | Sum.inr (v, l) => toLex ⟨v.1, l⟩
  left_inv := by rintro ⟨v, l⟩; rfl
  right_inv := by
    rintro (e | ⟨v, l⟩)
    · exact e.elim0
    · rfl

/-- Regard ordered quartic vacuum data as a diagram with zero external legs. The
pairing is transported through the canonical incident-vertex leg equivalence. -/
noncomputable def ExternalInsertionWickDiagram.ofOrderedVacuum {k : ℕ}
    (x : VertexDiagram.OrderedData (fun _ : QuarticVertexLabel Mode => Fin 4) k) :
    ExternalInsertionWickDiagram Mode 0 k :=
  ExternalInsertionDiagram.ofData (Fin.elim0 : Fin 0 → Common.FieldLabel Mode)
    (fun v => x.1 v.1)
    (x.2.transport ((externalInsertionLegEquiv 0 (Finset.univ : Finset (Fin k))).trans
      (orderedQuarticVacuumLegEquiv k).symm))

private noncomputable def orderedQuarticVacuumMixedPositionEquiv {k : ℕ}
    (σ : Fin k → ℝ) : Lex (Σ _ : Fin k, Fin 4) ≃ Fin (2 * (2 * k)) :=
  (orderedQuarticVacuumLegEquiv k).trans
    (externalInsertionMixedTimeOrderedAtomicLegEquiv (E := 0)
      (Fin.elim0 : Fin 0 → ℝ) σ).symm

private theorem orderedQuarticVacuum_pairingInMixedOrder {k : ℕ}
    (x : VertexDiagram.OrderedData (fun _ : QuarticVertexLabel Mode => Fin 4) k)
    (σ : Fin k → ℝ) :
    (ExternalInsertionWickDiagram.ofOrderedVacuum x).pairingInMixedOrder
        (Fin.elim0 : Fin 0 → ℝ) σ =
      x.2.transport (orderedQuarticVacuumMixedPositionEquiv σ).symm := by
  simp only [ExternalInsertionWickDiagram.ofOrderedVacuum,
    ExternalInsertionDiagram.pairingInMixedOrder, ExternalInsertionDiagram.ofData_pairing,
    PairingOn.transport_trans]
  congr 1
  apply Equiv.ext
  intro p
  change (orderedQuarticVacuumLegEquiv k).symm
      (externalInsertionLegEquiv 0 (Finset.univ : Finset (Fin k))
        (externalInsertionMixedTimeAmbientPositionEquiv (Fin.elim0 : Fin 0 → ℝ) σ p)) =
    (orderedQuarticVacuumLegEquiv k).symm
      (externalInsertionMixedTimeOrderedAtomicLegEquiv (Fin.elim0 : Fin 0 → ℝ) σ p)
  rw [externalInsertionLegEquiv_mixedTimeAmbientPositionEquiv]

private theorem orderedQuarticVacuumMixedPositionEquiv_strictMono {k : ℕ}
    (σ : Fin k → ℝ) (hσ : StrictAnti σ) :
    StrictMono (orderedQuarticVacuumMixedPositionEquiv σ) := by
  let e := FiniteIndex.evenBlockLexEquiv 2 k
  have he := FiniteIndex.evenBlockLexEquiv_strictMono 2 k
  intro a b hab
  obtain ⟨a, rfl⟩ := e.surjective a
  obtain ⟨b, rfl⟩ := e.surjective b
  exact externalInsertionMixedTimeOrderedAtomicLegPosition_zero_strictMono_of_strictAnti
    σ hσ (he.lt_iff_lt.mp hab)

private theorem orderedQuarticVacuum_vertexWeight {k : ℕ}
    (x : VertexDiagram.OrderedData (fun _ : QuarticVertexLabel Mode => Fin 4) k)
    (g : QuarticVertexLabel Mode → ℂ) :
    (ExternalInsertionWickDiagram.ofOrderedVacuum x).vertexWeight g =
      ∏ q : Fin k, g (x.1 q) := by
  exact Equiv.prod_comp
    (Equiv.subtypeUnivEquiv (fun q : Fin k => Finset.mem_univ q))
    (fun q => g (x.1 q))

private theorem externalInsertionMixedAtomicOrderSign_zero {k : ℕ} (σ : Fin k → ℝ) :
    externalInsertionMixedAtomicOrderSign (E := 0) (Fin.elim0 : Fin 0 → ℝ) σ = 1 := by
  simp [externalInsertionMixedAtomicOrderSign,
    externalInsertionStandardToMixedAtomicPositionEquiv_sign]

/-- On the ordered time chamber, the usual oriented vacuum integrand is the
zero-external specialization of the general fixed-time Dyson amplitude. -/
theorem ExternalInsertionWickDiagram.ofOrderedVacuum_dysonFixedTimeAmplitude
    {k : ℕ} (x : VertexDiagram.OrderedData (fun _ : QuarticVertexLabel Mode => Fin 4) k)
    (ε : Mode → ℝ) (β : ℝ) (g : QuarticVertexLabel Mode → ℂ)
    (σ : Fin k → ℝ) (hσ : StrictAnti σ) :
    (ExternalInsertionWickDiagram.ofOrderedVacuum x).dysonFixedTimeAmplitude
        ε β g (Fin.elim0 : Fin 0 → ℝ) σ =
      orderedVacuumDysonIntegrand Common.quarticLocalLeg ε β g x σ := by
  let d := ExternalInsertionWickDiagram.ofOrderedVacuum x
  let e := orderedQuarticVacuumMixedPositionEquiv σ
  let P := d.pairingInMixedOrder (Fin.elim0 : Fin 0 → ℝ) σ
  let K := externalInsertionMixedTimeOrderedAtomicPairValue ε β d.externalLabel
    (Fin.elim0 : Fin 0 → ℝ) d.vertexLabelSequence σ
  have hp : P = x.2.transport e.symm :=
    orderedQuarticVacuum_pairingInMixedOrder x σ
  have hpartner (p : Lex (Σ _ : Fin k, Fin 4)) :
      P.partner (e p) = e (x.2.partner p) := by
    simp only [hp, PairingOn.transport_partner, Equiv.symm_symm, Equiv.symm_apply_apply]
  have hkernel (a b : Lex (Σ _ : Fin k, Fin 4)) :
      K (e a) (e b) =
        grandCanonicalTimedFieldPairContraction ε β 0
          ⟨σ a.1, Common.quarticLocalLeg (x.1 a.1) a.2⟩
          ⟨σ b.1, Common.quarticLocalLeg (x.1 b.1) b.2⟩ := by
    change externalInsertionMixedTimeOrderedAtomicPairValue ε β d.externalLabel
      (Fin.elim0 : Fin 0 → ℝ) d.vertexLabelSequence σ
      (externalInsertionMixedTimeOrderedAtomicLegPosition (Fin.elim0 : Fin 0 → ℝ) σ
        (orderedQuarticVacuumLegEquiv k a))
      (externalInsertionMixedTimeOrderedAtomicLegPosition (Fin.elim0 : Fin 0 → ℝ) σ
        (orderedQuarticVacuumLegEquiv k b)) = _
    simp only [externalInsertionMixedTimeOrderedAtomicPairValue,
      externalInsertionMixedTimeOrderedAtomicFieldFamily,
      externalInsertionMixedTimeOrderedAtomicLegEquiv_position]
    rfl
  have heval : d.mixedPairingValue ε β (Fin.elim0 : Fin 0 → ℝ) σ =
      orderedVacuumPairingEvaluation Common.quarticLocalLeg ε β x σ := by
    rw [ExternalInsertionWickDiagram.mixedPairingValue_eq]
    unfold orderedVacuumPairingEvaluation
    change P.evaluation (P.weight .fermion) K = _
    simpa only [PairingOn.weight, hkernel] using
      (PairingOn.evaluation_pow_crossingCount_eq_of_partnerEquiv_strictMono
        (Common.Statistics.fermion.zetaInt : ℂ) x.2 P e hpartner
        (orderedQuarticVacuumMixedPositionEquiv_strictMono σ hσ) K).symm
  change d.dysonFixedTimeAmplitude ε β g (Fin.elim0 : Fin 0 → ℝ) σ = _
  unfold ExternalInsertionWickDiagram.dysonFixedTimeAmplitude
    ExternalInsertionWickDiagram.fixedTimeAmplitude orderedVacuumDysonIntegrand
  rw [heval, orderedQuarticVacuum_vertexWeight x g,
    externalInsertionMixedAtomicOrderSign_zero, one_mul]
  ring

/-- Both sectors use the same mixed atomic-position evaluation. In particular the
vacuum factor is a zero-external diagram, so no vacuum time chamber is needed. -/
private theorem externalInsertionOfSlotSplit_mixedPairingEvaluation_eq_mul
    (ε : Mode → ℝ) (β : ℝ) {E n : ℕ} (T : Finset (Fin n))
    (ext : ExternalInsertionDiagram (Common.FieldLabel Mode)
      (QuarticVertexLabel Mode) E n T)
    (vac : VertexDiagram (fun _ : QuarticVertexLabel Mode => Fin 4)
      ((Finset.univ : Finset (Fin n)) \ T))
    (externalTime : Fin (2 * E) → ℝ) (σ : Fin n → ℝ) :
    let S := (Finset.univ : Finset (Fin n)) \ T
    let order : Fin S.card ≃ ↥S := (S.orderIsoOfFin rfl).toEquiv
    let f : Fin S.card → Fin n := fun i => (S.orderIsoOfFin rfl i).1
    let fT : Fin T.card → Fin n := fun i => (T.orderIsoOfFin rfl i).1
    let d : ExternalInsertionWickDiagram Mode E n :=
      ExternalInsertionDiagram.ofSlotSplit (Finset.subset_univ T) ext vac
    let dVac := ExternalInsertionWickDiagram.ofOrderedVacuum (VertexDiagram.orderedDataEquiv order vac)
    d.mixedPairingValue ε β externalTime σ =
      ExternalInsertionWickDiagram.mixedPairingValue (ext.slotCongr (standardSlotEquiv T))
        ε β externalTime (σ ∘ fT) *
      dVac.mixedPairingValue ε β (Fin.elim0 : Fin 0 → ℝ) (σ ∘ f) := by
  intro S order f fT d dVac
  let localFixed := (externalInsertionStandardToMixedAtomicPositionEquiv externalTime
      (σ ∘ fT)).symm
  let localPairing : Pairing (2 * T.card + E) := ext.pairing.transport localFixed
  let kernel := externalInsertionMixedTimeOrderedAtomicPairValue ε β
    d.externalLabel externalTime d.vertexLabelSequence σ
  let leftKernel := externalInsertionMixedTimeOrderedAtomicPairValue ε β
    ext.externalLabel externalTime
    (fun v => ext.vertexLabel (T.orderIsoOfFin rfl v)) (σ ∘ fT)
  let R := Fin (2 * (2 * S.card))
  let x := VertexDiagram.orderedDataEquiv order vac
  let e := orderedQuarticVacuumMixedPositionEquiv (σ ∘ f)
  let split := externalInsertionMixedSlotLegSplitting T externalTime σ
  let mixedSplit := (Equiv.sumCongr (Equiv.refl (Fin (2 * (2 * T.card + E)))) e.symm).trans split
  let rightPairing := x.2.transport e.symm
  let rightKernel := externalInsertionMixedTimeOrderedAtomicPairValue ε β
    dVac.externalLabel (Fin.elim0 : Fin 0 → ℝ) dVac.vertexLabelSequence (σ ∘ f)
  have hleftPosition (p : Fin (2 * (2 * T.card + E))) :
      mixedSplit (Sum.inl p) =
        externalInsertionMixedTimeOrderedAtomicLegPosition externalTime σ
          (orderedExternalInsertionLegMap (fun i => i) fT
            (externalInsertionMixedTimeOrderedAtomicLegEquiv externalTime (σ ∘ fT) p)) :=
    externalInsertionMixedSlotLegSplitting_left T externalTime σ p
  have hrightPosition (p : R) :
      mixedSplit (Sum.inr p) =
        externalInsertionMixedTimeOrderedAtomicLegPosition externalTime σ
          (orderedExternalInsertionLegMap (Fin.elim0 : Fin 0 → Fin (2 * E)) f
            (externalInsertionMixedTimeOrderedAtomicLegEquiv
              (Fin.elim0 : Fin 0 → ℝ) (σ ∘ f) p)) := by
    obtain ⟨q, rfl⟩ := e.surjective p
    change split (Sum.inr (e.symm (e q))) = _
    rw [Equiv.symm_apply_apply]
    rw [show split (Sum.inr q) =
      externalInsertionMixedTimeOrderedAtomicLegPosition externalTime σ
        (Sum.inr (⟨f q.1, Finset.mem_univ _⟩, q.2)) from
          externalInsertionSlotLegSplitting_right_orderedMixedPosition T externalTime σ q]
    change _ = externalInsertionMixedTimeOrderedAtomicLegPosition externalTime σ
      (orderedExternalInsertionLegMap (Fin.elim0 : Fin 0 → Fin (2 * E)) f
        (externalInsertionMixedTimeOrderedAtomicLegEquiv (Fin.elim0 : Fin 0 → ℝ)
          (σ ∘ f) (externalInsertionMixedTimeOrderedAtomicLegPosition
            (Fin.elim0 : Fin 0 → ℝ) (σ ∘ f) (orderedQuarticVacuumLegEquiv S.card q))))
    rw [externalInsertionMixedTimeOrderedAtomicLegEquiv_position]
    rfl
  have hleftMono : StrictMono (fun p : Fin (2 * (2 * T.card + E)) =>
      mixedSplit (Sum.inl p)) := by
    intro a b hab
    change mixedSplit (Sum.inl a) < mixedSplit (Sum.inl b)
    rw [hleftPosition a, hleftPosition b]
    exact externalInsertionMixedTimeOrderedAtomicLegPosition_map_strictMono
      (fExternal := fun e => e) (fInteraction := fT)
      strictMono_id (T.orderIsoOfFin rfl).strictMono externalTime σ hab
  have htime : externalTime ∘ (Fin.elim0 : Fin 0 → Fin (2 * E)) =
      (Fin.elim0 : Fin 0 → ℝ) := Subsingleton.elim _ _
  have hrightMono : StrictMono (fun p : R => mixedSplit (Sum.inr p)) := by
    intro a b hab
    change mixedSplit (Sum.inr a) < mixedSplit (Sum.inr b)
    rw [hrightPosition a, hrightPosition b]
    have hm := externalInsertionMixedTimeOrderedAtomicLegPosition_map_strictMono
      (E₁ := 0) (E₂ := E) (m := S.card) (n := n)
      (fExternal := (Fin.elim0 : Fin 0 → Fin (2 * E))) (fInteraction := f)
      (fun a _ _ => a.elim0) (S.orderIsoOfFin rfl).strictMono externalTime σ
    rw [htime] at hm
    exact hm hab
  have hleft : ∀ pr : localPairing.NormalizedPair,
      kernel (mixedSplit (Sum.inl pr.1.1))
        (mixedSplit (Sum.inl pr.1.2)) = leftKernel pr.1.1 pr.1.2 := by
    intro pr
    rw [hleftPosition pr.1.1, hleftPosition pr.1.2]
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
  have hright : ∀ pr : rightPairing.NormalizedPair,
      kernel (mixedSplit (Sum.inr pr.1.1))
        (mixedSplit (Sum.inr pr.1.2)) = rightKernel pr.1.1 pr.1.2 := by
    intro pr
    rw [hrightPosition pr.1.1, hrightPosition pr.1.2]
    have hvertices : d.vertexLabelSequence ∘ f = dVac.vertexLabelSequence := by
      funext v
      let w := S.orderIsoOfFin rfl v
      exact ExternalInsertionDiagram.ofSlotSplit_vertexLabel_of_not_mem
        (Finset.subset_univ T) ext vac
        ⟨w.1, Finset.mem_univ _⟩ (Finset.mem_sdiff.mp w.2).2
    have hlabel : d.externalLabel ∘ (Fin.elim0 : Fin 0 → Fin (2 * E)) =
        dVac.externalLabel := Subsingleton.elim _ _
    let leg := externalInsertionMixedTimeOrderedAtomicLegEquiv
      (Fin.elim0 : Fin 0 → ℝ) (σ ∘ f)
    have hm := externalInsertionMixedTimeOrderedAtomicPairValue_map ε β
      (Fin.elim0 : Fin 0 → Fin (2 * E)) f
      d.externalLabel externalTime d.vertexLabelSequence σ (leg pr.1.1) (leg pr.1.2)
    rw [hlabel, htime, hvertices] at hm
    have hpos (p : R) :
        externalInsertionMixedTimeOrderedAtomicLegPosition (Fin.elim0 : Fin 0 → ℝ)
          (σ ∘ f) (leg p) = p := leg.symm_apply_apply p
    rw [hpos, hpos] at hm
    exact hm
  have hpairing : d.pairingInMixedOrder externalTime σ =
      PairingOn.ofSplit mixedSplit localPairing rightPairing := by
    rw [externalInsertionOfSlotSplit_pairingInMixedOrder_eq_ofSplit_mixedExternal
      T ext vac externalTime σ]
    exact (PairingOn.ofSplit_reindex split localPairing x.2 (Equiv.refl _) e.symm).symm
  have heven := externalInsertionMixedSlotLegSplitting_inversions_mod_two T externalTime σ
  have hsum (i : Fin (2 * (2 * T.card + E))) :
      (∑ j : R, if mixedSplit (Sum.inr j) < mixedSplit (Sum.inl i) then 1 else 0) =
        ∑ j : Lex (Σ _ : Fin S.card, Fin 4),
          if split (Sum.inr j) < split (Sum.inl i) then 1 else 0 := by
    rw [← Equiv.sum_comp e]
    apply Finset.sum_congr rfl
    intro j _
    change (if split (Sum.inr (e.symm (e j))) < split (Sum.inl i) then (1 : ℕ) else 0) = _
    rw [Equiv.symm_apply_apply]
  have heven' : (∑ i : Fin (2 * (2 * T.card + E)), ∑ j : R,
      if mixedSplit (Sum.inr j) < mixedSplit (Sum.inl i) then 1 else 0) % 2 = 0 := by
    simpa only [hsum] using heven
  have h := PairingOn.evaluation_ofSplit_pow_crossingCount_eq_positionInversions_mul
    (Common.Statistics.fermion.zetaInt : ℂ) (by norm_num) mixedSplit localPairing rightPairing
    kernel leftKernel rightKernel hleftMono hrightMono hleft hright
  rw [Common.BlochDeDominicis.zetaInt_pow_eq_of_mod_two_eq Common.Statistics.fermion
    (b := 0) heven', pow_zero, one_mul] at h
  simp only [ExternalInsertionWickDiagram.mixedPairingValue_eq]
  rw [hpairing, ext.supportSlotCongr_pairingInMixedOrder T externalTime σ,
    ExternalInsertionDiagram.slotCongr_externalLabel,
    orderedQuarticVacuum_pairingInMixedOrder]
  exact h

/-- The physical Dyson amplitude factors into two standalone diagrams at arbitrary
times. The vacuum sector is an ordinary external-insertion amplitude with E = 0. -/
theorem externalInsertionOfSlotSplit_dysonFixedTimeAmplitude_eq_standalone_mul_zeroExternal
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
    let dVac := ExternalInsertionWickDiagram.ofOrderedVacuum (VertexDiagram.orderedDataEquiv order vac)
    d.dysonFixedTimeAmplitude ε β g externalTime σ =
      ExternalInsertionWickDiagram.dysonFixedTimeAmplitude
        (ext.slotCongr e) ε β g externalTime (σ ∘ fT) *
      dVac.dysonFixedTimeAmplitude ε β g (Fin.elim0 : Fin 0 → ℝ) (σ ∘ f) := by
  intro S order f fT e d dVac
  have hpair := externalInsertionOfSlotSplit_mixedPairingEvaluation_eq_mul
    ε β T ext vac externalTime σ
  change d.mixedPairingValue ε β externalTime σ =
    (ext.slotCongr e).mixedPairingValue ε β externalTime (σ ∘ fT) *
    dVac.mixedPairingValue ε β (Fin.elim0 : Fin 0 → ℝ) (σ ∘ f) at hpair
  have hsign := externalInsertionMixedAtomicOrderSign_eq_of_externalTimes externalTime σ (σ ∘ fT)
  have hvac : dVac.vertexWeight g = vac.vertexWeight g := by
    rw [vac.vertexWeight_eq_prod_vertexLabel_order g order]
    exact orderedQuarticVacuum_vertexWeight (VertexDiagram.orderedDataEquiv order vac) g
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
  rw [hpair, hsign, externalInsertionMixedAtomicOrderSign_zero,
    ext.slotCongr_vertexWeight e g, hvac, one_mul]
  calc
    _ = ((-1 : ℂ) ^ n * d.vertexWeight g) *
        (externalInsertionMixedAtomicOrderSign externalTime (σ ∘ fT) *
          ((ext.slotCongr e).mixedPairingValue ε β externalTime (σ ∘ fT) *
            dVac.mixedPairingValue ε β (Fin.elim0 : Fin 0 → ℝ) (σ ∘ f))) := by ring
    _ = _ := by rw [hweight]; ring

/-- The ordered vacuum expression is recovered only at the final representation
boundary, when the complementary interaction times are strictly antitone. -/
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
  have h := externalInsertionOfSlotSplit_dysonFixedTimeAmplitude_eq_standalone_mul_zeroExternal
    ε β g T ext vac externalTime σ
  change d.dysonFixedTimeAmplitude ε β g externalTime σ =
    (ext.slotCongr e).dysonFixedTimeAmplitude ε β g externalTime (σ ∘ fT) *
    (ExternalInsertionWickDiagram.ofOrderedVacuum
      (VertexDiagram.orderedDataEquiv order vac)).dysonFixedTimeAmplitude
        ε β g (Fin.elim0 : Fin 0 → ℝ) (σ ∘ f) at h
  rw [ExternalInsertionWickDiagram.ofOrderedVacuum_dysonFixedTimeAmplitude
    _ ε β g _ htime] at h
  unfold orderedVacuumDysonIntegrand at h
  rw [vac.vertexWeight_eq_prod_vertexLabel_order g order]
  exact h

end Fermionic
end SecondQuantization
