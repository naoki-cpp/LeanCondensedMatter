import LeanCondensedMatter.SecondQuantization.Common.Diagrammatics.ExternalInsertion.Pairing.MixedOrder
import LeanCondensedMatter.Math.Combinatorics.PerfectPairing.Core
import LeanCondensedMatter.Math.Combinatorics.PerfectPairing.Crossing
import LeanCondensedMatter.Math.Combinatorics.PerfectPairing.Restriction
import LeanCondensedMatter.SecondQuantization.Common.Diagrammatics.ExternalInsertion.Components.SupportFiber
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

private noncomputable def orderedQuarticVacuumMixedPositionEquiv {k : ℕ}
    (σ : Fin k → ℝ) : Lex (Σ _ : Fin k, Fin 4) ≃ Fin (2 * (2 * k)) :=
  (orderedQuarticVacuumLegEquiv k).trans
    (externalInsertionMixedTimeOrderedAtomicLegEquiv (E := 0)
      (Fin.elim0 : Fin 0 → ℝ) σ).symm

section MixedSplit

variable {ExternalLabel InternalLabel : Type*} {E N : ℕ}

/-- Canonical mixed-time leg equivalence for an external support and its ordered quartic
complement. Both sectors use their own mixed-time atomic positions. -/
private noncomputable def externalInsertionMixedSupportLegEquiv
    {E n : ℕ} (T : Finset (Fin n))
    (externalTime : Fin (2 * E) → ℝ) (σ : Fin n → ℝ) :
    Fin (2 * (2 * T.card + E)) ⊕
      Fin (2 * (2 * ((Finset.univ : Finset (Fin n)) \ T).card)) ≃
        Fin (2 * (2 * n + E)) :=
  let S := (Finset.univ : Finset (Fin n)) \ T
  let localFixed := (externalInsertionStandardToMixedAtomicPositionEquiv externalTime
    (σ ∘ fun i : Fin T.card => (T.orderIsoOfFin rfl i).1)).symm
  let order : Fin S.card ≃ ↥S := (S.orderIsoOfFin rfl).toEquiv
  let ordered : Lex (Σ _ : Fin S.card, Fin 4) ≃ (Σ _ : ↥S, Fin 4) :=
    ofLex.trans (Equiv.sigmaCongrLeft (β := fun _ : ↥S => Fin 4) order)
  let rightFixed := (orderedQuarticVacuumMixedPositionEquiv
    (σ ∘ fun i : Fin S.card => (order i).1)).symm.trans ordered
  (Equiv.sumCongr localFixed rightFixed).trans
    ((externalInsertionSupportLegEquiv (E := E) (Finset.subset_univ T)).trans
      (externalInsertionMixedTimeAmbientPositionEquiv externalTime σ).symm)

/-- The right mixed position is the increasing inclusion of a local vacuum leg. -/
private theorem externalInsertionMixedSupportLegEquiv_right
    {E N : ℕ} (T : Finset (Fin N))
    (externalTime : Fin (2 * E) → ℝ) (σ : Fin N → ℝ)
    (p : Fin (2 * (2 * ((Finset.univ : Finset (Fin N)) \ T).card))) :
    let S := (Finset.univ : Finset (Fin N)) \ T
    let f : Fin S.card → Fin N := fun i => (S.orderIsoOfFin rfl i).1
    externalInsertionMixedSupportLegEquiv T externalTime σ (Sum.inr p) =
      externalInsertionMixedTimeOrderedAtomicLegPosition externalTime σ
        (orderedExternalInsertionLegMap (Fin.elim0 : Fin 0 → Fin (2 * E)) f
          (externalInsertionMixedTimeOrderedAtomicLegEquiv (E := 0)
            (Fin.elim0 : Fin 0 → ℝ) (σ ∘ f) p)) := by
  intro S f
  let order := (S.orderIsoOfFin rfl).toEquiv
  let a := externalInsertionMixedTimeOrderedAtomicLegEquiv (E := 0)
    (Fin.elim0 : Fin 0 → ℝ) (σ ∘ f) p
  let q := (orderedQuarticVacuumLegEquiv S.card).symm a
  apply (externalInsertionMixedTimeAmbientPositionEquiv externalTime σ).injective
  change (externalInsertionMixedTimeAmbientPositionEquiv externalTime σ)
    ((externalInsertionMixedTimeAmbientPositionEquiv externalTime σ).symm
      (externalInsertionSupportLegEquiv (E := E) (Finset.subset_univ T)
        (Sum.inr ⟨order q.1, q.2⟩))) = _
  rw [Equiv.apply_symm_apply, externalInsertionSupportLegEquiv_right_interaction,
    externalInsertionMixedTimeAmbientPositionEquiv_legPosition]
  cases a with
  | inl e => exact e.elim0
  | inr v => rfl

/-- Every vacuum event contributes an even number of inter-sector inversions,
regardless of the times or order of the other events. -/
private theorem externalInsertionMixedSupportLegEquiv_inversions_mod_two
    {E n : ℕ} (T : Finset (Fin n))
    (externalTime : Fin (2 * E) → ℝ) (σ : Fin n → ℝ) :
    let S := (Finset.univ : Finset (Fin n)) \ T
    let split := externalInsertionMixedSupportLegEquiv T externalTime σ
    (∑ i : Fin (2 * (2 * T.card + E)), ∑ j : Fin (2 * (2 * S.card)),
      if split (Sum.inr j) < split (Sum.inl i) then 1 else 0) % 2 = 0 := by
  classical
  intro S split
  apply Nat.mod_eq_zero_of_dvd
  refine Finset.dvd_sum fun i _ => ?_
  let e := orderedQuarticVacuumMixedPositionEquiv
    (σ ∘ fun i : Fin S.card => ((S.orderIsoOfFin rfl) i).1)
  refine Fintype.dvd_sum_equiv_sigma_of_dvd_card
    (e.symm.trans (ofLex : Lex (Σ _ : Fin S.card, Fin 4) ≃ (Σ _ : Fin S.card, Fin 4)))
    _ ?_ (fun _ => by decide)
  intro x y h
  obtain ⟨⟨w, k⟩, rfl⟩ := e.surjective x
  obtain ⟨⟨w', l⟩, rfl⟩ := e.surjective y
  change (ofLex (e.symm (e (toLex ⟨w, k⟩)))).1 =
    (ofLex (e.symm (e (toLex ⟨w', l⟩)))).1 at h
  rw [e.symm_apply_apply, e.symm_apply_apply] at h
  change w = w' at h
  subst w'
  let v := ((S.orderIsoOfFin rfl).toEquiv w).1
  let atomic := externalInsertionMixedTimeOrderedAtomicLegEquiv externalTime σ
  let a := atomic (split (Sum.inl i))
  have hpos (q : Fin 4) :
      split (Sum.inr (e (toLex ⟨w, q⟩))) =
        externalInsertionMixedTimeOrderedAtomicLegPosition externalTime σ
          (Sum.inr (⟨v, Finset.mem_univ v⟩, q)) :=
    by
      rw [externalInsertionMixedSupportLegEquiv_right]
      let τ := σ ∘ fun i : Fin S.card => ((S.orderIsoOfFin rfl) i).1
      have hleg : externalInsertionMixedTimeOrderedAtomicLegEquiv (E := 0)
          (Fin.elim0 : Fin 0 → ℝ) τ (e (toLex ⟨w, q⟩)) =
            orderedQuarticVacuumLegEquiv S.card (toLex ⟨w, q⟩) :=
        externalInsertionMixedTimeOrderedAtomicLegEquiv_position
          (Fin.elim0 : Fin 0 → ℝ) τ (orderedQuarticVacuumLegEquiv S.card (toLex ⟨w, q⟩))
      change externalInsertionMixedTimeOrderedAtomicLegPosition externalTime σ
        (orderedExternalInsertionLegMap (Fin.elim0 : Fin 0 → Fin (2 * E))
          (fun i : Fin S.card => ((S.orderIsoOfFin rfl) i).1)
          (externalInsertionMixedTimeOrderedAtomicLegEquiv (E := 0)
            (Fin.elim0 : Fin 0 → ℝ) τ (e (toLex ⟨w, q⟩)))) = _
      rw [hleg]
      rfl
  have ha : externalInsertionMixedTimeOrderedAtomicLegPosition externalTime σ a =
      split (Sum.inl i) := atomic.symm_apply_apply _
  have hne (q : Fin 4) : a ≠ Sum.inr (⟨v, Finset.mem_univ v⟩, q) := by
    intro hEq
    have hp := congrArg (externalInsertionMixedTimeOrderedAtomicLegPosition externalTime σ) hEq
    rw [ha, ← hpos q] at hp
    cases split.injective hp
  change (if split (Sum.inr (e (toLex ⟨w, k⟩))) < split (Sum.inl i) then (1 : ℕ) else 0) =
    (if split (Sum.inr (e (toLex ⟨w, l⟩))) < split (Sum.inl i) then 1 else 0)
  rw [hpos k, hpos l, ← ha]
  simp only [externalInsertionMixedTimeOrderedAtomicLegPosition_interaction_lt_iff
    externalTime σ v a hne k l]

/-- The left coordinate of the mixed split is the canonical embedding of the
standalone mixed-time leg. -/
private theorem externalInsertionMixedSupportLegEquiv_left
    {E n : ℕ} (T : Finset (Fin n))
    (externalTime : Fin (2 * E) → ℝ) (σ : Fin n → ℝ)
    (p : Fin (2 * (2 * T.card + E))) :
    let f : Fin T.card → Fin n := fun i => (T.orderIsoOfFin rfl i).1
    externalInsertionMixedSupportLegEquiv T externalTime σ (Sum.inl p) =
      externalInsertionMixedTimeOrderedAtomicLegPosition externalTime σ
        (orderedExternalInsertionLegMap (fun e => e) f
          (externalInsertionMixedTimeOrderedAtomicLegEquiv
            externalTime (σ ∘ f) p)) := by
  intro f
  apply (externalInsertionMixedTimeAmbientPositionEquiv externalTime σ).injective
  symm
  simp only [externalInsertionMixedSupportLegEquiv, Equiv.trans_apply,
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
    externalInsertionSupportLegEquiv (E := E) (Finset.subset_univ T)
      (Sum.inl ((externalInsertionLegEquiv E T).symm
        ((Equiv.sumCongr (Equiv.refl (Fin (2 * E)))
          ((standardSlotEquiv T).symm.prodCongr (Equiv.refl (Fin 4)))) leg)))
  cases leg with
  | inl e =>
      exact (externalInsertionSupportLegEquiv_external (Finset.subset_univ T) e).symm
  | inr v =>
      rcases v with ⟨v, l⟩
      exact (externalInsertionSupportLegEquiv_left_interaction (E := E)
        (Finset.subset_univ T) (T.orderIsoOfFin rfl v.1) l).symm

/-- Reassemble the pairing in the two standalone mixed-time coordinates. -/
private theorem externalInsertionAssembleExternalVacuum_pairingInMixedOrder_eq_ofSplit_mixedExternal
    {E n : ℕ} (T : Finset (Fin n))
    (ext : ExternalInsertionDiagram ExternalLabel InternalLabel E n T)
    (vac : Combinatorics.VertexDiagram (fun _ : InternalLabel => Fin 4)
      ((Finset.univ : Finset (Fin n)) \ T))
    (externalTime : Fin (2 * E) → ℝ) (σ : Fin n → ℝ) :
    let S := (Finset.univ : Finset (Fin n)) \ T
    let order : (Fin S.card ≃ ↥S) := (S.orderIsoOfFin rfl).toEquiv
    let localFixed := (externalInsertionStandardToMixedAtomicPositionEquiv externalTime
        (σ ∘ fun i : Fin T.card => (T.orderIsoOfFin rfl i).1)).symm
    let e := orderedQuarticVacuumMixedPositionEquiv (σ ∘ fun i : Fin S.card => (order i).1)
    let mixedSplit := externalInsertionMixedSupportLegEquiv T externalTime σ
    (ExternalInsertionDiagram.assembleExternalVacuum (Finset.subset_univ T) ext vac).pairingInMixedOrder
        externalTime σ =
      PairingOn.ofSplit mixedSplit (ext.pairing.transport localFixed)
        ((VertexDiagram.orderedDataEquiv order vac).2.transport e.symm) := by
  intro S order localFixed e mixedSplit
  let fixed := externalInsertionMixedTimeAmbientPositionEquiv externalTime σ
  let ordered := VertexDiagram.orderedLegEquiv
    (Leg := fun _ : InternalLabel => Fin 4) vac.vertexLabel order
  let ambient := (externalInsertionSupportLegEquiv (E := E) (Finset.subset_univ T)).trans fixed.symm
  simp only [ExternalInsertionDiagram.pairingInMixedOrder, ExternalInsertionDiagram.assembleExternalVacuum_pairing]
  change (PairingOn.ofSplit (externalInsertionSupportLegEquiv (E := E)
    (Finset.subset_univ T)) ext.pairing vac.pairing).transport fixed =
      PairingOn.ofSplit ((Equiv.sumCongr localFixed (e.symm.trans ordered)).trans ambient)
        (ext.pairing.transport localFixed) ((vac.pairing.transport ordered).transport e.symm)
  rw [PairingOn.transport_trans]
  calc
    _ = PairingOn.ofSplit ambient ext.pairing vac.pairing := by
      rw [PairingOn.ofSplit, PairingOn.transport_trans]
      rfl
    _ = _ :=
      (PairingOn.ofSplit_reindex ambient ext.pairing vac.pairing localFixed (e.symm.trans ordered)).symm

end MixedSplit

variable {Mode : Type*}

/-- Regard ordered quartic vacuum data as a diagram with zero external legs. The
pairing is transported through the canonical incident-vertex leg equivalence. -/
noncomputable def ExternalInsertionWickDiagram.ofOrderedVacuum {k : ℕ}
    (x : VertexDiagram.OrderedData (fun _ : QuarticVertexLabel Mode => Fin 4) k) :
    ExternalInsertionWickDiagram Mode 0 k :=
  ExternalInsertionDiagram.ofData (Fin.elim0 : Fin 0 → Common.FieldLabel Mode)
    (fun v => x.1 v.1)
    (x.2.transport ((externalInsertionLegEquiv 0 (Finset.univ : Finset (Fin k))).trans
      (orderedQuarticVacuumLegEquiv k).symm))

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
        (externalInsertionMixedTimeAmbientPositionEquiv (E := 0) (Fin.elim0 : Fin 0 → ℝ) σ p)) =
    (orderedQuarticVacuumLegEquiv k).symm
      (externalInsertionMixedTimeOrderedAtomicLegEquiv (E := 0) (Fin.elim0 : Fin 0 → ℝ) σ p)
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
  unfold externalInsertionMixedAtomicOrderSign
  rw [externalInsertionStandardToMixedAtomicPositionEquiv_sign (E := 0)
    (Fin.elim0 : Fin 0 → ℝ) σ]
  simp

variable [LinearOrder Mode] [Fintype Mode]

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
  have hkernel (a b : Lex (Σ _ : Fin k, Fin 4)) :
      K (e a) (e b) =
        grandCanonicalTimedFieldPairContraction ε β 0
          ⟨σ a.1, Common.quarticLocalLeg (x.1 a.1) a.2⟩
          ⟨σ b.1, Common.quarticLocalLeg (x.1 b.1) b.2⟩ := by
    change externalInsertionMixedTimeOrderedAtomicPairValue ε β d.externalLabel
      (Fin.elim0 : Fin 0 → ℝ) d.vertexLabelSequence σ
      (externalInsertionMixedTimeOrderedAtomicLegPosition (E := 0) (Fin.elim0 : Fin 0 → ℝ) σ
        (orderedQuarticVacuumLegEquiv k a))
      (externalInsertionMixedTimeOrderedAtomicLegPosition (E := 0) (Fin.elim0 : Fin 0 → ℝ) σ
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
    have hmono : StrictMono e := orderedQuarticVacuumMixedPositionEquiv_strictMono σ hσ
    unfold PairingOn.weight
    rw [hp, PairingOn.evaluation_pow_crossingCount_transport_eq_of_strictMono
      _ _ e hmono K]
    apply congrArg (x.2.evaluation ((Common.Statistics.fermion.zetaInt : ℂ) ^
      x.2.crossingCount))
    funext a b
    exact hkernel a b
  change d.dysonFixedTimeAmplitude ε β g (Fin.elim0 : Fin 0 → ℝ) σ = _
  unfold ExternalInsertionWickDiagram.dysonFixedTimeAmplitude
    ExternalInsertionWickDiagram.fixedTimeAmplitude orderedVacuumDysonIntegrand
  rw [heval, orderedQuarticVacuum_vertexWeight x g,
    externalInsertionMixedAtomicOrderSign_zero, one_mul]
  ring

/-- Both sectors use the same mixed atomic-position evaluation. In particular the
vacuum factor is a zero-external diagram, so no vacuum time chamber is needed. -/
private theorem externalInsertionAssembleExternalVacuum_mixedPairingEvaluation_eq_mul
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
      ExternalInsertionDiagram.assembleExternalVacuum (Finset.subset_univ T) ext vac
    let dVac : ExternalInsertionWickDiagram Mode 0 S.card :=
      ExternalInsertionWickDiagram.ofOrderedVacuum (VertexDiagram.orderedDataEquiv order vac)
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
  let mixedSplit := externalInsertionMixedSupportLegEquiv T externalTime σ
  let rightPairing := dVac.pairingInMixedOrder (Fin.elim0 : Fin 0 → ℝ) (σ ∘ f)
  let rightKernel := externalInsertionMixedTimeOrderedAtomicPairValue ε β
    dVac.externalLabel (Fin.elim0 : Fin 0 → ℝ) dVac.vertexLabelSequence (σ ∘ f)
  have hleftPosition (p : Fin (2 * (2 * T.card + E))) :
      mixedSplit (Sum.inl p) =
        externalInsertionMixedTimeOrderedAtomicLegPosition externalTime σ
          (orderedExternalInsertionLegMap (fun i => i) fT
            (externalInsertionMixedTimeOrderedAtomicLegEquiv externalTime (σ ∘ fT) p)) :=
    externalInsertionMixedSupportLegEquiv_left T externalTime σ p
  have hrightPosition (p : R) :
      mixedSplit (Sum.inr p) =
        externalInsertionMixedTimeOrderedAtomicLegPosition externalTime σ
          (orderedExternalInsertionLegMap (Fin.elim0 : Fin 0 → Fin (2 * E)) f
            (externalInsertionMixedTimeOrderedAtomicLegEquiv (E := 0)
              (Fin.elim0 : Fin 0 → ℝ) (σ ∘ f) p)) :=
    externalInsertionMixedSupportLegEquiv_right T externalTime σ p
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
    have hvertices :
        d.vertexLabelSequence ∘ fT =
          (fun v => ext.vertexLabel (T.orderIsoOfFin rfl v)) := by
      funext v
      exact ExternalInsertionDiagram.assembleExternalVacuum_vertexLabel_of_mem
        (Finset.subset_univ T) ext vac
        ⟨(T.orderIsoOfFin rfl v).1, Finset.mem_univ _⟩
        (T.orderIsoOfFin rfl v).2
    have hLabelComp :
        d.externalLabel ∘ (fun e : Fin (2 * E) => e) = ext.externalLabel := rfl
    have hTimeComp :
        externalTime ∘ (fun e : Fin (2 * E) => e) = externalTime := rfl
    have hmap :=
      externalInsertionMixedTimeOrderedAtomicPairValue_map (E₁ := E)
        ε β (fun e : Fin (2 * E) => e) fT
        d.externalLabel externalTime d.vertexLabelSequence σ pr.1.1 pr.1.2
    rw [hLabelComp, hTimeComp, hvertices] at hmap
    exact hmap
  have hright : ∀ pr : rightPairing.NormalizedPair,
      kernel (mixedSplit (Sum.inr pr.1.1))
        (mixedSplit (Sum.inr pr.1.2)) = rightKernel pr.1.1 pr.1.2 := by
    intro pr
    rw [hrightPosition pr.1.1, hrightPosition pr.1.2]
    have hvertices : d.vertexLabelSequence ∘ f = dVac.vertexLabelSequence := by
      funext v
      let w := S.orderIsoOfFin rfl v
      exact ExternalInsertionDiagram.assembleExternalVacuum_vertexLabel_of_not_mem
        (Finset.subset_univ T) ext vac
        ⟨w.1, Finset.mem_univ _⟩ (Finset.mem_sdiff.mp w.2).2
    have hlabel : d.externalLabel ∘ (Fin.elim0 : Fin 0 → Fin (2 * E)) =
        dVac.externalLabel := Subsingleton.elim _ _
    have hm := externalInsertionMixedTimeOrderedAtomicPairValue_map (E₁ := 0) ε β
      (Fin.elim0 : Fin 0 → Fin (2 * E)) f
      d.externalLabel externalTime d.vertexLabelSequence σ pr.1.1 pr.1.2
    rw [hlabel, htime, hvertices] at hm
    exact hm
  have hpairing : d.pairingInMixedOrder externalTime σ =
      PairingOn.ofSplit mixedSplit localPairing rightPairing := by
    change d.pairingInMixedOrder externalTime σ =
      PairingOn.ofSplit mixedSplit localPairing (dVac.pairingInMixedOrder (Fin.elim0 : Fin 0 → ℝ) (σ ∘ f))
    rw [show dVac = ExternalInsertionWickDiagram.ofOrderedVacuum
      (VertexDiagram.orderedDataEquiv order vac) from rfl, orderedQuarticVacuum_pairingInMixedOrder]
    exact externalInsertionAssembleExternalVacuum_pairingInMixedOrder_eq_ofSplit_mixedExternal
      T ext vac externalTime σ
  have heven := externalInsertionMixedSupportLegEquiv_inversions_mod_two T externalTime σ
  have h := PairingOn.evaluation_ofSplit_pow_crossingCount_eq_positionInversions_mul
    (Common.Statistics.fermion.zetaInt : ℂ) (by norm_num) mixedSplit localPairing rightPairing
    kernel leftKernel rightKernel hleftMono hrightMono hleft hright
  rw [Common.BlochDeDominicis.zetaInt_pow_eq_of_mod_two_eq Common.Statistics.fermion
    (b := 0) heven, pow_zero, one_mul] at h
  simp only [ExternalInsertionWickDiagram.mixedPairingValue_eq]
  rw [hpairing, ext.supportSlotCongr_pairingInMixedOrder T externalTime σ,
    ExternalInsertionDiagram.slotCongr_externalLabel]
  exact h

/-- The physical Dyson amplitude factors into two standalone diagrams at arbitrary
times. The vacuum sector is an ordinary external-insertion amplitude with E = 0. -/
theorem externalInsertionAssembleExternalVacuum_dysonFixedTimeAmplitude_eq_standalone_mul_zeroExternal
    (ε : Mode → ℝ) (β : ℝ) (g : QuarticVertexLabel Mode → ℂ)
    {E n m k : ℕ} (T : Finset (Fin n))
    (hm : T.card = m)
    (hk : ((Finset.univ : Finset (Fin n)) \ T).card = k)
    (ext : ExternalInsertionDiagram (Common.FieldLabel Mode)
      (QuarticVertexLabel Mode) E n T)
    (vac : Combinatorics.VertexDiagram (fun _ : QuarticVertexLabel Mode => Fin 4)
      ((Finset.univ : Finset (Fin n)) \ T))
    (externalTime : Fin (2 * E) → ℝ) (σ : Fin n → ℝ) :
    let S := (Finset.univ : Finset (Fin n)) \ T
    let order : Fin k ≃ ↥S := (S.orderIsoOfFin hk).toEquiv
    let f : Fin k → Fin n := fun i => (S.orderIsoOfFin hk i).1
    let fT : Fin m → Fin n := fun i => (T.orderIsoOfFin hm i).1
    let e := standardSlotEquivOfCardEq T hm
    let d : ExternalInsertionWickDiagram Mode E n :=
      ExternalInsertionDiagram.assembleExternalVacuum (Finset.subset_univ T) ext vac
    let dVac : ExternalInsertionWickDiagram Mode 0 k :=
      ExternalInsertionWickDiagram.ofOrderedVacuum (VertexDiagram.orderedDataEquiv order vac)
    d.dysonFixedTimeAmplitude ε β g externalTime σ =
      ExternalInsertionWickDiagram.dysonFixedTimeAmplitude
        (ext.slotCongr e) ε β g externalTime (σ ∘ fT) *
      dVac.dysonFixedTimeAmplitude ε β g (Fin.elim0 : Fin 0 → ℝ) (σ ∘ f) := by
  cases hm
  cases hk
  intro S order f fT e d dVac
  let dExt : ExternalInsertionWickDiagram Mode E T.card := ext.slotCongr e
  have hpair : d.mixedPairingValue ε β externalTime σ =
      dExt.mixedPairingValue ε β externalTime (σ ∘ fT) *
        dVac.mixedPairingValue ε β (Fin.elim0 : Fin 0 → ℝ) (σ ∘ f) :=
    externalInsertionAssembleExternalVacuum_mixedPairingEvaluation_eq_mul ε β T ext vac externalTime σ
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
      (ExternalInsertionDiagram.assembleExternalVacuum_vertexWeight
        (Finset.subset_univ T) ext vac (fun q => (-1 : ℂ) * g q))
  change d.dysonFixedTimeAmplitude ε β g externalTime σ =
    dExt.dysonFixedTimeAmplitude ε β g externalTime (σ ∘ fT) *
      dVac.dysonFixedTimeAmplitude ε β g (Fin.elim0 : Fin 0 → ℝ) (σ ∘ f)
  have hext : dExt.vertexWeight g = ext.vertexWeight g :=
    ext.slotCongr_vertexWeight e g
  unfold ExternalInsertionWickDiagram.dysonFixedTimeAmplitude
    ExternalInsertionWickDiagram.fixedTimeAmplitude
  rw [hpair, hsign, externalInsertionMixedAtomicOrderSign_zero (σ ∘ f),
    hext, hvac, one_mul]
  calc
    _ = ((-1 : ℂ) ^ n * d.vertexWeight g) *
        (externalInsertionMixedAtomicOrderSign externalTime (σ ∘ fT) *
          (dExt.mixedPairingValue ε β externalTime (σ ∘ fT) *
            dVac.mixedPairingValue ε β (Fin.elim0 : Fin 0 → ℝ) (σ ∘ f))) := by ring
    _ = _ := by rw [hweight]; ring

end Fermionic
end SecondQuantization
