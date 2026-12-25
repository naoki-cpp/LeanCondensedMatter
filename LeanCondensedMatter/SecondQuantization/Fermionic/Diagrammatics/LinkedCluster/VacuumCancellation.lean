import LeanCondensedMatter.Math.Combinatorics.SetPartition.GraphComponents
import LeanCondensedMatter.Math.Analysis.OrderedSimplex.BinarySlotShuffle
import LeanCondensedMatter.Math.Analysis.OrderedSimplex.Integral
import LeanCondensedMatter.Math.Combinatorics.FiniteIndex.Block
import LeanCondensedMatter.Math.Combinatorics.FintypeProduct
import LeanCondensedMatter.Math.Combinatorics.PerfectPairing.Core
import LeanCondensedMatter.Math.Combinatorics.PerfectPairing.Crossing
import LeanCondensedMatter.Math.Combinatorics.PerfectPairing.Restriction
import LeanCondensedMatter.Math.Combinatorics.PerfectPairing.VertexDiagram
import LeanCondensedMatter.Math.Combinatorics.Shuffle.SlotShuffle
import LeanCondensedMatter.Math.Combinatorics.PerfectPairing.VacuumDecomposition
import LeanCondensedMatter.Math.Combinatorics.Order.LegOrder
import LeanCondensedMatter.SecondQuantization.Common.ImaginaryTime.OrderedFields
import LeanCondensedMatter.Math.Combinatorics.PerfectPairing.MixedTimePairing
import LeanCondensedMatter.SecondQuantization.Common.Thermal.BlochDeDominicis.PairingWeight
import LeanCondensedMatter.SecondQuantization.Fermionic.Diagrammatics.DysonDiagramExpansion
import LeanCondensedMatter.SecondQuantization.Fermionic.Diagrammatics.DysonDiagramExpansion.Amplitude
import LeanCondensedMatter.SecondQuantization.Fermionic.Diagrammatics.DysonDiagramExpansion.Series
import LeanCondensedMatter.SecondQuantization.Fermionic.ImaginaryTime.MixedTimeOrdering
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
import Mathlib.Data.Set.PowersetCard

set_option linter.style.header false

/-!
# Vacuum cancellation in Dyson coefficients

A fixed support splits a diagram into the components meeting the external sector and a vacuum
complement. The mixed-time contraction respects endpoint orientation, and the vacuum even-width
blocks contribute even inter-sector inversion parity. At arbitrary times this yields a product
of two standalone amplitudes. On the strict time chamber the vacuum factor agrees with
ordered vacuum data; `0 ≤ β` is used at this integration step.

Summing shuffles and support sizes gives the Cauchy product with the normalized vacuum series.
Cancelling it removes only pure-vacuum components; components meeting the external sector
need not form a single connected component.
-/

namespace SecondQuantization
namespace Fermionic

open Combinatorics
open Combinatorics.VertexDiagram.EvenBlocks (slotCongrEquiv)
open Common

/-- The vacuum sector has no singleton summand. -/
private def orderedVacuumLegEquiv (r k : ℕ) :
    Lex (Σ _ : Fin k, Fin (2 * r)) ≃ Fin 0 ⊕ (Fin k × Fin (2 * r)) :=
  ofLex.trans ((Equiv.sigmaEquivProd _ _).trans (Equiv.emptySum (Fin 0) _).symm)

private noncomputable def orderedVacuumMixedPositionEquiv {r k : ℕ}
    (σ : Fin k → ℝ) : Lex (Σ _ : Fin k, Fin (2 * r)) ≃ Fin (2 * (r * k)) :=
  (orderedVacuumLegEquiv r k).trans
    (timeOrderedLegEquiv (r := r) (E := 0)
      (Fin.elim0 : Fin 0 → ℝ) σ).symm

variable {r : ℕ}

section MixedSplit

variable {ExternalLabel InternalLabel : Type*} {E N : ℕ}

/-- Canonical mixed-time leg equivalence for an external support and its ordered even-width
complement. Both sectors use their own mixed-time atomic positions. -/
private noncomputable def mixedSupportLegEquiv
    {E n : ℕ} (T : Finset (Fin n))
    (externalTime : Fin (2 * E) → ℝ) (σ : Fin n → ℝ) :
    Fin (2 * (r * T.card + E)) ⊕
      Fin (2 * (r * ((Finset.univ : Finset (Fin n)) \ T).card)) ≃
        Fin (2 * (r * n + E)) :=
  let S := (Finset.univ : Finset (Fin n)) \ T
  let localFixed := (legOrderPerm (r := r) externalTime
    (σ ∘ fun i : Fin T.card => (T.orderIsoOfFin rfl i).1)).symm
  let order : Fin S.card ≃ ↥S := (S.orderIsoOfFin rfl).toEquiv
  let ordered : Lex (Σ _ : Fin S.card, Fin (2 * r)) ≃ (Σ _ : ↥S, Fin (2 * r)) :=
    ofLex.trans (Equiv.sigmaCongrLeft (β := fun _ : ↥S => Fin (2 * r)) order)
  let rightFixed := (orderedVacuumMixedPositionEquiv (r := r)
    (σ ∘ fun i : Fin S.card => (order i).1)).symm.trans ordered
  (Equiv.sumCongr localFixed rightFixed).trans
    ((FiniteIndex.singletonBlockSplitEquiv (r := r) (E := E) (Finset.subset_univ T)).trans
      (ambientLegPositionEquiv (r := r) externalTime σ).symm)

/-- The increasing vertex order of the vacuum complement gives the exact
ambient mixed-time position of every ordered even-width vacuum leg. -/
private theorem splitEquiv_right_orderedMixedPosition
    {E N : ℕ} (T : Finset (Fin N))
    (externalTime : Fin (2 * E) → ℝ) (σ : Fin N → ℝ)
    (p : Lex (Σ _ : Fin ((Finset.univ : Finset (Fin N)) \ T).card, Fin (2 * r))) :
    let S := (Finset.univ : Finset (Fin N)) \ T
    let order : (Fin S.card ≃ ↥S) := (S.orderIsoOfFin rfl).toEquiv
    let e := orderedVacuumMixedPositionEquiv (r := r) (σ ∘ fun i : Fin S.card => (order i).1)
    let splitting := mixedSupportLegEquiv (r := r) T externalTime σ
    splitting (Sum.inr (e p)) =
      timeOrderedLegPosition (r := r) externalTime σ
        (Sum.inr ((order p.1).1, p.2)) := by
  intro S order e splitting
  apply (ambientLegPositionEquiv (r := r) externalTime σ).injective
  simp only [splitting, mixedSupportLegEquiv, Equiv.trans_apply,
    Equiv.sumCongr_apply, Sum.map_inr, Equiv.apply_symm_apply]
  change FiniteIndex.singletonBlockSplitEquiv (r := r) (E := E) (Finset.subset_univ T)
      (Sum.inr ⟨order (e.symm (e p)).1, (e.symm (e p)).2⟩) = _
  rw [Equiv.symm_apply_apply, FiniteIndex.singletonBlockSplitEquiv_inr,
    ambientLegPositionEquiv_legPosition]
  rfl

/-- Every vacuum event contributes an even number of inter-sector inversions,
regardless of the times or order of the other events. -/
private theorem mixedSupportLegEquiv_inversions_mod_two
    {E n : ℕ} (T : Finset (Fin n))
    (externalTime : Fin (2 * E) → ℝ) (σ : Fin n → ℝ) :
    let S := (Finset.univ : Finset (Fin n)) \ T
    let split := mixedSupportLegEquiv (r := r) T externalTime σ
    (∑ i : Fin (2 * (r * T.card + E)), ∑ j : Fin (2 * (r * S.card)),
      if split (Sum.inr j) < split (Sum.inl i) then 1 else 0) % 2 = 0 := by
  classical
  intro S split
  apply Nat.mod_eq_zero_of_dvd
  refine Finset.dvd_sum fun i _ => ?_
  let e := orderedVacuumMixedPositionEquiv (r := r)
    (σ ∘ fun i : Fin S.card => ((S.orderIsoOfFin rfl) i).1)
  refine Fintype.dvd_sum_equiv_sigma_of_dvd_card
    (e.symm.trans (ofLex : Lex (Σ _ : Fin S.card, Fin (2 * r)) ≃ (Σ _ : Fin S.card, Fin (2 * r))))
    _ ?_ (fun _ => by simpa only [Fintype.card_fin] using dvd_mul_right 2 r)
  intro x y h
  obtain ⟨⟨w, k⟩, rfl⟩ := e.surjective x
  obtain ⟨⟨w', l⟩, rfl⟩ := e.surjective y
  change (ofLex (e.symm (e (toLex ⟨w, k⟩)))).1 =
    (ofLex (e.symm (e (toLex ⟨w', l⟩)))).1 at h
  rw [e.symm_apply_apply, e.symm_apply_apply] at h
  change w = w' at h
  subst w'
  let v := ((S.orderIsoOfFin rfl).toEquiv w).1
  let atomic := timeOrderedLegEquiv (r := r) externalTime σ
  let a := atomic (split (Sum.inl i))
  have hpos (q : Fin (2 * r)) :
      split (Sum.inr (e (toLex ⟨w, q⟩))) =
        timeOrderedLegPosition (r := r) externalTime σ
          (Sum.inr (v, q)) :=
    splitEquiv_right_orderedMixedPosition (r := r) T externalTime σ
      (toLex ⟨w, q⟩)
  have ha : timeOrderedLegPosition (r := r) externalTime σ a =
      split (Sum.inl i) := atomic.symm_apply_apply _
  have hne (q : Fin (2 * r)) : a ≠ Sum.inr (v, q) := by
    intro hEq
    have hp := congrArg (timeOrderedLegPosition (r := r) externalTime σ) hEq
    rw [ha, ← hpos q] at hp
    cases split.injective hp
  change (if split (Sum.inr (e (toLex ⟨w, k⟩))) < split (Sum.inl i) then (1 : ℕ) else 0) =
    (if split (Sum.inr (e (toLex ⟨w, l⟩))) < split (Sum.inl i) then 1 else 0)
  rw [hpos k, hpos l, ← ha]
  simp only [timeOrderedLegPosition_interaction_lt_iff (r := r)
    externalTime σ v a hne k l]

/-- The left coordinate of the mixed split is the canonical embedding of the
standalone mixed-time leg. -/
private theorem mixedSupportLegEquiv_left
    {E n : ℕ} (T : Finset (Fin n))
    (externalTime : Fin (2 * E) → ℝ) (σ : Fin n → ℝ)
    (p : Fin (2 * (r * T.card + E))) :
    let f : Fin T.card → Fin n := fun i => (T.orderIsoOfFin rfl i).1
    mixedSupportLegEquiv (r := r) T externalTime σ (Sum.inl p) =
      timeOrderedLegPosition (r := r) externalTime σ
        (Sum.map id (Prod.map f id)
          (timeOrderedLegEquiv (r := r)
            externalTime (σ ∘ f) p)) := by
  intro f
  apply (ambientLegPositionEquiv (r := r) externalTime σ).injective
  symm
  simp only [mixedSupportLegEquiv, Equiv.trans_apply,
    Equiv.sumCongr_apply, Sum.map_inl, Equiv.apply_symm_apply]
  let leg := timeOrderedLegEquiv (r := r) externalTime (σ ∘ f) p
  have hcast := congrArg Equiv.symm (FiniteIndex.singletonBlockCongr_standardize (r := r) (E := E) T)
  have hfixed := congrArg
    (fun e => e ((FiniteIndex.singletonBlockUnivEquiv (r := r) E T.card).symm leg)) hcast
  change _ = (legOrderPerm (r := r)
    externalTime (σ ∘ f)).symm p at hfixed
  rw [← hfixed, ambientLegPositionEquiv_legPosition]
  change (FiniteIndex.singletonBlockUnivEquiv (r := r) E n).symm (Sum.map id (Prod.map f id) leg) = _
  simp only [FiniteIndex.singletonBlockCongr, FiniteIndex.singletonBlockUnivEquiv,
    Equiv.symm_trans_apply, Equiv.symm_symm, Equiv.apply_symm_apply]
  rcases leg with e | ⟨v, l⟩
  · exact (FiniteIndex.singletonBlockSplitEquiv_inl (r := r) (E := E)
      (Finset.subset_univ T) (Sum.inl e)).symm
  · exact (FiniteIndex.singletonBlockSplitEquiv_inl (r := r) (E := E)
      (Finset.subset_univ T) (Sum.inr (T.orderIsoOfFin rfl v, l))).symm

/-- Reassemble the pairing in the two standalone mixed-time coordinates. -/
private theorem assembleExternalVacuum_pairingInMixedOrder_eq_ofSplit_mixedExternal
    {E n : ℕ} (T : Finset (Fin n))
    (ext : VertexDiagram.EvenBlocks r ExternalLabel InternalLabel E n T)
    (vac : Combinatorics.VertexDiagram (fun _ : InternalLabel => Fin (2 * r))
      ((Finset.univ : Finset (Fin n)) \ T))
    (externalTime : Fin (2 * E) → ℝ) (σ : Fin n → ℝ) :
    let S := (Finset.univ : Finset (Fin n)) \ T
    let order : (Fin S.card ≃ ↥S) := (S.orderIsoOfFin rfl).toEquiv
    let localFixed := (legOrderPerm (r := r) externalTime
        (σ ∘ fun i : Fin T.card => (T.orderIsoOfFin rfl i).1)).symm
    let e := orderedVacuumMixedPositionEquiv (r := r) (σ ∘ fun i : Fin S.card => (order i).1)
    let mixedSplit := mixedSupportLegEquiv (r := r) T externalTime σ
    (VertexDiagram.EvenBlocks.assembleExternalVacuum (Finset.subset_univ T) ext vac).pairingInMixedOrder
        externalTime σ =
      PairingOn.ofSplit mixedSplit (ext.pairing.transport localFixed)
        ((VertexDiagram.orderedDataEquiv order vac).2.transport e.symm) := by
  intro S order localFixed e mixedSplit
  let fixed := ambientLegPositionEquiv (r := r) externalTime σ
  let ordered := VertexDiagram.orderedLegEquiv
    (Leg := fun _ : InternalLabel => Fin (2 * r)) vac.vertexLabel order
  let ambient := (FiniteIndex.singletonBlockSplitEquiv (r := r) (E := E) (Finset.subset_univ T)).trans fixed.symm
  simp only [VertexDiagram.EvenBlocks.pairingInMixedOrder, VertexDiagram.EvenBlocks.assembleExternalVacuum_pairing]
  change (PairingOn.ofSplit (FiniteIndex.singletonBlockSplitEquiv (r := r) (E := E)
    (Finset.subset_univ T)) ext.pairing vac.pairing).transport fixed =
      PairingOn.ofSplit ((Equiv.sumCongr localFixed (e.symm.trans ordered)).trans ambient)
        (ext.pairing.transport localFixed) ((vac.pairing.transport ordered).transport e.symm)
  rw [PairingOn.transport_trans, PairingOn.ofSplit_reindex,
    PairingOn.ofSplit, PairingOn.transport_trans]
  rfl

end MixedSplit

variable {Mode : Type*}

/-- Regard ordered even-width vacuum data as a diagram with zero external legs. The
pairing is transported through the canonical incident-vertex leg equivalence. -/
noncomputable def WickDiagram.ofOrderedVacuum {k : ℕ}
    (x : VertexDiagram.OrderedData (fun _ : NumberConservingVertexLabel Mode r => Fin (2 * r)) k) :
    WickDiagram Mode r 0 k :=
  VertexDiagram.EvenBlocks.ofData (Fin.elim0 : Fin 0 → Common.FieldLabel Mode)
    (fun v => x.1 v.1)
    (x.2.transport ((FiniteIndex.singletonBlockUnivEquiv (r := r) 0 k).trans
      (orderedVacuumLegEquiv r k).symm))

private theorem orderedVacuum_pairingInMixedOrder {k : ℕ}
    (x : VertexDiagram.OrderedData (fun _ : NumberConservingVertexLabel Mode r => Fin (2 * r)) k)
    (σ : Fin k → ℝ) :
    (WickDiagram.ofOrderedVacuum x).pairingInMixedOrder
        (Fin.elim0 : Fin 0 → ℝ) σ =
      x.2.transport (orderedVacuumMixedPositionEquiv (r := r) σ).symm := by
  simp only [WickDiagram.ofOrderedVacuum,
    VertexDiagram.EvenBlocks.pairingInMixedOrder, VertexDiagram.EvenBlocks.ofData_pairing,
    PairingOn.transport_trans]
  congr 1
  refine Equiv.ext fun p => ?_
  simp only [orderedVacuumMixedPositionEquiv, Equiv.trans_apply, Equiv.symm_trans_apply,
    Equiv.symm_symm, singletonBlockUnivEquiv_ambientLegPositionEquiv]

private theorem orderedVacuum_vertexWeight {k : ℕ}
    (x : VertexDiagram.OrderedData (fun _ : NumberConservingVertexLabel Mode r => Fin (2 * r)) k)
    (g : NumberConservingVertexLabel Mode r → ℂ) :
    (WickDiagram.ofOrderedVacuum x).vertexWeight g =
      ∏ q : Fin k, g (x.1 q) := by
  exact Equiv.prod_comp
    (Equiv.subtypeUnivEquiv (fun q : Fin k => Finset.mem_univ q))
    (fun q => g (x.1 q))

private theorem sourceOrderSign_zero :
    sourceOrderSign (E := 0) (Fin.elim0 : Fin 0 → ℝ) = 1 := by
  unfold sourceOrderSign
  rw [legOrderPerm_sign (r := 0) (E := 0)
    (Fin.elim0 : Fin 0 → ℝ) (Fin.elim0 : Fin 0 → ℝ)]
  simp

variable [LinearOrder Mode] [Fintype Mode]

/-- On the ordered time chamber, the usual oriented vacuum integrand is the
zero-external specialization of the general fixed-time Dyson amplitude. -/
theorem WickDiagram.ofOrderedVacuum_dysonFixedTimeAmplitude
    {k : ℕ} (x : VertexDiagram.OrderedData (fun _ : NumberConservingVertexLabel Mode r => Fin (2 * r)) k)
    (ε : Mode → ℝ) (β : ℝ) (g : NumberConservingVertexLabel Mode r → ℂ)
    (σ : Fin k → ℝ) (hσ : StrictAnti σ) :
    (WickDiagram.ofOrderedVacuum x).dysonFixedTimeAmplitude
        ε β g (Fin.elim0 : Fin 0 → ℝ) σ =
      (-1 : ℂ) ^ k * (∏ q : Fin k, g (x.1 q)) *
        orderedVacuumPairingEvaluation Common.NumberConservingVertexLabel.localLeg ε β x σ := by
  let d := WickDiagram.ofOrderedVacuum x
  let e := orderedVacuumMixedPositionEquiv (r := r) σ
  let P := d.pairingInMixedOrder (Fin.elim0 : Fin 0 → ℝ) σ
  let K := timeOrderedPairValue ε β d.externalLabel
    (Fin.elim0 : Fin 0 → ℝ) d.vertexLabelSequence σ
  have hp : P = x.2.transport e.symm :=
    orderedVacuum_pairingInMixedOrder x σ
  have hkernel (a b : Lex (Σ _ : Fin k, Fin (2 * r))) :
      K (e a) (e b) =
        grandCanonicalTimedFieldPairContraction ε β 0
          ⟨σ a.1, Common.NumberConservingVertexLabel.localLeg (x.1 a.1) a.2⟩
          ⟨σ b.1, Common.NumberConservingVertexLabel.localLeg (x.1 b.1) b.2⟩ := by
    simp only [K, e, orderedVacuumMixedPositionEquiv, Equiv.trans_apply,
      timeOrderedPairValue,
      timeOrderedFields, Equiv.apply_symm_apply]
    rfl
  have heval : d.mixedPairingValue ε β (Fin.elim0 : Fin 0 → ℝ) σ =
      orderedVacuumPairingEvaluation Common.NumberConservingVertexLabel.localLeg ε β x σ := by
    unfold orderedVacuumPairingEvaluation Common.orderedDataPairingEvaluation
    change P.evaluation (P.weight .fermion) K = _
    have hmono : StrictMono e := by
      let flat := FiniteIndex.evenBlockLexEquiv r k
      intro a b hab
      obtain ⟨a, rfl⟩ := flat.surjective a
      obtain ⟨b, rfl⟩ := flat.surjective b
      exact timeOrderedLegPosition_zero_strictMono_of_strictAnti (r := r)
        σ hσ ((FiniteIndex.evenBlockLexEquiv_strictMono r k).lt_iff_lt.mp hab)
    unfold PairingOn.weight
    rw [hp, PairingOn.evaluation_pow_crossingCount_transport_eq_of_strictMono
      _ _ e hmono K]
    apply congrArg (x.2.evaluation ((Common.Statistics.fermion.zetaInt : ℂ) ^
      x.2.crossingCount))
    funext a b
    exact hkernel a b
  change d.dysonFixedTimeAmplitude ε β g (Fin.elim0 : Fin 0 → ℝ) σ = _
  rw [WickDiagram.dysonFixedTimeAmplitude_eq_sign_mul]
  unfold WickDiagram.fixedTimeAmplitude
  rw [heval, orderedVacuum_vertexWeight x g,
    sourceOrderSign_zero, one_mul]
  ring

/-- Both sectors use the same mixed atomic-position evaluation. In particular the
vacuum factor is a zero-external diagram, so no vacuum time chamber is needed. -/
private theorem assembleExternalVacuum_mixedPairingEvaluation_eq_mul
    (ε : Mode → ℝ) (β : ℝ) {E n : ℕ} (T : Finset (Fin n))
    (ext : VertexDiagram.EvenBlocks r (Common.FieldLabel Mode)
      (NumberConservingVertexLabel Mode r) E n T)
    (vac : VertexDiagram (fun _ : NumberConservingVertexLabel Mode r => Fin (2 * r))
      ((Finset.univ : Finset (Fin n)) \ T))
    (externalTime : Fin (2 * E) → ℝ) (σ : Fin n → ℝ) :
    let S := (Finset.univ : Finset (Fin n)) \ T
    let order : Fin S.card ≃ ↥S := (S.orderIsoOfFin rfl).toEquiv
    let f : Fin S.card → Fin n := fun i => (S.orderIsoOfFin rfl i).1
    let fT : Fin T.card → Fin n := fun i => (T.orderIsoOfFin rfl i).1
    let d : WickDiagram Mode r E n :=
      VertexDiagram.EvenBlocks.assembleExternalVacuum (Finset.subset_univ T) ext vac
    let dVac : WickDiagram Mode r 0 S.card :=
      WickDiagram.ofOrderedVacuum (VertexDiagram.orderedDataEquiv order vac)
    d.mixedPairingValue ε β externalTime σ =
      WickDiagram.mixedPairingValue (slotCongrEquiv (standardSlotEquiv T) ext)
        ε β externalTime (σ ∘ fT) *
      dVac.mixedPairingValue ε β (Fin.elim0 : Fin 0 → ℝ) (σ ∘ f) := by
  intro S order f fT d dVac
  let dExt := slotCongrEquiv (standardSlotEquiv T) ext
  let leftPairing := dExt.pairingInMixedOrder externalTime (σ ∘ fT)
  let kernel := timeOrderedPairValue ε β
    d.externalLabel externalTime d.vertexLabelSequence σ
  let leftKernel := timeOrderedPairValue ε β
    dExt.externalLabel externalTime dExt.vertexLabelSequence (σ ∘ fT)
  let R := Fin (2 * (r * S.card))
  let mixedSplit := mixedSupportLegEquiv (r := r) T externalTime σ
  let rightPairing := dVac.pairingInMixedOrder (Fin.elim0 : Fin 0 → ℝ) (σ ∘ f)
  let rightKernel := timeOrderedPairValue ε β
    dVac.externalLabel (Fin.elim0 : Fin 0 → ℝ) dVac.vertexLabelSequence (σ ∘ f)
  have hleftPosition := mixedSupportLegEquiv_left (r := r) T externalTime σ
  let e := orderedVacuumMixedPositionEquiv (r := r) (σ ∘ f)
  have hrightPosition (p : R) :
      mixedSplit (Sum.inr p) =
        timeOrderedLegPosition (r := r) externalTime σ
          (Sum.map (Fin.elim0 : Fin 0 → Fin (2 * E)) (Prod.map f id)
            (timeOrderedLegEquiv (r := r) (E := 0)
              (Fin.elim0 : Fin 0 → ℝ) (σ ∘ f) p)) := by
    obtain ⟨q, rfl⟩ := e.surjective p
    refine (splitEquiv_right_orderedMixedPosition (r := r) T externalTime σ q).trans ?_
    simp only [e, orderedVacuumMixedPositionEquiv, Equiv.trans_apply, Equiv.apply_symm_apply]
    rfl
  have hleftMono : StrictMono (fun p : Fin (2 * (r * T.card + E)) =>
      mixedSplit (Sum.inl p)) := by
    intro a b hab
    change mixedSplit (Sum.inl a) < mixedSplit (Sum.inl b)
    rw [hleftPosition a, hleftPosition b]
    exact timeOrderedLegPosition_map_strictMono (r := r)
      (fExternal := fun e => e) (fInteraction := fT)
      strictMono_id (T.orderIsoOfFin rfl).strictMono externalTime σ hab
  have htime : externalTime ∘ (Fin.elim0 : Fin 0 → Fin (2 * E)) =
      (Fin.elim0 : Fin 0 → ℝ) := Subsingleton.elim _ _
  have hrightMono : StrictMono (fun p : R => mixedSplit (Sum.inr p)) := by
    intro a b hab
    change mixedSplit (Sum.inr a) < mixedSplit (Sum.inr b)
    rw [hrightPosition a, hrightPosition b]
    have hm := timeOrderedLegPosition_map_strictMono (r := r)
      (E₁ := 0) (E₂ := E) (m := S.card) (n := n)
      (fExternal := (Fin.elim0 : Fin 0 → Fin (2 * E))) (fInteraction := f)
      (fun a _ _ => a.elim0) (S.orderIsoOfFin rfl).strictMono externalTime σ
    rw [htime] at hm
    exact hm hab
  have hleft : ∀ pr : leftPairing.NormalizedPair,
      kernel (mixedSplit (Sum.inl pr.1.1))
        (mixedSplit (Sum.inl pr.1.2)) = leftKernel pr.1.1 pr.1.2 := by
    intro pr
    rw [hleftPosition pr.1.1, hleftPosition pr.1.2]
    have hvertices : d.vertexLabelSequence ∘ fT = dExt.vertexLabelSequence := by
      funext v
      exact VertexDiagram.EvenBlocks.assembleExternalVacuum_vertexLabel
        (Finset.subset_univ T) ext vac (Sum.inl (T.orderIsoOfFin rfl v))
    have hmap := timeOrderedPairValue_map (E₁ := E) ε β
      id fT d.externalLabel externalTime d.vertexLabelSequence σ pr.1.1 pr.1.2
    rw [hvertices] at hmap
    exact hmap
  have hright : ∀ pr : rightPairing.NormalizedPair,
      kernel (mixedSplit (Sum.inr pr.1.1))
        (mixedSplit (Sum.inr pr.1.2)) = rightKernel pr.1.1 pr.1.2 := by
    intro pr
    rw [hrightPosition pr.1.1, hrightPosition pr.1.2]
    have hvertices : d.vertexLabelSequence ∘ f = dVac.vertexLabelSequence := by
      funext v
      let w := S.orderIsoOfFin rfl v
      exact VertexDiagram.EvenBlocks.assembleExternalVacuum_vertexLabel
        (Finset.subset_univ T) ext vac (Sum.inr w)
    have hlabel : d.externalLabel ∘ (Fin.elim0 : Fin 0 → Fin (2 * E)) =
        dVac.externalLabel := Subsingleton.elim _ _
    have hm := timeOrderedPairValue_map (E₁ := 0) ε β
      (Fin.elim0 : Fin 0 → Fin (2 * E)) f
      d.externalLabel externalTime d.vertexLabelSequence σ pr.1.1 pr.1.2
    rw [hlabel, htime, hvertices] at hm
    exact hm
  have hpairing : d.pairingInMixedOrder externalTime σ =
      PairingOn.ofSplit mixedSplit leftPairing rightPairing := by
    dsimp only [leftPairing, rightPairing, dExt, dVac]
    rw [ext.supportSlotCongr_pairingInMixedOrder T externalTime σ,
      orderedVacuum_pairingInMixedOrder]
    exact assembleExternalVacuum_pairingInMixedOrder_eq_ofSplit_mixedExternal
      T ext vac externalTime σ
  have heven := mixedSupportLegEquiv_inversions_mod_two (r := r) T externalTime σ
  have h := PairingOn.evaluation_ofSplit_pow_crossingCount_eq_positionInversions_mul
    (Common.Statistics.fermion.zetaInt : ℂ) (by norm_num) mixedSplit leftPairing rightPairing
    kernel leftKernel rightKernel hleftMono hrightMono hleft hright
  rw [Common.BlochDeDominicis.zetaInt_pow_eq_of_mod_two_eq Common.Statistics.fermion
    (b := 0) heven, pow_zero, one_mul] at h
  simp only [WickDiagram.mixedPairingValue]
  rw [hpairing]
  exact h

/-- The physical Dyson amplitude factors into two standalone diagrams at arbitrary
times. The vacuum sector is an ordinary external-insertion amplitude with E = 0. -/
theorem assembleExternalVacuum_dysonFixedTimeAmplitude_eq_standalone_mul_zeroExternal
    (ε : Mode → ℝ) (β : ℝ) (g : NumberConservingVertexLabel Mode r → ℂ)
    {E n m k : ℕ} (T : Finset (Fin n))
    (hm : T.card = m)
    (hk : ((Finset.univ : Finset (Fin n)) \ T).card = k)
    (ext : VertexDiagram.EvenBlocks r (Common.FieldLabel Mode)
      (NumberConservingVertexLabel Mode r) E n T)
    (vac : Combinatorics.VertexDiagram (fun _ : NumberConservingVertexLabel Mode r => Fin (2 * r))
      ((Finset.univ : Finset (Fin n)) \ T))
    (externalTime : Fin (2 * E) → ℝ) (σ : Fin n → ℝ) :
    let S := (Finset.univ : Finset (Fin n)) \ T
    let order : Fin k ≃ ↥S := (S.orderIsoOfFin hk).toEquiv
    let f : Fin k → Fin n := fun i => (S.orderIsoOfFin hk i).1
    let fT : Fin m → Fin n := fun i => (T.orderIsoOfFin hm i).1
    let e := standardSlotEquivOfCardEq T hm
    let d : WickDiagram Mode r E n :=
      VertexDiagram.EvenBlocks.assembleExternalVacuum (Finset.subset_univ T) ext vac
    let dVac : WickDiagram Mode r 0 k :=
      WickDiagram.ofOrderedVacuum (VertexDiagram.orderedDataEquiv order vac)
    d.dysonFixedTimeAmplitude ε β g externalTime σ =
      WickDiagram.dysonFixedTimeAmplitude
        (slotCongrEquiv e ext) ε β g externalTime (σ ∘ fT) *
      dVac.dysonFixedTimeAmplitude ε β g (Fin.elim0 : Fin 0 → ℝ) (σ ∘ f) := by
  cases hm
  cases hk
  intro S order f fT e d dVac
  let dExt : WickDiagram Mode r E T.card := slotCongrEquiv e ext
  have hpair : d.mixedPairingValue ε β externalTime σ =
      dExt.mixedPairingValue ε β externalTime (σ ∘ fT) *
        dVac.mixedPairingValue ε β (Fin.elim0 : Fin 0 → ℝ) (σ ∘ f) :=
    assembleExternalVacuum_mixedPairingEvaluation_eq_mul ε β T ext vac externalTime σ
  let w := fun q => (-1 : ℂ) * g q
  have hvac : dVac.vertexWeight w = vac.vertexWeight w := by
    rw [vac.vertexWeight_eq_prod_vertexLabel_order w order]
    exact orderedVacuum_vertexWeight (VertexDiagram.orderedDataEquiv order vac) w
  have hweight : d.vertexWeight w = dExt.vertexWeight w * dVac.vertexWeight w := by
    rw [hvac, show dExt.vertexWeight w = ext.vertexWeight w from ext.slotCongrEquiv_vertexWeight e w]
    exact VertexDiagram.EvenBlocks.assembleExternalVacuum_vertexWeight (Finset.subset_univ T) ext vac w
  change d.fixedTimeAmplitude ε β w externalTime σ =
    dExt.fixedTimeAmplitude ε β w externalTime (σ ∘ fT) *
      dVac.fixedTimeAmplitude ε β w (Fin.elim0 : Fin 0 → ℝ) (σ ∘ f)
  unfold WickDiagram.fixedTimeAmplitude
  rw [hpair, sourceOrderSign_zero, hweight, one_mul]
  ac_rfl

/-! ## From support fibers to vacuum cancellation -/

/-- A fixed standardized support fiber is the corresponding binary shuffle
integral, with the vacuum factor evaluated at correctly oriented pair endpoints.
This is the bridge from fixed-support integration to the shuffle sum. -/
private theorem standardizedSupportFiber_dysonAmplitude_eq_shuffleIntegral
    (ε : Mode → ℝ) (β : ℝ)
    (g : NumberConservingVertexLabel Mode r → ℂ)
    {E m k : ℕ} (shuffle : SlotShuffle m k)
    (q : {ext : VertexDiagram.EvenBlocks r
          (Common.FieldLabel Mode) (NumberConservingVertexLabel Mode r) E m
          (Finset.univ : Finset (Fin m)) //
          HasNoVacuumComponent ext.vertexGraph} ×
        Combinatorics.VertexDiagram.OrderedData (fun _ : NumberConservingVertexLabel Mode r => Fin (2 * r)) k)
    (externalTime : Fin (2 * E) → ℝ) :
    let p := (VertexDiagram.EvenBlocks.standardizedSupportFiberDataEquiv
      (r := r) (E := E) shuffle).symm q
    let d := (VertexDiagram.EvenBlocks.externalSupportFiberEquiv
      (Finset.subset_univ shuffle.leftSlots)).symm p
    WickDiagram.dysonAmplitude d.1 ε β g externalTime =
      intervalIntegral.orderedSimplexIntegral (m + k) β
        (shuffle.integrand
          (fun σ => WickDiagram.dysonFixedTimeAmplitude q.1.1 ε β g externalTime σ)
          (fun σ => (WickDiagram.ofOrderedVacuum q.2).dysonFixedTimeAmplitude
            ε β g (Fin.elim0 : Fin 0 → ℝ) σ)) := by
  classical
  obtain ⟨p, rfl⟩ := (VertexDiagram.EvenBlocks.standardizedSupportFiberDataEquiv
    (ExternalLabel := Common.FieldLabel Mode) (InternalLabel := NumberConservingVertexLabel Mode r)
    (E := E) shuffle).surjective q
  dsimp only
  rw [Equiv.symm_apply_apply, WickDiagram.dysonAmplitude]
  apply intervalIntegral.orderedSimplexIntegral_congr
  intro σ
  simp only [SlotShuffle.integrand, ← shuffle.leftSlots_orderEmbOfFin,
    ← shuffle.sdiffLeftSlots_orderEmbOfFin]
  exact assembleExternalVacuum_dysonFixedTimeAmplitude_eq_standalone_mul_zeroExternal
    ε β g shuffle.leftSlots (show shuffle.leftSlots.card = m by simp)
    shuffle.card_sdiff_leftSlots p.1.1 p.2 externalTime σ

open Classical in
/-- A fixed-external-label vacuum-free diagram sum is the same as the
unrestricted vacuum-free sum with an exact external-label indicator.
The weight may already impose an independent condition, such as fixing
the physical external-component partition. -/
theorem sum_vacuumFreeFixedWickDiagram_eq_sum_if
    {r E m : ℕ} {M : Type*} [AddCommMonoid M]
    (externalLabel : Fin (2 * E) → Common.FieldLabel Mode)
    [Fintype (VacuumFreeFixedWickDiagram Mode r E m externalLabel)]
    (weight : WickDiagram Mode r E m → M) :
    (∑ d : VacuumFreeFixedWickDiagram Mode r E m externalLabel,
      weight d.1.1) =
      ∑ ext : {d : WickDiagram Mode r E m //
        HasNoVacuumComponent d.vertexGraph},
        if ext.1.externalLabel = externalLabel then weight ext.1 else 0 := by
  classical
  let L (d : WickDiagram Mode r E m) := d.externalLabel = externalLabel
  let V (d : WickDiagram Mode r E m) := HasNoVacuumComponent d.vertexGraph
  rw [← Finset.sum_filter, ← Finset.sum_subtype_eq_sum_filter, Finset.subtype_univ]
  exact Fintype.sum_equiv
    ((Equiv.subtypeSubtypeEquivSubtypeInter L V).trans
      ((Equiv.subtypeEquivRight (fun _ => and_comm)).trans
        (Equiv.subtypeSubtypeEquivSubtypeInter V L).symm)) _ _ (fun _ => rfl)

/-- The ordinary ordered vacuum coefficient is recovered at the integration boundary. -/
private theorem orderedVacuum_dysonAmplitude_eq_orderedContribution
    (ε : Mode → ℝ) (β : ℝ) (hβ : 0 ≤ β) (g : NumberConservingVertexLabel Mode r → ℂ)
    {k : ℕ} (x : VertexDiagram.OrderedData (fun _ : NumberConservingVertexLabel Mode r => Fin (2 * r)) k) :
    (WickDiagram.ofOrderedVacuum x).dysonAmplitude
        ε β g (Fin.elim0 : Fin 0 → ℝ) =
      (-1 : ℂ) ^ k * (∏ q : Fin k, g (x.1 q)) *
        intervalIntegral.orderedSimplexIntegral k β
          (orderedVacuumPairingEvaluation Common.NumberConservingVertexLabel.localLeg ε β x) := by
  rw [WickDiagram.dysonAmplitude, ← intervalIntegral.orderedSimplexIntegral_smul]
  exact intervalIntegral.orderedSimplexIntegral_congr_of_strictAnti (s := ∅) (by simp)
    k β hβ _ _
    (fun σ hσ _ => WickDiagram.ofOrderedVacuum_dysonFixedTimeAmplitude x ε β g σ hσ)

open Classical in
/-- The sum over all fixed-cardinality external-support fibers is one factor
of the Cauchy convolution with the normalized vacuum Dyson series. -/
private theorem fixedSupportFiberSum_eq_cauchyFactor
    {E : ℕ} (ε : Mode → ℝ) (β : ℝ) (hβ : 0 ≤ β)
    (g : NumberConservingVertexLabel Mode r → ℂ)
    (externalLabel : Fin (2 * E) → Common.FieldLabel Mode)
    (externalTime : Fin (2 * E) → ℝ) (m k : ℕ) :
    (∑ T ∈ Finset.powersetCard m (Finset.univ : Finset (Fin (m + k))),
      ∑ p : {ext : VertexDiagram.EvenBlocks r
        (Common.FieldLabel Mode) (NumberConservingVertexLabel Mode r) E (m + k) T //
        HasNoVacuumComponent ext.vertexGraph} ×
        Combinatorics.VertexDiagram (fun _ : NumberConservingVertexLabel Mode r => Fin (2 * r))
          ((Finset.univ : Finset (Fin (m + k))) \ T),
        if p.1.1.externalLabel = externalLabel then
          WickDiagram.dysonAmplitude
            (((VertexDiagram.EvenBlocks.externalSupportFiberEquiv
              (Finset.subset_univ T)).symm p).1 :
                WickDiagram Mode r E (m + k))
            ε β g externalTime
        else 0) =
      vacuumFreeSourceDysonCoefficient
          ε β g externalLabel externalTime m *
        PowerSeries.coeff k (PowerSeries.normalizeByConstantCoeff (Common.dysonTraceSeries (fermionEnergy ε) β (Common.fieldInteractionOn Finset.univ create annihilate Common.NumberConservingVertexLabel.localLeg g))) := by
  classical
  letI : Fintype {T : Finset (Fin (m + k)) // T.card = m} :=
    inferInstanceAs (Fintype (Set.powersetCard (Fin (m + k)) m))
  rw [Finset.sum_subtype
    (p := fun T : Finset (Fin (m + k)) => T.card = m)
    (Finset.powersetCard m (Finset.univ : Finset (Fin (m + k))))
    (fun T => by simp)]
  refine (VertexDiagram.EvenBlocks.sum_leftSlotSet_standardizedSupportFiber
    (r := r) (E := E) (m := m) (k := k) (F := fun d : WickDiagram Mode r E (m + k) =>
      if d.externalLabel = externalLabel then d.dysonAmplitude ε β g externalTime else 0)).trans ?_
  -- Sum shuffles for each fixed pair before separating the two diagram sums.
  unfold vacuumFreeSourceDysonCoefficient
  rw [Finset.sum_comm, Fintype.sum_prod_type,
    sum_vacuumFreeFixedWickDiagram_eq_sum_if
      externalLabel (fun d => d.dysonAmplitude ε β g externalTime),
    ← sum_orderedVacuumDysonContribution_eq_normalizedDysonPartitionCoeff
      (fun _ => dvd_mul_right 2 r) Common.NumberConservingVertexLabel.localLeg ε β g k, Finset.sum_mul]
  refine Finset.sum_congr rfl fun ext _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  let d : WickDiagram Mode r E m := ext.1
  let v := WickDiagram.ofOrderedVacuum x
  calc
    _ = ∑ shuffle : SlotShuffle m k,
          if ext.1.externalLabel = externalLabel then
            intervalIntegral.orderedSimplexIntegral (m + k) β
              (shuffle.integrand (d.dysonFixedTimeAmplitude ε β g externalTime)
                (v.dysonFixedTimeAmplitude ε β g (Fin.elim0 : Fin 0 → ℝ)))
          else 0 :=
      Finset.sum_congr rfl fun shuffle _ => if_congr Iff.rfl
        (standardizedSupportFiber_dysonAmplitude_eq_shuffleIntegral
          ε β g shuffle (ext, x) externalTime) rfl
    _ = _ := by
      rw [Finset.sum_ite_irrel, Finset.sum_const_zero, ite_mul, zero_mul,
        ← orderedVacuum_dysonAmplitude_eq_orderedContribution ε β hβ g x]
      refine if_congr Iff.rfl ?_ rfl
      exact SlotShuffle.sum_orderedSimplexIntegral_integrand_eq_mul_of_measurableLocallyBounded
        m k β _ _
        (d.measurableLocallyBounded_dysonFixedTimeAmplitude ε β g externalTime)
        (v.measurableLocallyBounded_dysonFixedTimeAmplitude ε β g (Fin.elim0 : Fin 0 → ℝ))

open Classical in
/-- The arbitrary-external Dyson coefficient is the Cauchy convolution of
vacuum-free external-insertion coefficients and normalized vacuum coefficients. -/
theorem sourceDysonCoefficient_eq_sum_vacuumFree_mul_normalizedDysonPartitionCoeff
    {E : ℕ} (ε : Mode → ℝ) (β : ℝ) (hβ : 0 ≤ β)
    (g : NumberConservingVertexLabel Mode r → ℂ)
    (externalLabel : Fin (2 * E) → Common.FieldLabel Mode)
    (externalTime : Fin (2 * E) → ℝ) (n : ℕ) :
    sourceDysonCoefficient ε β g externalLabel externalTime n =
      ∑ m ∈ Finset.range (n + 1),
        vacuumFreeSourceDysonCoefficient
          ε β g externalLabel externalTime m *
          PowerSeries.coeff (n - m) (PowerSeries.normalizeByConstantCoeff (Common.dysonTraceSeries (fermionEnergy ε) β (Common.fieldInteractionOn Finset.univ create annihilate Common.NumberConservingVertexLabel.localLeg g))) := by
  classical
  have hfixed :
      (∑ d : FixedWickDiagram Mode r E n externalLabel,
        d.1.dysonAmplitude ε β g externalTime) =
        ∑ d : WickDiagram Mode r E n,
          if d.externalLabel = externalLabel then
            d.dysonAmplitude ε β g externalTime
          else 0 := by
    rw [← Finset.sum_filter, ← Finset.sum_subtype_eq_sum_filter, Finset.subtype_univ]
  unfold sourceDysonCoefficient
  rw [hfixed, VertexDiagram.EvenBlocks.sum_eq_sum_externalSupportFiber]
  have regroup (F : Finset (Fin n) → ℂ) :
      (∑ T : {T : Finset (Fin n) // T ⊆ Finset.univ}, F T.1) =
        ∑ m ∈ Finset.range (n + 1),
          ∑ T ∈ Finset.powersetCard m (Finset.univ : Finset (Fin n)), F T := by
    rw [← Finset.sum_subtype (p := fun T : Finset (Fin n) => T ⊆ Finset.univ)
      ((Finset.univ : Finset (Fin n)).powerset) (fun T => by simp) F,
      Finset.sum_powerset, Finset.card_univ, Fintype.card_fin]
  refine (regroup (fun T =>
    ∑ p : {ext : VertexDiagram.EvenBlocks r (Common.FieldLabel Mode)
        (NumberConservingVertexLabel Mode r) E n T // HasNoVacuumComponent ext.vertexGraph} ×
        VertexDiagram (fun _ : NumberConservingVertexLabel Mode r => Fin (2 * r)) (Finset.univ \ T),
      if p.1.1.externalLabel = externalLabel then
        WickDiagram.dysonAmplitude
          ((VertexDiagram.EvenBlocks.externalSupportFiberEquiv (Finset.subset_univ T)).symm p).1
          ε β g externalTime
      else 0)).trans ?_
  refine Finset.sum_congr rfl fun m hm => ?_
  have hmn : m ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
  rw [← Nat.add_sub_of_le hmn]
  simpa only [Nat.add_sub_cancel_left] using
    (fixedSupportFiberSum_eq_cauchyFactor
      ε β hβ g externalLabel externalTime m (n - m))

/-- The full arbitrary-external Dyson series is the product of its vacuum-free
part and the normalized vacuum partition series. -/
theorem sourceDysonSeries_eq_vacuumFree_mul_normalizedDysonPartitionSeries
    {E : ℕ} (ε : Mode → ℝ) (β : ℝ) (hβ : 0 ≤ β)
    (g : NumberConservingVertexLabel Mode r → ℂ)
    (externalLabel : Fin (2 * E) → Common.FieldLabel Mode)
    (externalTime : Fin (2 * E) → ℝ) :
    sourceDysonSeries ε β g externalLabel externalTime =
      vacuumFreeSourceDysonSeries ε β g externalLabel externalTime *
        PowerSeries.normalizeByConstantCoeff
          (Common.dysonTraceSeries (fermionEnergy ε) β (Common.fieldInteractionOn Finset.univ create annihilate Common.NumberConservingVertexLabel.localLeg g)) := by
  ext n
  rw [PowerSeries.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp only [sourceDysonSeries, vacuumFreeSourceDysonSeries,
    PowerSeries.coeff_mk]
  exact sourceDysonCoefficient_eq_sum_vacuumFree_mul_normalizedDysonPartitionCoeff
    ε β hβ g externalLabel externalTime n

/-- Partition-function normalization of the diagrammatic arbitrary-external Dyson series
removes exactly the pure-vacuum connected components. Distinct components
meeting the external sector need not be connected to one another. -/
theorem partitionFunctionNormalizedSourceDysonSeries_eq_vacuumFreeSourceDysonSeries
    {E : ℕ} (ε : Mode → ℝ) (β : ℝ) (hβ : 0 ≤ β)
    (g : NumberConservingVertexLabel Mode r → ℂ)
    (externalLabel : Fin (2 * E) → Common.FieldLabel Mode)
    (externalTime : Fin (2 * E) → ℝ) :
    partitionFunctionNormalizedSourceDysonSeries ε β g externalLabel externalTime =
      vacuumFreeSourceDysonSeries ε β g externalLabel externalTime := by
  rw [partitionFunctionNormalizedSourceDysonSeries,
    Common.mul_inv_normalizedDysonTraceSeries_eq_iff]
  exact sourceDysonSeries_eq_vacuumFree_mul_normalizedDysonPartitionSeries
    ε β hβ g externalLabel externalTime

end Fermionic
end SecondQuantization
