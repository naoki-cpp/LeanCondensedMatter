import LeanCondensedMatter.Math.Combinatorics.Shuffle.SlotShuffle
import LeanCondensedMatter.Math.Analysis.OrderedSimplex.Integral
import LeanCondensedMatter.Math.Combinatorics.PerfectPairing.VertexDiagram
import LeanCondensedMatter.SecondQuantization.Common.Diagrammatics.ExternalInsertion.SlotSplit.SupportStandardization
import LeanCondensedMatter.SecondQuantization.Common.Diagrammatics.ExternalInsertion.Components.OwnerSlotCongr
import LeanCondensedMatter.SecondQuantization.Fermionic.Diagrammatics.ExternalInsertion.Amplitude

set_option linter.style.header false

/-!
# Ordered-simplex amplitudes and interaction-order orbit sums

## Ordered-simplex amplitudes of external-insertion diagrams

Integrate one diagram's fixed-time amplitude, with or without the Dyson sign, using either its
consecutive interaction slots or an explicit interaction order. Component factorization and
shuffle sums are separate consumers of these amplitudes.

## External-insertion Dyson integral orbits

Reindex fixed-partition diagram sums and transport integrated amplitudes along interaction-owner shuffles.
-/

namespace SecondQuantization
namespace Fermionic

open Common

variable {Mode : Type*} [LinearOrder Mode] [Fintype Mode]

/-- Ordered-simplex contribution of one arbitrary external-insertion diagram, before the Dyson
sign. -/
noncomputable def ExternalInsertionWickDiagram.orderedSimplexContribution
    {E n : ℕ} (d : ExternalInsertionWickDiagram Mode E n)
    (ε : Mode → ℝ) (β : ℝ) (g : QuarticVertexLabel Mode → ℂ)
    (externalTime : Fin (2 * E) → ℝ) : ℂ :=
  intervalIntegral.orderedSimplexIntegral n β
    (fun σ => d.fixedTimeAmplitude ε β g externalTime σ)

/-- Integrated arbitrary-external-insertion amplitude including the order-`n` Dyson sign. -/
noncomputable def ExternalInsertionWickDiagram.dysonAmplitude
    {E n : ℕ} (d : ExternalInsertionWickDiagram Mode E n)
    (ε : Mode → ℝ) (β : ℝ) (g : QuarticVertexLabel Mode → ℂ)
    (externalTime : Fin (2 * E) → ℝ) : ℂ :=
  (-1 : ℂ) ^ n * d.orderedSimplexContribution ε β g externalTime


/-- Dyson amplitude with the interaction vertices assigned to the ordered-simplex slots by an
explicit global interaction order. -/
noncomputable def ExternalInsertionWickDiagram.orderedDysonAmplitude
    {E n : ℕ} (d : ExternalInsertionWickDiagram Mode E n)
    (ε : Mode → ℝ) (β : ℝ) (g : QuarticVertexLabel Mode → ℂ)
    (externalTime : Fin (2 * E) → ℝ)
    (order : (Fin (Finset.univ : Finset (Fin n)).card ≃ ↥(Finset.univ : Finset (Fin n)))) : ℂ :=
  intervalIntegral.orderedSimplexIntegral
    (Finset.univ : Finset (Fin n)).card β
    (fun τ =>
      d.dysonFixedTimeAmplitude ε β g externalTime
        (fun v => τ (order.symm ⟨v, Finset.mem_univ v⟩)))

/-- Integrating the Dyson-signed fixed-time amplitude is the integrated Dyson amplitude. -/
theorem ExternalInsertionWickDiagram.orderedSimplexIntegral_dysonFixedTimeAmplitude
    {E n : ℕ} (d : ExternalInsertionWickDiagram Mode E n)
    (ε : Mode → ℝ) (β : ℝ) (g : QuarticVertexLabel Mode → ℂ)
    (externalTime : Fin (2 * E) → ℝ) :
    intervalIntegral.orderedSimplexIntegral n β
        (fun σ => d.dysonFixedTimeAmplitude ε β g externalTime σ) =
      d.dysonAmplitude ε β g externalTime := by
  unfold ExternalInsertionWickDiagram.dysonFixedTimeAmplitude
    ExternalInsertionWickDiagram.dysonAmplitude
    ExternalInsertionWickDiagram.orderedSimplexContribution
  exact intervalIntegral.orderedSimplexIntegral_smul n β
    ((-1 : ℂ) ^ n) (fun σ => d.fixedTimeAmplitude ε β g externalTime σ)

/-- The physical Dyson amplitude is the ordered-simplex amplitude for
the increasing ambient interaction order. No factorial is introduced. -/
theorem ExternalInsertionWickDiagram.orderedDysonAmplitude_canonicalOrder
    {E n : ℕ} (d : ExternalInsertionWickDiagram Mode E n)
    (ε : Mode → ℝ) (β : ℝ) (g : QuarticVertexLabel Mode → ℂ)
    (externalTime : Fin (2 * E) → ℝ) :
    d.orderedDysonAmplitude ε β g externalTime
      ((Finset.univ : Finset (Fin n)).orderIsoOfFin rfl).toEquiv =
      d.dysonAmplitude ε β g externalTime := by
  classical
  unfold ExternalInsertionWickDiagram.orderedDysonAmplitude
  rw [← d.orderedSimplexIntegral_dysonFixedTimeAmplitude ε β g externalTime]
  have hcard : (Finset.univ : Finset (Fin n)).card = n := by simp
  rw [intervalIntegral.orderedSimplexIntegral_cast hcard β _]
  apply intervalIntegral.orderedSimplexIntegral_congr
  intro τ
  apply congrArg (d.dysonFixedTimeAmplitude ε β g externalTime)
  funext v
  apply congrArg τ
  apply Fin.ext
  simp only [Fin.val_cast]
  change (((Finset.univ : Finset (Fin n)).orderIsoOfFin rfl).symm
    ⟨v, Finset.mem_univ v⟩).val = v.val
  exact Combinatorics.univ_orderIsoOfFin_symm_val rfl _


/-- The *integrated* physical Dyson contribution is invariant when
interaction-vertex slots are relabeled together with the global
interaction order.

The key input is exact equality of the **full** Dyson-signed Wick
amplitudes on injective-time assignments. On the ordered simplex,
injectivity follows from strict antitonicity almost everywhere; the
strict-chamber congruence already accounts for the lower-dimensional
time-collision set. Importantly, the order must be transported along
`e`: the canonical-order integral need not be invariant under an
arbitrary permutation when the order is held fixed. -/
theorem ExternalInsertionWickDiagram.orderedDysonAmplitude_slotCongr
    {E n : ℕ} (d : ExternalInsertionWickDiagram Mode E n)
    (e : ↥(Finset.univ : Finset (Fin n)) ≃
      ↥(Finset.univ : Finset (Fin n)))
    (ε : Mode → ℝ) (β : ℝ) (hβ : 0 ≤ β)
    (g : QuarticVertexLabel Mode → ℂ)
    (externalTime : Fin (2 * E) → ℝ)
    (order : (Fin (Finset.univ : Finset (Fin n)).card ≃ ↥(Finset.univ : Finset (Fin n)))) :
    d.orderedDysonAmplitude ε β g externalTime order =
      ExternalInsertionWickDiagram.orderedDysonAmplitude (d.slotCongr e) ε β g externalTime
        (order.trans e) := by
  unfold ExternalInsertionWickDiagram.orderedDysonAmplitude
  refine intervalIntegral.orderedSimplexIntegral_congr_of_strictAnti _ β hβ _ _ ?_
  intro τ hτ _
  have htime : Function.Injective
      (fun v : Fin n => τ (order.symm ⟨v, Finset.mem_univ v⟩)) := by
    intro a b hab
    exact congrArg Subtype.val (order.symm.injective (hτ.injective hab))
  unfold ExternalInsertionWickDiagram.dysonFixedTimeAmplitude
  exact (congrArg (fun a : ℂ => (-1 : ℂ) ^ n * a)
    (d.slotCongr_fixedTimeAmplitude_eq_of_injective e ε β g externalTime
      (fun v => τ (order.symm ⟨v, Finset.mem_univ v⟩))
      htime)).symm


/-- A canonical Dyson integral of one **physical** diagram is the
ordered-simplex amplitude of its relabeled diagram with the global
interaction order transported accordingly. This is the exact termwise
bridge needed before reindexing the physical fixed-partition fiber:
it does **not** assert invariance of individual canonical Dyson
integrals under arbitrary interaction-slot permutations. -/
theorem ExternalInsertionWickDiagram.dysonAmplitude_eq_slotCongr_orderedDysonAmplitude
    {E n : ℕ} (d : ExternalInsertionWickDiagram Mode E n)
    (e : ↥(Finset.univ : Finset (Fin n)) ≃
      ↥(Finset.univ : Finset (Fin n)))
    (ε : Mode → ℝ) (β : ℝ) (hβ : 0 ≤ β)
    (g : QuarticVertexLabel Mode → ℂ)
    (externalTime : Fin (2 * E) → ℝ) :
    d.dysonAmplitude ε β g externalTime =
      ExternalInsertionWickDiagram.orderedDysonAmplitude (d.slotCongr e)
        ε β g externalTime
        (((Finset.univ : Finset (Fin n)).orderIsoOfFin rfl).toEquiv.trans e) := by
  calc
    d.dysonAmplitude ε β g externalTime =
        d.orderedDysonAmplitude ε β g externalTime
          ((Finset.univ : Finset (Fin n)).orderIsoOfFin rfl).toEquiv :=
      (d.orderedDysonAmplitude_canonicalOrder ε β g externalTime).symm
    _ = _ :=
      d.orderedDysonAmplitude_slotCongr e ε β hβ g externalTime
        ((Finset.univ : Finset (Fin n)).orderIsoOfFin rfl).toEquiv

end Fermionic
end SecondQuantization

namespace SecondQuantization
namespace Fermionic

open Common

variable {Mode : Type*} [LinearOrder Mode] [Fintype Mode]

/-- Relabeling the **physical** interaction vertices converts its canonical
Dyson integral into the corresponding transported-order integral of the
original Wick diagram. This is the reverse direction of
`dysonAmplitude_eq_slotCongr_orderedDysonAmplitude`, and notably it does
*not* identify the two canonical-order integrals. -/
theorem ExternalInsertionWickDiagram.slotCongr_dysonAmplitude_eq_orderedDysonAmplitude
    {E n : ℕ} (d : ExternalInsertionWickDiagram Mode E n)
    (e : ↥(Finset.univ : Finset (Fin n)) ≃
      ↥(Finset.univ : Finset (Fin n)))
    (ε : Mode → ℝ) (β : ℝ) (hβ : 0 ≤ β)
    (g : QuarticVertexLabel Mode → ℂ)
    (externalTime : Fin (2 * E) → ℝ) :
    ExternalInsertionWickDiagram.dysonAmplitude (d.slotCongr e)
      ε β g externalTime =
      d.orderedDysonAmplitude ε β g externalTime
        (((Finset.univ : Finset (Fin n)).orderIsoOfFin rfl).toEquiv.trans e.symm) := by
  have hback : (d.slotCongr e).slotCongr e.symm = d :=
    (ExternalInsertionDiagram.slotCongrEquiv
      (E := E) (ExternalLabel := Common.FieldLabel Mode)
      (InternalLabel := QuarticVertexLabel Mode) e).left_inv d
  simpa only [hback] using
    (ExternalInsertionWickDiagram.dysonAmplitude_eq_slotCongr_orderedDysonAmplitude
      (d.slotCongr e) e.symm ε β hβ g externalTime)

open Classical in
/-- Reindex **all physically connected Wick-block families** while
preserving the external source labels of the assembled physical diagram,
independently of a block-dependent source-label type. The canonical
Dyson integral becomes its corresponding transported-order integral.
No local ordered-simplex integral is factorized in isolation. -/
theorem ExternalInsertionBlockLayout.sum_ownerSlotCongr_connectedDyson_eq_ordered_globalLabels
    {E n : ℕ}
    (layout : ExternalInsertionBlockLayout E n) (e : Fin n ≃ Fin n)
    (anchor : Fin (2 * E))
    (labels : Fin (2 * E) → Common.FieldLabel Mode)
    (ε : Mode → ℝ) (β : ℝ) (hβ : 0 ≤ β)
    (g : QuarticVertexLabel Mode → ℂ)
    (externalTime : Fin (2 * E) → ℝ) :
    (∑ G : (layout.ownerSlotCongr e).ConnectedBlockFamily
        (ExternalLabel := Common.FieldLabel Mode)
        (InternalLabel := QuarticVertexLabel Mode),
      if ((layout.ownerSlotCongr e).assembleDiagram
          (Finset.univ : Finset (Fin n)) (fun B => (G B).1)).externalLabel = labels then
        ExternalInsertionWickDiagram.dysonAmplitude
          ((layout.ownerSlotCongr e).assembleDiagram
            (Finset.univ : Finset (Fin n)) (fun B => (G B).1))
          ε β g externalTime
      else 0) =
      ∑ F : layout.ConnectedBlockFamily
          (ExternalLabel := Common.FieldLabel Mode)
          (InternalLabel := QuarticVertexLabel Mode),
        if (layout.assembleDiagram
            (Finset.univ : Finset (Fin n)) (fun B => (F B).1)).externalLabel = labels then
          ExternalInsertionWickDiagram.orderedDysonAmplitude
            (layout.assembleDiagram (Finset.univ : Finset (Fin n)) (fun B => (F B).1))
            ε β g externalTime
            (((Finset.univ : Finset (Fin n)).orderIsoOfFin rfl).toEquiv.trans
              (fullInteractionSlotEquiv e).symm)
        else 0 := by
  classical
  let S : Finset (Fin n) := Finset.univ
  let V := {d : ExternalInsertionWickDiagram Mode E n // HasNoVacuumComponent d.vertexGraph}
  let eV : V ≃ V :=
    ExternalInsertionDiagram.vacuumFreeSlotCongrEquiv (fullInteractionSlotEquiv e)
  let P (L : ExternalInsertionBlockLayout E n) :=
    {d : V // d.1.externalBlockLayout d.2 anchor = L}
  let eP : P layout ≃ P (layout.ownerSlotCongr e) :=
    Equiv.subtypeEquiv eV (fun d => by
      change d.1.externalBlockLayout d.2 anchor = layout ↔
        (eV d).1.externalBlockLayout (eV d).2 anchor = layout.ownerSlotCongr e
      have h := d.1.externalBlockLayout_slotCongr e d.2 (eV d).2 anchor
      change (eV d).1.externalBlockLayout (eV d).2 anchor =
        (d.1.externalBlockLayout d.2 anchor).ownerSlotCongr e at h
      rw [h]
      constructor
      · intro hl
        rw [hl]
      · intro hl
        apply ExternalInsertionBlockLayout.ext_of_partition_owner
        · have hp := congrArg (fun L : ExternalInsertionBlockLayout E n => L.partition) hl
          exact hp
        · intro v
          have hv := congrArg
            (fun L : ExternalInsertionBlockLayout E n =>
              (L.interactionOwner (e v) : Finset (Fin (2 * E)))) hl
          simpa only [ExternalInsertionBlockLayout.ownerSlotCongr_interactionOwner] using hv)
  let f := layout.connectedBlockFamilyEquivFiber
    (ExternalLabel := Common.FieldLabel Mode) (InternalLabel := QuarticVertexLabel Mode) anchor
  let f' := (layout.ownerSlotCongr e).connectedBlockFamilyEquivFiber
    (ExternalLabel := Common.FieldLabel Mode) (InternalLabel := QuarticVertexLabel Mode) anchor
  let φ := f.trans (eP.trans f'.symm)
  symm
  refine Fintype.sum_equiv φ _ _ ?_
  intro F
  have hdiagram :
      (layout.ownerSlotCongr e).assembleDiagram S (fun B => (φ F B).1) =
        (layout.assembleDiagram S (fun B => (F B).1)).slotCongr (fullInteractionSlotEquiv e) := by
    have hh : f' (φ F) = eP (f F) := by
      change f' (f'.symm (eP (f F))) = _
      exact f'.apply_symm_apply _
    exact congrArg (fun d => d.1.1) hh
  rw [hdiagram, ExternalInsertionDiagram.slotCongr_externalLabel]
  exact if_congr Iff.rfl
    (ExternalInsertionWickDiagram.slotCongr_dysonAmplitude_eq_orderedDysonAmplitude
      (layout.assembleDiagram S (fun B => (F B).1))
      (fullInteractionSlotEquiv e) ε β hβ g externalTime).symm rfl


open Classical in
/-- At fixed physical external partition and interaction sizes, the
**actual global source-label-constrained Dyson sum** for one owner shuffle
is the transported-order sum for a fixed reference owner shuffle. -/
theorem ExternalInsertionBlockLayout.sum_ofFamilyShuffle_connectedDyson_eq_referenceOrdered
    {E n : ℕ} (anchor : Fin (2 * E))
    (π : Finpartition (Finset.univ : Finset (Fin (2 * E))))
    (heven : ∀ B : π.parts, Even (B : Finset (Fin (2 * E))).card)
    {size : π.parts → ℕ}
    (σ τ : Combinatorics.FamilySlotShuffleTo size n)
    (labels : Fin (2 * E) → Common.FieldLabel Mode)
    (ε : Mode → ℝ) (β : ℝ) (hβ : 0 ≤ β)
    (g : QuarticVertexLabel Mode → ℂ)
    (externalTime : Fin (2 * E) → ℝ) :
    (∑ G : (ExternalInsertionBlockLayout.ofFamilyShuffle π heven τ).ConnectedBlockFamily
        (ExternalLabel := Common.FieldLabel Mode)
        (InternalLabel := QuarticVertexLabel Mode),
      if ((ExternalInsertionBlockLayout.ofFamilyShuffle π heven τ).assembleDiagram
          (Finset.univ : Finset (Fin n)) (fun B => (G B).1)).externalLabel = labels then
        ExternalInsertionWickDiagram.dysonAmplitude
          ((ExternalInsertionBlockLayout.ofFamilyShuffle π heven τ).assembleDiagram
            (Finset.univ : Finset (Fin n)) (fun B => (G B).1))
          ε β g externalTime
      else 0) =
      ∑ F : (ExternalInsertionBlockLayout.ofFamilyShuffle π heven σ).ConnectedBlockFamily
          (ExternalLabel := Common.FieldLabel Mode)
          (InternalLabel := QuarticVertexLabel Mode),
        if ((ExternalInsertionBlockLayout.ofFamilyShuffle π heven σ).assembleDiagram
            (Finset.univ : Finset (Fin n)) (fun B => (F B).1)).externalLabel = labels then
          ExternalInsertionWickDiagram.orderedDysonAmplitude
            ((ExternalInsertionBlockLayout.ofFamilyShuffle π heven σ).assembleDiagram
              (Finset.univ : Finset (Fin n)) (fun B => (F B).1))
            ε β g externalTime
            (((Finset.univ : Finset (Fin n)).orderIsoOfFin rfl).toEquiv.trans
              (fullInteractionSlotEquiv (σ.ambientRelabel τ)).symm)
        else 0 := by
  have h :=
    ExternalInsertionBlockLayout.sum_ownerSlotCongr_connectedDyson_eq_ordered_globalLabels
      (ExternalInsertionBlockLayout.ofFamilyShuffle π heven σ)
      (σ.ambientRelabel τ) anchor labels ε β hβ g externalTime
  rw [ExternalInsertionBlockLayout.ofFamilyShuffle_ownerSlotCongr π heven σ τ] at h
  exact h

open Classical in
/-- The actual finite physical Dyson coefficient in a prescribed
external-component partition and a prescribed interaction-size vector
equals the complete owner-shuffle orbit on a single reference connected family.
The left side is the genuine physical Wick-diagram fiber, not a
definition in terms of separately assembled blocks.

The right side retains the true integrated, transported global orders:
there is no symmetry assumption on an individual canonical ordered
simplex. This is the fixed-size physical coefficient identity; summing
all size vectors and comparing with the graph-component shuffle orbit
remain separate operations. -/
theorem ExternalInsertionBlockLayout.sum_physicalFixedSizeDyson_eq_referenceOrdered
    {E n : ℕ}
    (anchor : Fin (2 * E))
    (π : Finpartition (Finset.univ : Finset (Fin (2 * E))))
    (heven : ∀ B : π.parts, Even (B : Finset (Fin (2 * E))).card)
    {size : π.parts → ℕ}
    (σ : Combinatorics.FamilySlotShuffleTo size n)
    (labels : Fin (2 * E) → Common.FieldLabel Mode)
    (ε : Mode → ℝ) (β : ℝ) (hβ : 0 ≤ β)
    (g : QuarticVertexLabel Mode → ℂ)
    (externalTime : Fin (2 * E) → ℝ) :
    (∑ d : {d : {d : {d : ExternalInsertionWickDiagram Mode E n //
          HasNoVacuumComponent d.vertexGraph} //
          externalComponentPartition d.1.vertexGraph = π} //
        ((ExternalInsertionBlockLayout.fixedPartitionPhysicalSizeShuffleEquiv
          (E := E) (N := n) (ExternalLabel := Common.FieldLabel Mode)
          (InternalLabel := QuarticVertexLabel Mode) anchor π heven) d).1.1 = size},
      if d.1.1.1.externalLabel = labels then
        d.1.1.1.dysonAmplitude ε β g externalTime else 0) =
      ∑ τ : Combinatorics.FamilySlotShuffleTo size n,
        ∑ F : (ExternalInsertionBlockLayout.ofFamilyShuffle π heven σ).ConnectedBlockFamily
            (ExternalLabel := Common.FieldLabel Mode)
            (InternalLabel := QuarticVertexLabel Mode),
          if ((ExternalInsertionBlockLayout.ofFamilyShuffle π heven σ).assembleDiagram
              (Finset.univ : Finset (Fin n)) (fun B => (F B).1)).externalLabel = labels then
            ExternalInsertionWickDiagram.orderedDysonAmplitude
              ((ExternalInsertionBlockLayout.ofFamilyShuffle π heven σ).assembleDiagram
                (Finset.univ : Finset (Fin n)) (fun B => (F B).1))
              ε β g externalTime
              (((Finset.univ : Finset (Fin n)).orderIsoOfFin rfl).toEquiv.trans
                (fullInteractionSlotEquiv (σ.ambientRelabel τ)).symm)
          else 0 := by
  classical
  let e := ExternalInsertionBlockLayout.fixedPartitionPhysicalFixedSizeEquiv
    (E := E) (N := n) (ExternalLabel := Common.FieldLabel Mode)
    (InternalLabel := QuarticVertexLabel Mode) anchor π heven size
  let weight : {d : {d : {d : ExternalInsertionWickDiagram Mode E n //
      HasNoVacuumComponent d.vertexGraph} //
      externalComponentPartition d.1.vertexGraph = π} //
    ((ExternalInsertionBlockLayout.fixedPartitionPhysicalSizeShuffleEquiv
      (E := E) (N := n) (ExternalLabel := Common.FieldLabel Mode)
      (InternalLabel := QuarticVertexLabel Mode) anchor π heven) d).1.1 = size} → ℂ :=
    fun d => if d.1.1.1.externalLabel = labels then
      d.1.1.1.dysonAmplitude ε β g externalTime else 0
  have hdiagram (τ : Combinatorics.FamilySlotShuffleTo size n)
      (F : (ExternalInsertionBlockLayout.ofFamilyShuffle π heven τ).ConnectedBlockFamily
        (ExternalLabel := Common.FieldLabel Mode)
        (InternalLabel := QuarticVertexLabel Mode)) :
      (e.symm ⟨τ, F⟩).1.1.1 =
        (ExternalInsertionBlockLayout.ofFamilyShuffle π heven τ).assembleDiagram
          (Finset.univ : Finset (Fin n)) (fun B => (F B).1) := by
    rfl
  calc
    _ = ∑ z : Σ τ : Combinatorics.FamilySlotShuffleTo size n,
          (ExternalInsertionBlockLayout.ofFamilyShuffle π heven τ).ConnectedBlockFamily
            (ExternalLabel := Common.FieldLabel Mode)
            (InternalLabel := QuarticVertexLabel Mode),
          weight (e.symm z) := by
        exact (Equiv.sum_comp e.symm weight).symm
    _ = ∑ τ : Combinatorics.FamilySlotShuffleTo size n,
          ∑ F : (ExternalInsertionBlockLayout.ofFamilyShuffle π heven τ).ConnectedBlockFamily
              (ExternalLabel := Common.FieldLabel Mode)
              (InternalLabel := QuarticVertexLabel Mode),
            if ((ExternalInsertionBlockLayout.ofFamilyShuffle π heven τ).assembleDiagram
                (Finset.univ : Finset (Fin n)) (fun B => (F B).1)).externalLabel = labels then
              ExternalInsertionWickDiagram.dysonAmplitude
                ((ExternalInsertionBlockLayout.ofFamilyShuffle π heven τ).assembleDiagram
                  (Finset.univ : Finset (Fin n)) (fun B => (F B).1))
                ε β g externalTime
            else 0 := by
        rw [Fintype.sum_sigma]
        apply Finset.sum_congr rfl
        intro τ _
        apply Finset.sum_congr rfl
        intro F _
        dsimp only [weight]
        rw [hdiagram τ F]
    _ = _ := by
      apply Finset.sum_congr rfl
      intro τ _
      exact ExternalInsertionBlockLayout.sum_ofFamilyShuffle_connectedDyson_eq_referenceOrdered
        anchor π heven σ τ labels ε β hβ g externalTime

end Fermionic
end SecondQuantization
