import LeanCondensedMatter.SecondQuantization.Fermionic.Diagrammatics.ExternalInsertion.Integral.Amplitude

set_option linter.style.header false

/-!
# External-insertion Dyson integral orbits

Reindex fixed-partition diagram sums and transport integrated amplitudes along interaction-owner shuffles.
-/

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
      (E := E) (ExternalLabel := ExternalFieldLabel Mode)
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
    (labels : Fin (2 * E) → ExternalFieldLabel Mode)
    (ε : Mode → ℝ) (β : ℝ) (hβ : 0 ≤ β)
    (g : QuarticVertexLabel Mode → ℂ)
    (externalTime : Fin (2 * E) → ℝ) :
    (∑ G : (layout.ownerSlotCongr e).ConnectedBlockFamily
        (ExternalLabel := ExternalFieldLabel Mode)
        (InternalLabel := QuarticVertexLabel Mode),
      if ((layout.ownerSlotCongr e).assembleDiagram
          (Finset.univ : Finset (Fin n)) G.1).externalLabel = labels then
        ExternalInsertionWickDiagram.dysonAmplitude
          ((layout.ownerSlotCongr e).assembleDiagram
            (Finset.univ : Finset (Fin n)) G.1)
          ε β g externalTime
      else 0) =
      ∑ F : layout.ConnectedBlockFamily
          (ExternalLabel := ExternalFieldLabel Mode)
          (InternalLabel := QuarticVertexLabel Mode),
        if (layout.assembleDiagram
            (Finset.univ : Finset (Fin n)) F.1).externalLabel = labels then
          ExternalInsertionWickDiagram.orderedDysonAmplitude
            (layout.assembleDiagram (Finset.univ : Finset (Fin n)) F.1)
            ε β g externalTime
            (((Finset.univ : Finset (Fin n)).orderIsoOfFin rfl).toEquiv.trans
              (fullInteractionSlotEquiv e).symm)
        else 0 := by
  symm
  refine Fintype.sum_equiv (layout.ownerSlotCongrConnectedBlockFamilyEquiv e) _ _ ?_
  intro F
  have hfamily :
      (layout.ownerSlotCongrConnectedBlockFamilyEquiv e F).1 =
        layout.ownerSlotCongrBlockFamily e F.1 := by
    funext B
    exact layout.ownerSlotCongrConnectedBlockFamilyEquiv_apply e F B
  rw [hfamily, layout.assembleDiagram_ownerSlotCongr e F.1,
    ExternalInsertionDiagram.slotCongr_externalLabel]
  exact if_congr Iff.rfl
    (ExternalInsertionWickDiagram.slotCongr_dysonAmplitude_eq_orderedDysonAmplitude
      (layout.assembleDiagram (Finset.univ : Finset (Fin n)) F.1)
      (fullInteractionSlotEquiv e) ε β hβ g externalTime).symm rfl


open Classical in
/-- At fixed physical external partition and interaction sizes, the
**actual global source-label-constrained Dyson sum** for one owner shuffle
is the transported-order sum for a fixed reference owner shuffle. -/
theorem ExternalInsertionBlockLayout.sum_ofFamilyShuffle_connectedDyson_eq_referenceOrdered
    {E n : ℕ}
    (π : Finpartition (Finset.univ : Finset (Fin (2 * E))))
    (heven : ∀ B : π.parts, Even (B : Finset (Fin (2 * E))).card)
    {size : π.parts → ℕ}
    (σ τ : Combinatorics.FamilySlotShuffleTo size n)
    (labels : Fin (2 * E) → ExternalFieldLabel Mode)
    (ε : Mode → ℝ) (β : ℝ) (hβ : 0 ≤ β)
    (g : QuarticVertexLabel Mode → ℂ)
    (externalTime : Fin (2 * E) → ℝ) :
    (∑ G : (ExternalInsertionBlockLayout.ofFamilyShuffle π heven τ).ConnectedBlockFamily
        (ExternalLabel := ExternalFieldLabel Mode)
        (InternalLabel := QuarticVertexLabel Mode),
      if ((ExternalInsertionBlockLayout.ofFamilyShuffle π heven τ).assembleDiagram
          (Finset.univ : Finset (Fin n)) G.1).externalLabel = labels then
        ExternalInsertionWickDiagram.dysonAmplitude
          ((ExternalInsertionBlockLayout.ofFamilyShuffle π heven τ).assembleDiagram
            (Finset.univ : Finset (Fin n)) G.1)
          ε β g externalTime
      else 0) =
      ∑ F : (ExternalInsertionBlockLayout.ofFamilyShuffle π heven σ).ConnectedBlockFamily
          (ExternalLabel := ExternalFieldLabel Mode)
          (InternalLabel := QuarticVertexLabel Mode),
        if ((ExternalInsertionBlockLayout.ofFamilyShuffle π heven σ).assembleDiagram
            (Finset.univ : Finset (Fin n)) F.1).externalLabel = labels then
          ExternalInsertionWickDiagram.orderedDysonAmplitude
            ((ExternalInsertionBlockLayout.ofFamilyShuffle π heven σ).assembleDiagram
              (Finset.univ : Finset (Fin n)) F.1)
            ε β g externalTime
            (((Finset.univ : Finset (Fin n)).orderIsoOfFin rfl).toEquiv.trans
              (fullInteractionSlotEquiv (σ.ambientRelabel τ)).symm)
        else 0 := by
  have h :=
    ExternalInsertionBlockLayout.sum_ownerSlotCongr_connectedDyson_eq_ordered_globalLabels
      (ExternalInsertionBlockLayout.ofFamilyShuffle π heven σ)
      (σ.ambientRelabel τ) labels ε β hβ g externalTime
  rw [ExternalInsertionBlockLayout.ofFamilyShuffle_ownerSlotCongr π heven σ τ] at h
  exact h

open Classical in
/-- The full finite sum over actual physical owner shuffles of fixed
local sizes equals the ordered Dyson orbit of one reference owner
assignment. All physical external source labels and paired legs are
retained, with no extra internal permutation factor. -/
theorem ExternalInsertionBlockLayout.sum_allOwnerShuffles_connectedDyson_eq_referenceOrdered
    {E n : ℕ}
    (π : Finpartition (Finset.univ : Finset (Fin (2 * E))))
    (heven : ∀ B : π.parts, Even (B : Finset (Fin (2 * E))).card)
    {size : π.parts → ℕ}
    (σ : Combinatorics.FamilySlotShuffleTo size n)
    (labels : Fin (2 * E) → ExternalFieldLabel Mode)
    (ε : Mode → ℝ) (β : ℝ) (hβ : 0 ≤ β)
    (g : QuarticVertexLabel Mode → ℂ)
    (externalTime : Fin (2 * E) → ℝ) :
    (∑ τ : Combinatorics.FamilySlotShuffleTo size n,
      ∑ G : (ExternalInsertionBlockLayout.ofFamilyShuffle π heven τ).ConnectedBlockFamily
          (ExternalLabel := ExternalFieldLabel Mode)
          (InternalLabel := QuarticVertexLabel Mode),
        if ((ExternalInsertionBlockLayout.ofFamilyShuffle π heven τ).assembleDiagram
            (Finset.univ : Finset (Fin n)) G.1).externalLabel = labels then
          ExternalInsertionWickDiagram.dysonAmplitude
            ((ExternalInsertionBlockLayout.ofFamilyShuffle π heven τ).assembleDiagram
              (Finset.univ : Finset (Fin n)) G.1)
            ε β g externalTime
        else 0) =
      ∑ τ : Combinatorics.FamilySlotShuffleTo size n,
        ∑ F : (ExternalInsertionBlockLayout.ofFamilyShuffle π heven σ).ConnectedBlockFamily
            (ExternalLabel := ExternalFieldLabel Mode)
            (InternalLabel := QuarticVertexLabel Mode),
          if ((ExternalInsertionBlockLayout.ofFamilyShuffle π heven σ).assembleDiagram
              (Finset.univ : Finset (Fin n)) F.1).externalLabel = labels then
            ExternalInsertionWickDiagram.orderedDysonAmplitude
              ((ExternalInsertionBlockLayout.ofFamilyShuffle π heven σ).assembleDiagram
                (Finset.univ : Finset (Fin n)) F.1)
              ε β g externalTime
              (((Finset.univ : Finset (Fin n)).orderIsoOfFin rfl).toEquiv.trans
                (fullInteractionSlotEquiv (σ.ambientRelabel τ)).symm)
          else 0 := by
  apply Finset.sum_congr rfl
  intro τ _
  exact ExternalInsertionBlockLayout.sum_ofFamilyShuffle_connectedDyson_eq_referenceOrdered
    π heven σ τ labels ε β hβ g externalTime

open Classical in
/-- At fixed interaction sizes, the complete physical owner-shuffle Dyson
sum can be expressed using **one owner-independent standardized family**
of preconnected Wick diagrams. The canonical Dyson terms on the physical
side are replaced by genuine transported-order integrals, not by
individual permutation-invariant canonical integrals.

The reference owner shuffle is used only to assemble the representative
physical diagram. All four-leg pairing data, vertex labels, external
source labels and empty interaction fibers remain present in the
standardized domain. This is the fixed-size sum-level reindexing needed
before comparison with the component-interaction shuffle orbit. -/
theorem ExternalInsertionBlockLayout.sum_allOwnerShuffles_connectedDyson_eq_standardizedOrbit
    {E n : ℕ}
    (π : Finpartition (Finset.univ : Finset (Fin (2 * E))))
    (heven : ∀ B : π.parts, Even (B : Finset (Fin (2 * E))).card)
    {size : π.parts → ℕ}
    (σ : Combinatorics.FamilySlotShuffleTo size n)
    (labels : Fin (2 * E) → ExternalFieldLabel Mode)
    (ε : Mode → ℝ) (β : ℝ) (hβ : 0 ≤ β)
    (g : QuarticVertexLabel Mode → ℂ)
    (externalTime : Fin (2 * E) → ℝ) :
    (∑ τ : Combinatorics.FamilySlotShuffleTo size n,
      ∑ G : (ExternalInsertionBlockLayout.ofFamilyShuffle π heven τ).ConnectedBlockFamily
          (ExternalLabel := ExternalFieldLabel Mode)
          (InternalLabel := QuarticVertexLabel Mode),
        if ((ExternalInsertionBlockLayout.ofFamilyShuffle π heven τ).assembleDiagram
            (Finset.univ : Finset (Fin n)) G.1).externalLabel = labels then
          ExternalInsertionWickDiagram.dysonAmplitude
            ((ExternalInsertionBlockLayout.ofFamilyShuffle π heven τ).assembleDiagram
              (Finset.univ : Finset (Fin n)) G.1)
            ε β g externalTime
        else 0) =
      ∑ τ : Combinatorics.FamilySlotShuffleTo size n,
        ∑ Q : (∀ B : π.parts,
            {d : ExternalInsertionDiagram (ExternalFieldLabel Mode)
                (QuarticVertexLabel Mode)
                ((B : Finset (Fin (2 * E))).card / 2) (size B)
                (Finset.univ : Finset (Fin (size B))) //
              d.vertexGraph.Preconnected}),
          let F := (ExternalInsertionBlockLayout.ofFamilyShuffleFixedSizeStandardizedFamilyEquiv
              (ExternalLabel := ExternalFieldLabel Mode)
              (InternalLabel := QuarticVertexLabel Mode) π heven σ).symm Q
          if ((ExternalInsertionBlockLayout.ofFamilyShuffle π heven σ).assembleDiagram
              (Finset.univ : Finset (Fin n)) F.1).externalLabel = labels then
            ExternalInsertionWickDiagram.orderedDysonAmplitude
              ((ExternalInsertionBlockLayout.ofFamilyShuffle π heven σ).assembleDiagram
                (Finset.univ : Finset (Fin n)) F.1)
              ε β g externalTime
              (((Finset.univ : Finset (Fin n)).orderIsoOfFin rfl).toEquiv.trans
                (fullInteractionSlotEquiv (σ.ambientRelabel τ)).symm)
          else 0 := by
  classical
  rw [ExternalInsertionBlockLayout.sum_allOwnerShuffles_connectedDyson_eq_referenceOrdered
    π heven σ labels ε β hβ g externalTime]
  apply Finset.sum_congr rfl
  intro τ _
  let layout : ExternalInsertionBlockLayout E n :=
    ExternalInsertionBlockLayout.ofFamilyShuffle π heven σ
  let e := ExternalInsertionBlockLayout.ofFamilyShuffleFixedSizeStandardizedFamilyEquiv
    (ExternalLabel := ExternalFieldLabel Mode)
    (InternalLabel := QuarticVertexLabel Mode) π heven σ
  let w : layout.ConnectedBlockFamily
      (ExternalLabel := ExternalFieldLabel Mode)
      (InternalLabel := QuarticVertexLabel Mode) → ℂ := fun F =>
    if (layout.assembleDiagram (Finset.univ : Finset (Fin n)) F.1).externalLabel =
        labels then
      ExternalInsertionWickDiagram.orderedDysonAmplitude
        (layout.assembleDiagram (Finset.univ : Finset (Fin n)) F.1)
        ε β g externalTime
        (((Finset.univ : Finset (Fin n)).orderIsoOfFin rfl).toEquiv.trans
          (fullInteractionSlotEquiv (σ.ambientRelabel τ)).symm)
    else 0
  change (∑ F, w F) = ∑ Q, w (e.symm Q)
  exact (Equiv.sum_comp e.symm w).symm

open Classical in
/-- The actual finite physical Dyson coefficient in a prescribed
external-component partition and a prescribed interaction-size vector
equals the complete standardized connected-family owner-shuffle orbit.
The left side is the genuine physical Wick-diagram fiber, not a
definition in terms of separately assembled blocks.

The right side retains the true integrated, transported global orders:
there is no symmetry assumption on an individual canonical ordered
simplex. This is the fixed-size physical coefficient identity; summing
all size vectors and comparing with the graph-component shuffle orbit
remain separate operations. -/
theorem ExternalInsertionBlockLayout.sum_physicalFixedSizeDyson_eq_standardizedOrbit
    {E n : ℕ}
    (anchor : Fin (2 * E))
    (π : Finpartition (Finset.univ : Finset (Fin (2 * E))))
    (heven : ∀ B : π.parts, Even (B : Finset (Fin (2 * E))).card)
    {size : π.parts → ℕ}
    (σ : Combinatorics.FamilySlotShuffleTo size n)
    (labels : Fin (2 * E) → ExternalFieldLabel Mode)
    (ε : Mode → ℝ) (β : ℝ) (hβ : 0 ≤ β)
    (g : QuarticVertexLabel Mode → ℂ)
    (externalTime : Fin (2 * E) → ℝ) :
    (∑ d : {d : {d : {d : ExternalInsertionWickDiagram Mode E n //
          HasNoVacuumComponent d.vertexGraph} //
          externalComponentPartition d.1.vertexGraph = π} //
        ((ExternalInsertionBlockLayout.fixedPartitionPhysicalSizeShuffleEquiv
          (E := E) (N := n) (ExternalLabel := ExternalFieldLabel Mode)
          (InternalLabel := QuarticVertexLabel Mode) anchor π heven) d).1.1 = size},
      if d.1.1.1.externalLabel = labels then
        d.1.1.1.dysonAmplitude ε β g externalTime else 0) =
      ∑ τ : Combinatorics.FamilySlotShuffleTo size n,
        ∑ Q : (∀ B : π.parts,
            {d : ExternalInsertionDiagram (ExternalFieldLabel Mode)
                (QuarticVertexLabel Mode)
                ((B : Finset (Fin (2 * E))).card / 2) (size B)
                (Finset.univ : Finset (Fin (size B))) //
              d.vertexGraph.Preconnected}),
          let F := (ExternalInsertionBlockLayout.ofFamilyShuffleFixedSizeStandardizedFamilyEquiv
              (ExternalLabel := ExternalFieldLabel Mode)
              (InternalLabel := QuarticVertexLabel Mode) π heven σ).symm Q
          if ((ExternalInsertionBlockLayout.ofFamilyShuffle π heven σ).assembleDiagram
              (Finset.univ : Finset (Fin n)) F.1).externalLabel = labels then
            ExternalInsertionWickDiagram.orderedDysonAmplitude
              ((ExternalInsertionBlockLayout.ofFamilyShuffle π heven σ).assembleDiagram
                (Finset.univ : Finset (Fin n)) F.1)
              ε β g externalTime
              (((Finset.univ : Finset (Fin n)).orderIsoOfFin rfl).toEquiv.trans
                (fullInteractionSlotEquiv (σ.ambientRelabel τ)).symm)
          else 0 := by
  classical
  let e := ExternalInsertionBlockLayout.fixedPartitionPhysicalFixedSizeEquiv
    (E := E) (N := n) (ExternalLabel := ExternalFieldLabel Mode)
    (InternalLabel := QuarticVertexLabel Mode) anchor π heven size
  let weight : {d : {d : {d : ExternalInsertionWickDiagram Mode E n //
      HasNoVacuumComponent d.vertexGraph} //
      externalComponentPartition d.1.vertexGraph = π} //
    ((ExternalInsertionBlockLayout.fixedPartitionPhysicalSizeShuffleEquiv
      (E := E) (N := n) (ExternalLabel := ExternalFieldLabel Mode)
      (InternalLabel := QuarticVertexLabel Mode) anchor π heven) d).1.1 = size} → ℂ :=
    fun d => if d.1.1.1.externalLabel = labels then
      d.1.1.1.dysonAmplitude ε β g externalTime else 0
  have hdiagram (τ : Combinatorics.FamilySlotShuffleTo size n)
      (F : (ExternalInsertionBlockLayout.ofFamilyShuffle π heven τ).ConnectedBlockFamily
        (ExternalLabel := ExternalFieldLabel Mode)
        (InternalLabel := QuarticVertexLabel Mode)) :
      (e.symm ⟨τ, F⟩).1.1.1 =
        (ExternalInsertionBlockLayout.ofFamilyShuffle π heven τ).assembleDiagram
          (Finset.univ : Finset (Fin n)) F.1 := by
    rfl
  calc
    _ = ∑ z : Σ τ : Combinatorics.FamilySlotShuffleTo size n,
          (ExternalInsertionBlockLayout.ofFamilyShuffle π heven τ).ConnectedBlockFamily
            (ExternalLabel := ExternalFieldLabel Mode)
            (InternalLabel := QuarticVertexLabel Mode),
          weight (e.symm z) := by
        exact (Equiv.sum_comp e.symm weight).symm
    _ = ∑ τ : Combinatorics.FamilySlotShuffleTo size n,
          ∑ F : (ExternalInsertionBlockLayout.ofFamilyShuffle π heven τ).ConnectedBlockFamily
              (ExternalLabel := ExternalFieldLabel Mode)
              (InternalLabel := QuarticVertexLabel Mode),
            if ((ExternalInsertionBlockLayout.ofFamilyShuffle π heven τ).assembleDiagram
                (Finset.univ : Finset (Fin n)) F.1).externalLabel = labels then
              ExternalInsertionWickDiagram.dysonAmplitude
                ((ExternalInsertionBlockLayout.ofFamilyShuffle π heven τ).assembleDiagram
                  (Finset.univ : Finset (Fin n)) F.1)
                ε β g externalTime
            else 0 := by
        rw [Fintype.sum_sigma]
        apply Finset.sum_congr rfl
        intro τ _
        apply Finset.sum_congr rfl
        intro F _
        dsimp only [weight]
        rw [hdiagram τ F]
    _ = _ := ExternalInsertionBlockLayout.sum_allOwnerShuffles_connectedDyson_eq_standardizedOrbit
      π heven σ labels ε β hβ g externalTime

end Fermionic
end SecondQuantization
