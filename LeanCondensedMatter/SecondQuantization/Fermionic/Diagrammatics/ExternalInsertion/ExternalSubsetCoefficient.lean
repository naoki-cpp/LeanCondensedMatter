import LeanCondensedMatter.Math.Combinatorics.Order.Finite
import LeanCondensedMatter.Math.Combinatorics.Shuffle.SlotShuffle
import LeanCondensedMatter.SecondQuantization.Fermionic.Diagrammatics.ExternalInsertion.ComponentSign
import LeanCondensedMatter.Math.Combinatorics.SetPartition.WeightedSum
import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.Algebra.Order.Antidiag.Pi
import LeanCondensedMatter.SecondQuantization.Fermionic.Diagrammatics.ExternalInsertion.ExternalSubsetAssembly
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.BooleanAlgebra

set_option linter.style.header false

/-!
# Connected external-insertion Dyson coefficients

Reindex vacuum-free fixed-label coefficients by external-component partitions, assemble connected blocks, and factor the connected diagram series.
-/

namespace SecondQuantization
namespace Fermionic

open Common
open scoped BigOperators

variable {Mode : Type*} [LinearOrder Mode] [Fintype Mode] {E : ℕ}

omit [LinearOrder Mode] in
/-- Explicit finite enumeration of vacuum-free fixed-label diagrams, available
when the target type is mentioned in a theorem statement rather than inside
a `by classical` proof. -/
private noncomputable instance vacuumFreeFixedExternalInsertionWickDiagramFintype
    {K n : ℕ} (labels : Fin (2 * K) → Common.FieldLabel Mode) :
    Fintype (VacuumFreeFixedExternalInsertionWickDiagram Mode K n labels) := by
  classical
  exact Fintype.ofFinite _

/-- A physical vacuum-free Wick diagram can never have an external
connected component with an odd number of fermion insertions. Therefore
the *actual integrated Dyson partition fiber* at an odd-block partition
vanishes term by term, without a cancellation or cumulant assumption. -/
theorem fixedExternalPartitionDysonFiber_eq_zero_of_oddBlock
    {K n : ℕ} (π : Finpartition (Finset.univ : Finset (Fin (2 * K))))
    (B : π.parts) (hodd : ¬ Even (B : Finset (Fin (2 * K))).card)
    (ε : Mode → ℝ) (β : ℝ) (g : QuarticVertexLabel Mode → ℂ)
    (labels : Fin (2 * K) → Common.FieldLabel Mode)
    (times : Fin (2 * K) → ℝ) :
    (∑ d : VacuumFreeFixedExternalInsertionWickDiagram Mode K n labels,
      if externalComponentPartition d.1.1.vertexGraph = π then
        d.1.1.dysonAmplitude ε β g times else 0) = 0 := by
  classical
  apply Finset.sum_eq_zero
  intro d _
  by_cases hp : externalComponentPartition d.1.1.vertexGraph = π
  · exact (hodd (d.1.1.externalComponentPartition_block_card_even B.1
      (by rw [hp]; exact B.2))).elim
  · simp only [hp, ↓reduceIte]

/-- The **physical** vacuum-free Dyson coefficient is supported only on
external partitions with even block cardinalities. This is the required
fermion-parity reduction *before* the physical fixed-partition layout and
shuffle reindexing; arbitrary odd-block partitions are not silently
discarded. -/
theorem vacuumFreeExternalInsertionDysonCoefficient_eq_sum_evenPartitionFibers
    {K : ℕ} (ε : Mode → ℝ) (β : ℝ) (g : QuarticVertexLabel Mode → ℂ)
    (labels : Fin (2 * K) → Common.FieldLabel Mode)
    (times : Fin (2 * K) → ℝ) (n : ℕ) :
    vacuumFreeExternalInsertionDysonCoefficient ε β g labels times n =
      ∑ π : Finpartition (Finset.univ : Finset (Fin (2 * K))),
        if ∀ B : π.parts, Even (B : Finset (Fin (2 * K))).card then
          ∑ d : VacuumFreeFixedExternalInsertionWickDiagram Mode K n labels,
            if externalComponentPartition d.1.1.vertexGraph = π then
              d.1.1.dysonAmplitude ε β g times else 0
        else 0 := by
  classical
  calc
    _ = ∑ π : Finpartition (Finset.univ : Finset (Fin (2 * K))),
        ∑ d : VacuumFreeFixedExternalInsertionWickDiagram Mode K n labels,
          if externalComponentPartition d.1.1.vertexGraph = π then
            d.1.1.dysonAmplitude ε β g times else 0 := by
      unfold vacuumFreeExternalInsertionDysonCoefficient
      rw [Finset.sum_comm]
      simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
      exact Finset.sum_congr (by ext d; simp) (fun _ _ => rfl)
    _ = _ := by
      refine Finset.sum_congr rfl fun π _ => ?_
      split_ifs with heven
      · rfl
      · obtain ⟨B, hodd⟩ := not_forall.mp heven
        exact fixedExternalPartitionDysonFiber_eq_zero_of_oddBlock
          π B hodd ε β g labels times

open Classical in
/-- Impose the physical external-component partition on a fixed-label sum
before transporting it to the unrestricted vacuum-free diagram domain. -/
private theorem sum_vacuumFreeFixedExternalInsertionWickDiagram_partition
    {K n : ℕ} {M : Type*} [AddCommMonoid M]
    (π : Finpartition (Finset.univ : Finset (Fin (2 * K))))
    (labels : Fin (2 * K) → Common.FieldLabel Mode)
    (weight : ExternalInsertionWickDiagram Mode K n → M) :
    (∑ d : VacuumFreeFixedExternalInsertionWickDiagram Mode K n labels,
      if externalComponentPartition d.1.1.vertexGraph = π then
        weight d.1.1 else 0) =
      ∑ d : {d : ExternalInsertionWickDiagram Mode K n //
          HasNoVacuumComponent d.vertexGraph},
        if externalComponentPartition d.1.vertexGraph = π then
          if d.1.externalLabel = labels then weight d.1 else 0
        else 0 := by
  classical
  rw [sum_vacuumFreeFixedExternalInsertionWickDiagram_eq_sum_if
    (Mode := Mode) labels
      (fun d : ExternalInsertionWickDiagram Mode K n =>
        if externalComponentPartition d.vertexGraph = π then weight d else 0)]
  exact Finset.sum_congr rfl (by intros; split_ifs <;> simp_all)

open Classical in
/-- On a fixed external-partition fiber the sum of all labelled interaction-order
integrals is `n!` times the canonical Dyson coefficient. This is an equality
of diagram sums, not a permutation-invariance assumption on a single diagram.
External labels, times and the vacuum-free condition are held fixed. -/
theorem sum_fixedExternalPartition_orderedDysonAmplitude_eq_factorial_mul
    {K n : ℕ} (π : Finpartition (Finset.univ : Finset (Fin (2 * K))))
    (ε : Mode → ℝ) (β : ℝ) (hβ : 0 ≤ β)
    (g : QuarticVertexLabel Mode → ℂ)
    (labels : Fin (2 * K) → Common.FieldLabel Mode)
    (times : Fin (2 * K) → ℝ) :
    (∑ d : VacuumFreeFixedExternalInsertionWickDiagram Mode K n labels,
      if externalComponentPartition d.1.1.vertexGraph = π then
        ∑ order : Fin (Finset.univ : Finset (Fin n)).card ≃
            ↥(Finset.univ : Finset (Fin n)),
          d.1.1.orderedDysonAmplitude ε β g times order
      else 0) =
      (n.factorial : ℂ) *
        ∑ d : VacuumFreeFixedExternalInsertionWickDiagram Mode K n labels,
          if externalComponentPartition d.1.1.vertexGraph = π then
            d.1.1.dysonAmplitude ε β g times else 0 := by
  classical
  let S : Finset (Fin n) := Finset.univ
  let canonical : Fin S.card ≃ ↥S := (S.orderIsoOfFin rfl).toEquiv
  let P := {d : {d : ExternalInsertionWickDiagram Mode K n //
    HasNoVacuumComponent d.vertexGraph} //
    externalComponentPartition d.1.vertexGraph = π}
  let A (d : P) (order : Fin S.card ≃ ↥S) : ℂ :=
    if d.1.1.externalLabel = labels then
      d.1.1.orderedDysonAmplitude ε β g times order else 0
  let C (d : P) : ℂ :=
    if d.1.1.externalLabel = labels then d.1.1.dysonAmplitude ε β g times else 0
  have horder (order : Fin S.card ≃ ↥S) :
      (∑ d : P, C d) = ∑ d : P, A d order := by
    let e := canonical.symm.trans order
    let φ : P ≃ P :=
      ExternalInsertionDiagram.fixedPartitionVacuumFreeSlotCongrEquiv
        (ExternalLabel := Common.FieldLabel Mode)
        (InternalLabel := QuarticVertexLabel Mode) e π
    have he : canonical.trans e = order := by
      ext i
      simp [e]
    refine Fintype.sum_equiv φ C (fun d => A d order) ?_
    intro d
    change (if d.1.1.externalLabel = labels then
        d.1.1.dysonAmplitude ε β g times else 0) =
      (if (d.1.1.slotCongr e).externalLabel = labels then
        ExternalInsertionWickDiagram.orderedDysonAmplitude (d.1.1.slotCongr e)
          ε β g times order else 0)
    rw [ExternalInsertionDiagram.slotCongr_externalLabel]
    have hamplitude := d.1.1.dysonAmplitude_eq_slotCongr_orderedDysonAmplitude
      e ε β hβ g times
    change _ = ExternalInsertionWickDiagram.orderedDysonAmplitude (d.1.1.slotCongr e)
      ε β g times (canonical.trans e) at hamplitude
    rw [he] at hamplitude
    exact if_congr Iff.rfl hamplitude rfl
  have hcard : Fintype.card (Fin S.card ≃ ↥S) = n.factorial := by
    rw [Fintype.card_equiv canonical, Fintype.card_fin]
    simp [S]
  rw [sum_vacuumFreeFixedExternalInsertionWickDiagram_partition π labels
    (fun d : ExternalInsertionWickDiagram Mode K n =>
      ∑ order : Fin S.card ≃ ↥S, d.orderedDysonAmplitude ε β g times order),
    sum_vacuumFreeFixedExternalInsertionWickDiagram_partition π labels
      (fun d : ExternalInsertionWickDiagram Mode K n => d.dysonAmplitude ε β g times)]
  have hleft :
      (∑ d : {d : ExternalInsertionWickDiagram Mode K n //
          HasNoVacuumComponent d.vertexGraph},
        if externalComponentPartition d.1.vertexGraph = π then
          if d.1.externalLabel = labels then
            ∑ order : Fin S.card ≃ ↥S,
              d.1.orderedDysonAmplitude ε β g times order else 0
        else 0) = ∑ d : P, ∑ order : Fin S.card ≃ ↥S, A d order := by
    rw [← Finset.sum_filter, ← Finset.sum_subtype_eq_sum_filter, Finset.subtype_univ]
    apply Finset.sum_congr rfl
    intro d _
    by_cases hl : d.1.1.externalLabel = labels <;> simp [A, hl]
  have hright :
      (∑ d : {d : ExternalInsertionWickDiagram Mode K n //
          HasNoVacuumComponent d.vertexGraph},
        if externalComponentPartition d.1.vertexGraph = π then
          if d.1.externalLabel = labels then d.1.dysonAmplitude ε β g times else 0
        else 0) = ∑ d : P, C d := by
    rw [← Finset.sum_filter, ← Finset.sum_subtype_eq_sum_filter, Finset.subtype_univ]
  rw [hleft, hright, Finset.sum_comm]
  simp_rw [← horder]
  rw [Finset.sum_const, Finset.card_univ, hcard, nsmul_eq_mul]

open Classical in
/-- The factorial-normalized fixed-partition coefficient factors pointwise
over the actual graph components after summing every interaction order.
Only the finite enumeration of the labelled vertex partitions remains;
there is no independent block-layout assignment in this equality. -/
theorem factorial_mul_sum_fixedExternalPartitionDysonFiber_eq_sum_componentIntegrals
    {K n : ℕ} (π : Finpartition (Finset.univ : Finset (Fin (2 * K))))
    (ε : Mode → ℝ) (β : ℝ) (hβ : 0 ≤ β)
    (g : QuarticVertexLabel Mode → ℂ)
    (labels : Fin (2 * K) → Common.FieldLabel Mode)
    (times : Fin (2 * K) → ℝ) :
    (n.factorial : ℂ) *
      (∑ d : VacuumFreeFixedExternalInsertionWickDiagram Mode K n labels,
        if externalComponentPartition d.1.1.vertexGraph = π then
          d.1.1.dysonAmplitude ε β g times else 0) =
      ∑ d : VacuumFreeFixedExternalInsertionWickDiagram Mode K n labels,
        if externalComponentPartition d.1.1.vertexGraph = π then
          externalPartitionSourceSign π *
            ∏ B : d.1.1.vertexGraph.componentPartition.parts,
              ∑ order : Fin (Finset.univ : Finset
                  (Fin (interactionSector B.1).card)).card ≃
                    ↥(Finset.univ : Finset (Fin (interactionSector B.1).card)),
                ExternalInsertionWickDiagram.orderedDysonAmplitude (d.1.1.componentOrderedDiagram B) ε β g
                  (d.1.1.componentExternalTime times B) order
        else 0 := by
  classical
  rw [← sum_fixedExternalPartition_orderedDysonAmplitude_eq_factorial_mul
    π ε β hβ g labels times]
  apply Finset.sum_congr rfl
  intro d _
  split_ifs with hd
  · let blockOrder := Fintype.equivFin d.1.1.vertexGraph.componentPartition.parts
    rw [d.1.1.sum_orderedDysonAmplitude_eq_mul_prod_componentIntegrals
      ε β g times blockOrder,
      ← externalPartitionSourceSign_eq_componentExternalOrderSign_of_vacuumFree
        d.1.1 d.2 blockOrder, hd]
  · rfl

open Classical in
/-- The fixed-partition physical order-`n` Dyson fiber is the
Koszul-signed sum over realizable interaction-size vectors of products
of connected Dyson coefficients. The integrated interaction-shuffle
weights are preserved without an additional multiplicity. -/
theorem sum_fixedExternalPartitionDysonFiber_eq_sum_realizableSizes_signedProduct
    {K n : ℕ} (anchor : Fin (2 * K))
    (π : Finpartition (Finset.univ : Finset (Fin (2 * K))))
    (heven : ∀ B : π.parts, Even (B : Finset (Fin (2 * K))).card)
    (ε : Mode → ℝ) (β : ℝ) (hβ : 0 ≤ β)
    (g : QuarticVertexLabel Mode → ℂ)
    (labels : Fin (2 * K) → Common.FieldLabel Mode)
    (times : Fin (2 * K) → ℝ) :
    (∑ d : VacuumFreeFixedExternalInsertionWickDiagram Mode K n labels,
      if externalComponentPartition d.1.1.vertexGraph = π then
        d.1.1.dysonAmplitude ε β g times else 0) =
      ∑ size ∈ (Finset.univ : Finset π.parts).piAntidiag n,
        externalPartitionSourceSign π *
          ∏ B : π.parts,
            ∑ d : {d : ExternalInsertionWickDiagram Mode
                ((B : Finset (Fin (2 * K))).card / 2) (size B) //
                d.vertexGraph.Preconnected},
              if d.1.externalLabel =
                  Finset.restrictEvenOrder labels (B : Finset (Fin (2 * K))) (heven B)
              then d.1.dysonAmplitude ε β g
                (Finset.restrictEvenOrder times (B : Finset (Fin (2 * K))) (heven B))
              else 0 := by
  classical
  let X := ExternalInsertionWickDiagram Mode K n
  let V := {d : X // HasNoVacuumComponent d.vertexGraph}
  let Q : V → Prop := fun d => externalComponentPartition d.1.vertexGraph = π
  let P := {d : V // Q d}
  let e := ExternalInsertionBlockLayout.fixedPartitionPhysicalSizeShuffleEquiv
    (E := K) (N := n) (ExternalLabel := Common.FieldLabel Mode)
    (InternalLabel := QuarticVertexLabel Mode) anchor π heven
  let sizeOf : P → π.parts → ℕ := fun d => (e d).1.1
  let sizes := (Finset.univ : Finset π.parts).piAntidiag n
  let amplitude : X → ℂ := fun d => d.dysonAmplitude ε β g times
  let w : V → ℂ := fun d => if d.1.externalLabel = labels then amplitude d.1 else 0
  let weight : P → ℂ := fun d => w d.1
  have hmem (d : P) : sizeOf d ∈ sizes := by
    exact Finset.mem_piAntidiag.mpr
      ⟨Combinatorics.FamilySlotShuffleTo.nonempty_iff_sum.mp ⟨(e d).1.2⟩,
        fun _ _ => Finset.mem_univ _⟩
  calc
    _ = ∑ d : P, weight d := by
      rw [sum_vacuumFreeFixedExternalInsertionWickDiagram_partition π labels amplitude]
      change (∑ d : V, if Q d then w d else 0) = ∑ d : P, weight d
      rw [← Finset.sum_filter, ← Finset.sum_subtype_eq_sum_filter, Finset.subtype_univ]
    _ = ∑ size ∈ sizes,
          ∑ d : {d : P // sizeOf d = size}, weight d.1 := by
      rw [(Finset.sum_fiberwise_of_maps_to
        (s := (Finset.univ : Finset P)) (t := sizes) (g := sizeOf)
        (fun d _ => hmem d) weight).symm]
      apply Finset.sum_congr rfl
      intro size _
      rw [← Finset.sum_subtype_eq_sum_filter, Finset.subtype_univ]
    _ = _ := by
      apply Finset.sum_congr rfl
      intro size hs
      obtain ⟨σ⟩ :=
        Combinatorics.FamilySlotShuffleTo.nonempty_iff_sum.mpr
          (Finset.mem_piAntidiag.mp hs).1
      exact ExternalInsertionBlockLayout.sum_physicalFixedSizeDyson_eq_signedProduct
        anchor π heven σ labels ε β hβ g times

/-- Fully external-connected, vacuum-free Dyson coefficient using the actual
integrated signed Wick diagram amplitude, with all labels and times fixed. -/
noncomputable def connectedExternalInsertionDysonCoefficient {K : ℕ}
    (ε : Mode → ℝ) (β : ℝ) (g : QuarticVertexLabel Mode → ℂ)
    (labels : Fin (2 * K) → Common.FieldLabel Mode)
    (times : Fin (2 * K) → ℝ) (n : ℕ) : ℂ := by
  classical
  exact ∑ d : VacuumFreeFixedExternalInsertionWickDiagram Mode K n labels,
    if AllExternalVerticesConnected d.1.1.vertexGraph then
      d.1.1.dysonAmplitude ε β g times else 0

open Classical in
/-- For a nonempty external sector, summing all preconnected physical Wick
diagrams with a fixed label indicator is the established fully externally
connected Dyson coefficient. This uses graph connectivity and finite
subtype reindexing, not an additional diagram model. -/
theorem sum_preconnectedDyson_eq_connectedCoefficient
    {K n : ℕ} (hK : 0 < K)
    (ε : Mode → ℝ) (β : ℝ) (g : QuarticVertexLabel Mode → ℂ)
    (labels : Fin (2 * K) → Common.FieldLabel Mode)
    (times : Fin (2 * K) → ℝ) :
    (∑ d : {d : ExternalInsertionWickDiagram Mode K n //
        d.vertexGraph.Preconnected},
      if d.1.externalLabel = labels then
        d.1.dysonAmplitude ε β g times else 0) =
      connectedExternalInsertionDysonCoefficient ε β g labels times n := by
  classical
  letI : Nonempty (Fin (2 * K)) := ⟨⟨0, by omega⟩⟩
  let X := ExternalInsertionWickDiagram Mode K n
  let P : X → Prop := fun d => d.vertexGraph.Preconnected
  let V : X → Prop := fun d => HasNoVacuumComponent d.vertexGraph
  let C : X → Prop := fun d => AllExternalVerticesConnected d.vertexGraph
  let L : X → Prop := fun d => d.externalLabel = labels
  let w : X → ℂ := fun d => d.dysonAmplitude ε β g times
  have hpre (d : X) : P d ↔ V d ∧ C d :=
    preconnected_iff_hasNoVacuumComponent_and_allExternalVerticesConnected d.vertexGraph
  unfold connectedExternalInsertionDysonCoefficient
  calc
    _ = ∑ d : X, if P d then (if L d then w d else 0) else 0 := by
      symm
      rw [← Finset.sum_filter, ← Finset.sum_subtype_eq_sum_filter, Finset.subtype_univ]
    _ = ∑ d : X, if V d then (if L d then (if C d then w d else 0) else 0) else 0 := by
      apply Finset.sum_congr rfl
      intro d _
      by_cases hv : V d <;> by_cases hc : C d <;> by_cases hl : L d <;>
        simp only [hpre d, hv, hc, hl, true_and, false_and, and_false, ↓reduceIte]
    _ = ∑ d : {d : X // V d}, if L d.1 then (if C d.1 then w d.1 else 0) else 0 := by
      rw [← Finset.sum_filter, ← Finset.sum_subtype_eq_sum_filter, Finset.subtype_univ]
    _ = _ :=
      (sum_vacuumFreeFixedExternalInsertionWickDiagram_eq_sum_if
        labels (fun d : X => if C d then w d else 0)).symm

/-- For any nonempty family of external insertions, the **actual**
fixed-label connected Dyson coefficient is exactly the top external-partition
fiber of the vacuum-free diagram sum.

No quotient by vacuum diagrams or formal cumulant inversion is used here:
connectivity is identified with the genuine graph-induced external partition
of each Wick pairing. -/
theorem connectedExternalInsertionDysonCoefficient_eq_topPartitionFiber
    {K : ℕ} (ε : Mode → ℝ) (β : ℝ) (g : QuarticVertexLabel Mode → ℂ)
    (labels : Fin (2 * K) → Common.FieldLabel Mode)
    (times : Fin (2 * K) → ℝ) (n : ℕ)
    (anchor : Fin (2 * K)) :
    connectedExternalInsertionDysonCoefficient ε β g labels times n =
      ∑ d : VacuumFreeFixedExternalInsertionWickDiagram Mode K n labels,
        if externalComponentPartition d.1.1.vertexGraph = ⊤ then
          d.1.1.dysonAmplitude ε β g times else 0 := by
  classical
  unfold connectedExternalInsertionDysonCoefficient
  apply Finset.sum_congr (by ext d; simp)
  intro d _
  simp only [← (allExternalVerticesConnected_iff_externalComponentPartition_eq_top d.1.1.vertexGraph anchor)]

open Classical in
/-- Summing every labelled interaction order in a nonempty connected external
sector gives the interaction factorial times the canonical connected Dyson
coefficient. This is the top-partition case of the general labelled-order
normalization; it requires no block layout or owner shuffle. -/
theorem sum_connected_orderedDysonAmplitude_eq_factorial_mul
    {K n : ℕ} (hK : 0 < K)
    (ε : Mode → ℝ) (β : ℝ) (hβ : 0 ≤ β)
    (g : QuarticVertexLabel Mode → ℂ)
    (labels : Fin (2 * K) → Common.FieldLabel Mode)
    (times : Fin (2 * K) → ℝ) :
    (∑ d : VacuumFreeFixedExternalInsertionWickDiagram Mode K n labels,
      if AllExternalVerticesConnected d.1.1.vertexGraph then
        ∑ order : Fin (Finset.univ : Finset (Fin n)).card ≃
            ↥(Finset.univ : Finset (Fin n)),
          d.1.1.orderedDysonAmplitude ε β g times order
      else 0) =
      (n.factorial : ℂ) *
        connectedExternalInsertionDysonCoefficient ε β g labels times n := by
  classical
  let anchor : Fin (2 * K) := ⟨0, by omega⟩
  rw [connectedExternalInsertionDysonCoefficient_eq_topPartitionFiber
    ε β g labels times n anchor]
  rw [← sum_fixedExternalPartition_orderedDysonAmplitude_eq_factorial_mul
    (π := (⊤ : Finpartition (Finset.univ : Finset (Fin (2 * K)))))
    ε β hβ g labels times]
  apply Finset.sum_congr rfl
  intro d _
  simp only [allExternalVerticesConnected_iff_externalComponentPartition_eq_top
    d.1.1.vertexGraph anchor]

/-- The formal Dyson series of the fully externally connected diagram sector,
defined from its physical connected-diagram coefficients. -/
noncomputable def connectedExternalInsertionDysonSeries {K : ℕ}
    (ε : Mode → ℝ) (β : ℝ) (g : QuarticVertexLabel Mode → ℂ)
    (labels : Fin (2 * K) → Common.FieldLabel Mode)
    (times : Fin (2 * K) → ℝ) : PowerSeries ℂ :=
  PowerSeries.mk (connectedExternalInsertionDysonCoefficient ε β g labels times)

open Classical in
/-- The integrated Dyson coefficient at a fixed external partition and
interaction order is the Koszul-signed Cauchy coefficient of the product
of connected Dyson diagram series. -/
theorem sum_fixedExternalPartitionDysonFiber_eq_signedCoeffConnectedSeries
    {K n : ℕ} (anchor : Fin (2 * K))
    (π : Finpartition (Finset.univ : Finset (Fin (2 * K))))
    (heven : ∀ B : π.parts, Even (B : Finset (Fin (2 * K))).card)
    (ε : Mode → ℝ) (β : ℝ) (hβ : 0 ≤ β)
    (g : QuarticVertexLabel Mode → ℂ)
    (labels : Fin (2 * K) → Common.FieldLabel Mode)
    (times : Fin (2 * K) → ℝ) :
    (∑ d : VacuumFreeFixedExternalInsertionWickDiagram Mode K n labels,
      if externalComponentPartition d.1.1.vertexGraph = π then
        d.1.1.dysonAmplitude ε β g times else 0) =
      externalPartitionSourceSign π *
        PowerSeries.coeff n
          (∏ B : π.parts,
            connectedExternalInsertionDysonSeries ε β g
              (Finset.restrictEvenOrder labels (B : Finset (Fin (2 * K))) (heven B))
              (Finset.restrictEvenOrder times (B : Finset (Fin (2 * K))) (heven B))) := by
  classical
  have hpositive (B : π.parts) :
      0 < (B : Finset (Fin (2 * K))).card / 2 := by
    have hp : 0 < (B : Finset (Fin (2 * K))).card :=
      Finset.card_pos.mpr (π.nonempty_of_mem_parts B.2)
    obtain ⟨k, hk⟩ := heven B
    omega
  let blockCoeff (B : π.parts) (m : ℕ) : ℂ :=
    ∑ d : {d : ExternalInsertionWickDiagram Mode
        ((B : Finset (Fin (2 * K))).card / 2) m // d.vertexGraph.Preconnected},
      if d.1.externalLabel =
          Finset.restrictEvenOrder labels (B : Finset (Fin (2 * K))) (heven B)
      then d.1.dysonAmplitude ε β g
        (Finset.restrictEvenOrder times (B : Finset (Fin (2 * K))) (heven B))
      else 0
  let preSeries (B : π.parts) : PowerSeries ℂ := PowerSeries.mk (blockCoeff B)
  let connSeries (B : π.parts) : PowerSeries ℂ :=
    connectedExternalInsertionDysonSeries ε β g
      (Finset.restrictEvenOrder labels (B : Finset (Fin (2 * K))) (heven B))
      (Finset.restrictEvenOrder times (B : Finset (Fin (2 * K))) (heven B))
  have hblock : preSeries = connSeries := by
    funext B
    apply PowerSeries.ext
    intro m
    simpa only [preSeries, blockCoeff, connSeries, connectedExternalInsertionDysonSeries,
      PowerSeries.coeff_mk] using
      (sum_preconnectedDyson_eq_connectedCoefficient
        (n := m) (hpositive B) ε β g
        (Finset.restrictEvenOrder labels (B : Finset (Fin (2 * K))) (heven B))
        (Finset.restrictEvenOrder times (B : Finset (Fin (2 * K))) (heven B)))
  change _ = externalPartitionSourceSign π * PowerSeries.coeff n (∏ B : π.parts, connSeries B)
  let sizes := (Finset.univ : Finset π.parts).piAntidiag n
  have hfactor :
      (∑ size ∈ sizes, ∏ B : π.parts, blockCoeff B (size B)) =
        PowerSeries.coeff n (∏ B : π.parts, preSeries B) := by
    have hs : sizes = ((Finset.univ : Finset π.parts).finsuppAntidiag n).map
        (Finsupp.equivFunOnFinite : (π.parts →₀ ℕ) ≃ (π.parts → ℕ)).toEmbedding := by
      ext size
      simp [sizes, Finset.mem_piAntidiag, Finset.mem_map_equiv,
        Finset.mem_finsuppAntidiag]
    rw [hs, Finset.sum_map]
    simpa only [preSeries, PowerSeries.coeff_mk, Equiv.toEmbedding_apply,
      Finsupp.equivFunOnFinite_apply] using
      (PowerSeries.coeff_prod preSeries n Finset.univ).symm
  calc
    _ = ∑ size ∈ sizes, externalPartitionSourceSign π * ∏ B : π.parts, blockCoeff B (size B) :=
      sum_fixedExternalPartitionDysonFiber_eq_sum_realizableSizes_signedProduct
        anchor π heven ε β hβ g labels times
    _ = externalPartitionSourceSign π * PowerSeries.coeff n (∏ B : π.parts, preSeries B) := by
      rw [← Finset.mul_sum, hfactor]
    _ = _ := by rw [hblock]

open Classical in
/-- The full genuine vacuum-free physical Dyson coefficient is the sum
over even external-component partitions of Koszul-signed coefficients
of products of physically connected external-block Dyson series. -/
theorem vacuumFreeExternalInsertionDysonCoefficient_eq_sum_evenPartitionConnectedSeries
    {K n : ℕ} (anchor : Fin (2 * K))
    (ε : Mode → ℝ) (β : ℝ) (hβ : 0 ≤ β)
    (g : QuarticVertexLabel Mode → ℂ)
    (labels : Fin (2 * K) → Common.FieldLabel Mode)
    (times : Fin (2 * K) → ℝ) :
    vacuumFreeExternalInsertionDysonCoefficient ε β g labels times n =
      ∑ π : Finpartition (Finset.univ : Finset (Fin (2 * K))),
        if heven : ∀ B : π.parts, Even (B : Finset (Fin (2 * K))).card then
          externalPartitionSourceSign π *
            PowerSeries.coeff n
              (∏ B : π.parts,
                connectedExternalInsertionDysonSeries ε β g
                  (Finset.restrictEvenOrder labels (B : Finset (Fin (2 * K))) (heven B))
                  (Finset.restrictEvenOrder times (B : Finset (Fin (2 * K))) (heven B)))
        else 0 := by
  classical
  rw [vacuumFreeExternalInsertionDysonCoefficient_eq_sum_evenPartitionFibers]
  apply Finset.sum_congr rfl
  intro π _
  split_ifs with heven
  · exact sum_fixedExternalPartitionDysonFiber_eq_signedCoeffConnectedSeries
      anchor π heven ε β hβ g labels times
  · rfl

/-- With exactly two external fermion insertions, every physical Wick pairing
connects both external vertices. Removing vacuum components therefore already
selects the fully externally connected diagrams, coefficient by coefficient.
This identity concerns the arbitrary-external-insertion representation specialized to two
external legs; transport to the separate two-point representation is a distinct statement. -/
theorem vacuumFreeExternalInsertionDysonCoefficient_eq_connected_two
    (ε : Mode → ℝ) (β : ℝ) (g : QuarticVertexLabel Mode → ℂ)
    (labels : Fin 2 → Common.FieldLabel Mode)
    (times : Fin 2 → ℝ) (n : ℕ) :
    vacuumFreeExternalInsertionDysonCoefficient (E := 1) ε β g labels times n =
      connectedExternalInsertionDysonCoefficient (K := 1) ε β g labels times n := by
  classical
  unfold vacuumFreeExternalInsertionDysonCoefficient
    connectedExternalInsertionDysonCoefficient
  apply Finset.sum_congr (by ext d; simp)
  intro d _
  simp only [d.1.1.allExternalVerticesConnected_two, ↓reduceIte]

/-- At two external insertions, the *physical* vacuum-free Dyson series
and the fully externally connected diagram series agree without a signed
partition-moment hypothesis, at every perturbative order. -/
theorem vacuumFreeExternalInsertionDysonSeries_eq_connected_two
    (ε : Mode → ℝ) (β : ℝ) (g : QuarticVertexLabel Mode → ℂ)
    (labels : Fin 2 → Common.FieldLabel Mode)
    (times : Fin 2 → ℝ) :
    vacuumFreeExternalInsertionDysonSeries (E := 1) ε β g labels times =
      connectedExternalInsertionDysonSeries (K := 1) ε β g labels times := by
  unfold vacuumFreeExternalInsertionDysonSeries connectedExternalInsertionDysonSeries
  exact congrArg PowerSeries.mk (funext fun n =>
    vacuumFreeExternalInsertionDysonCoefficient_eq_connected_two
      ε β g labels times n)

open Classical in
/-- The physical vacuum-free Dyson series is the finite Koszul-signed
external-partition sum of products of connected Dyson series in
`PowerSeries ℂ`. The equality preserves canonical source order and
the physical Dyson coefficients. -/
theorem vacuumFreeExternalInsertionDysonSeries_eq_sum_evenPartitionConnectedSeries
    {K : ℕ} (anchor : Fin (2 * K))
    (ε : Mode → ℝ) (β : ℝ) (hβ : 0 ≤ β)
    (g : QuarticVertexLabel Mode → ℂ)
    (labels : Fin (2 * K) → Common.FieldLabel Mode)
    (times : Fin (2 * K) → ℝ) :
    vacuumFreeExternalInsertionDysonSeries ε β g labels times =
      ∑ π : Finpartition (Finset.univ : Finset (Fin (2 * K))),
        if heven : ∀ B : π.parts, Even (B : Finset (Fin (2 * K))).card then
          PowerSeries.C (externalPartitionSourceSign π) *
            ∏ B : π.parts,
              connectedExternalInsertionDysonSeries ε β g
                (Finset.restrictEvenOrder labels (B : Finset (Fin (2 * K))) (heven B))
                (Finset.restrictEvenOrder times (B : Finset (Fin (2 * K))) (heven B))
        else 0 := by
  classical
  apply PowerSeries.ext
  intro n
  simp only [vacuumFreeExternalInsertionDysonSeries, PowerSeries.coeff_mk]
  rw [vacuumFreeExternalInsertionDysonCoefficient_eq_sum_evenPartitionConnectedSeries
    anchor ε β hβ g labels times]
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro π _
  split_ifs with heven
  · simp only [PowerSeries.coeff_C_mul]
  · simp only [map_zero]


end Fermionic
end SecondQuantization
