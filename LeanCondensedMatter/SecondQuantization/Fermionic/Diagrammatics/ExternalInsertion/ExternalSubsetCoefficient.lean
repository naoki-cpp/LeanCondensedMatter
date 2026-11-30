import LeanCondensedMatter.Combinatorics.Shuffle.SlotShuffle
import LeanCondensedMatter.SecondQuantization.Fermionic.Diagrammatics.ExternalInsertion.ExternalSourceSign
import LeanCondensedMatter.Combinatorics.Cumulant.WeightedInversion
import Mathlib.RingTheory.PowerSeries.Basic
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
    {K n : ℕ} (labels : Fin (2 * K) → ExternalFieldLabel Mode) :
    Fintype (VacuumFreeFixedExternalInsertionWickDiagram Mode K n labels) := by
  classical
  exact Fintype.ofFinite _

/-- Reindex the actual vacuum-free fixed-label Dyson-diagram coefficient by its
induced external-component partition. The indicator selects precisely the
fiber over each partition; retaining the ambient finite type avoids creating
additional dependent-fiber `Fintype` instances in a theorem statement.

This identity only partitions the sum into physical diagram fibers;
it makes no amplitude factorization assumption. -/
theorem vacuumFreeExternalInsertionDysonCoefficient_eq_sum_externalPartitionFibers
    {K : ℕ} (ε : Mode → ℝ) (β : ℝ) (g : QuarticVertexLabel Mode → ℂ)
    (labels : Fin (2 * K) → ExternalFieldLabel Mode)
    (times : Fin (2 * K) → ℝ) (n : ℕ) :
    vacuumFreeExternalInsertionDysonCoefficient ε β g labels times n =
      ∑ π : Finpartition (Finset.univ : Finset (Fin (2 * K))),
        ∑ d : VacuumFreeFixedExternalInsertionWickDiagram Mode K n labels,
          if externalComponentPartition d.1.1.vertexGraph = π then
            d.1.1.dysonAmplitude ε β g times else 0 := by
  classical
  unfold vacuumFreeExternalInsertionDysonCoefficient
  rw [Finset.sum_comm]
  simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  exact Finset.sum_congr (by ext d; simp) (fun _ _ => rfl)

/-- A physical vacuum-free Wick diagram can never have an external
connected component with an odd number of fermion insertions. Therefore
the *actual integrated Dyson partition fiber* at an odd-block partition
vanishes term by term, without a cancellation or cumulant assumption. -/
theorem fixedExternalPartitionDysonFiber_eq_zero_of_oddBlock
    {K n : ℕ} (π : Finpartition (Finset.univ : Finset (Fin (2 * K))))
    (B : π.parts) (hodd : ¬ Even (B : Finset (Fin (2 * K))).card)
    (ε : Mode → ℝ) (β : ℝ) (g : QuarticVertexLabel Mode → ℂ)
    (labels : Fin (2 * K) → ExternalFieldLabel Mode)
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
    (labels : Fin (2 * K) → ExternalFieldLabel Mode)
    (times : Fin (2 * K) → ℝ) (n : ℕ) :
    vacuumFreeExternalInsertionDysonCoefficient ε β g labels times n =
      ∑ π : Finpartition (Finset.univ : Finset (Fin (2 * K))),
        if ∀ B : π.parts, Even (B : Finset (Fin (2 * K))).card then
          ∑ d : VacuumFreeFixedExternalInsertionWickDiagram Mode K n labels,
            if externalComponentPartition d.1.1.vertexGraph = π then
              d.1.1.dysonAmplitude ε β g times else 0
        else 0 := by
  classical
  rw [vacuumFreeExternalInsertionDysonCoefficient_eq_sum_externalPartitionFibers]
  refine Finset.sum_congr rfl fun π _ => ?_
  split_ifs with heven
  · rfl
  · obtain ⟨B, hodd⟩ := not_forall.mp heven
    exact fixedExternalPartitionDysonFiber_eq_zero_of_oddBlock
      π B hodd ε β g labels times

open Classical in
/-- The actual order-`n` vacuum-free Dyson coefficient, with the external
field labels fixed, is an explicit finite sum over all independent
preconnected local external-block diagrams and their interaction-vertex
assignments. The canonical assembly equivalence ensures that each physical
Wick diagram appears exactly once; the external-label indicator excludes
precisely the assembled diagrams with different prescribed insertions.
The identity retains the original Dyson amplitudes and interaction ordering. -/
theorem vacuumFreeExternalInsertionDysonCoefficient_eq_sum_connectedBlockFamilies
    {K n : ℕ} (anchor : Fin (2 * K))
    (ε : Mode → ℝ) (β : ℝ) (g : QuarticVertexLabel Mode → ℂ)
    (labels : Fin (2 * K) → ExternalFieldLabel Mode)
    (times : Fin (2 * K) → ℝ) :
    vacuumFreeExternalInsertionDysonCoefficient ε β g labels times n =
      ∑ p ∈ ExternalInsertionBlockLayout.connectedAssemblyFiniteDomain
          (E := K) (N := n) (ExternalLabel := ExternalFieldLabel Mode)
          (InternalLabel := QuarticVertexLabel Mode) anchor,
        if (ExternalInsertionBlockLayout.assembleConnectedBlockFamily p).1.externalLabel =
            labels then
          ExternalInsertionWickDiagram.dysonAmplitude
            (ExternalInsertionBlockLayout.assembleConnectedBlockFamily p).1
            ε β g times
        else 0 := by
  classical
  rw [vacuumFreeExternalInsertionDysonCoefficient_eq_sum_if]
  exact ExternalInsertionBlockLayout.sum_vacuumFree_eq_sum_connectedBlockFamilies
    (ExternalLabel := ExternalFieldLabel Mode)
    (InternalLabel := QuarticVertexLabel Mode) anchor
    (fun d : ExternalInsertionWickDiagram Mode K n =>
      if d.externalLabel = labels then d.dysonAmplitude ε β g times else 0)

open Classical in
/-- Impose the physical external-component partition on a fixed-label sum
before transporting it to the unrestricted vacuum-free diagram domain. -/
private theorem sum_vacuumFreeFixedExternalInsertionWickDiagram_partition
    {K n : ℕ} {M : Type*} [AddCommMonoid M]
    (π : Finpartition (Finset.univ : Finset (Fin (2 * K))))
    (labels : Fin (2 * K) → ExternalFieldLabel Mode)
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

/-- The exact physical fixed-partition Dyson fiber can be enumerated using only
the independently specified local external-source labels. The test of the
*assembled* global label family is equivalent to a separate label test on
every source-partition block. This is needed before summing independently
labelled connected Dyson coefficients, and remains valid for blocks with
no interaction vertices. -/
theorem sum_fixedExternalPartitionFiber_eq_sum_localLabelConnectedBlockFamilies
    {K n : ℕ} (anchor : Fin (2 * K))
    (π : Finpartition (Finset.univ : Finset (Fin (2 * K))))
    (ε : Mode → ℝ) (β : ℝ) (g : QuarticVertexLabel Mode → ℂ)
    (labels : Fin (2 * K) → ExternalFieldLabel Mode)
    (times : Fin (2 * K) → ℝ) :
    (∑ d : VacuumFreeFixedExternalInsertionWickDiagram Mode K n labels,
      if externalComponentPartition d.1.1.vertexGraph = π then
        d.1.1.dysonAmplitude ε β g times else 0) =
      ∑ p ∈ ExternalInsertionBlockLayout.connectedAssemblyFiniteDomain
          (E := K) (N := n) (ExternalLabel := ExternalFieldLabel Mode)
          (InternalLabel := QuarticVertexLabel Mode) anchor,
        if p.1.partition = π then
          if ∀ B : p.1.partition.parts,
              (p.2.1 B).externalLabel =
                fun i => labels (p.1.sourceEquiv.symm ⟨B, i⟩) then
            ExternalInsertionWickDiagram.dysonAmplitude
              (ExternalInsertionBlockLayout.assembleConnectedBlockFamily p).1
              ε β g times
          else 0
        else 0 := by
  classical
  rw [sum_vacuumFreeFixedExternalInsertionWickDiagram_partition
    π labels (fun d : ExternalInsertionWickDiagram Mode K n =>
      d.dysonAmplitude ε β g times)]
  rw [ExternalInsertionBlockLayout.sum_externalPartitionFiber_eq_sum_connectedBlockFamilies
    (ExternalLabel := ExternalFieldLabel Mode)
    (InternalLabel := QuarticVertexLabel Mode) anchor π
    (fun d : ExternalInsertionWickDiagram Mode K n =>
      if d.externalLabel = labels then d.dysonAmplitude ε β g times else 0)]
  apply Finset.sum_congr rfl
  rintro ⟨layout, ⟨F, _⟩⟩ _
  simp only [ExternalInsertionBlockLayout.assembleConnectedBlockFamily,
    layout.assembleDiagram_externalLabel_eq_iff (Finset.univ : Finset (Fin n)) F labels]

/-- The canonical physical Dyson integral of an independently
assembled Wick diagram is precisely the ordered Dyson amplitude for
the block-local orders induced by the increasing ambient order and
the *actual* interaction-assignment shuffle. This identifies the
canonical term among the global order/shuffle terms without asserting
that a single ordered-simplex integral factors over blocks. -/
theorem ExternalInsertionBlockLayout.assembleDiagram_dysonAmplitude_eq_assignmentOrdered
    {n : ℕ} (layout : ExternalInsertionBlockLayout E n)
    (F : ∀ B : layout.partition.parts,
      ExternalInsertionDiagram (ExternalFieldLabel Mode) (QuarticVertexLabel Mode)
        ((B : Finset (Fin (2 * E))).card / 2) n
        (layout.interactionBlock (Finset.univ : Finset (Fin n)) B))
    (ε : Mode → ℝ) (β : ℝ) (g : QuarticVertexLabel Mode → ℂ)
    (times : Fin (2 * E) → ℝ) :
    ExternalInsertionWickDiagram.dysonAmplitude
        (layout.assembleDiagram (Finset.univ : Finset (Fin n)) F) ε β g times =
      ExternalInsertionWickDiagram.orderedDysonAmplitude
        (layout.assembleDiagram (Finset.univ : Finset (Fin n)) F) ε β g times
        (layout.interactionOrderDecompositionEquiv.symm
          ((layout.interactionOrderDecompositionEquiv
            ((Finset.univ : Finset (Fin n)).orderIsoOfFin rfl).toEquiv).1,
            layout.interactionAssignmentShuffle)) := by
  simpa only [ExternalInsertionBlockLayout.interactionAssignmentShuffle,
    Prod.mk.eta, Equiv.symm_apply_apply] using
    (ExternalInsertionWickDiagram.orderedDysonAmplitude_canonicalOrder
      (layout.assembleDiagram (Finset.univ : Finset (Fin n)) F)
      ε β g times).symm

open Classical in
/-- A physical, integrated fixed-label Dyson partition fiber is a finite
sum over the unique owner size/shuffle data and independently connected
local Wick diagrams, with the source-label predicate imposed *blockwise*
in the canonical increasing external-slot order. The expression
retains the physical owner-shuffle sum and connected-block Dyson
amplitudes without factorizing individual ordered-simplex integrals. -/
theorem sum_fixedExternalPartitionDysonFiber_eq_sizes_shuffles_localLabels
    {K n : ℕ} (anchor : Fin (2 * K))
    (π : Finpartition (Finset.univ : Finset (Fin (2 * K))))
    (heven : ∀ B : π.parts, Even (B : Finset (Fin (2 * K))).card)
    (ε : Mode → ℝ) (β : ℝ) (g : QuarticVertexLabel Mode → ℂ)
    (labels : Fin (2 * K) → ExternalFieldLabel Mode)
    (times : Fin (2 * K) → ℝ) :
    (∑ d : VacuumFreeFixedExternalInsertionWickDiagram Mode K n labels,
      if externalComponentPartition d.1.1.vertexGraph = π then
        d.1.1.dysonAmplitude ε β g times else 0) =
      ∑ p ∈ ExternalInsertionBlockLayout.fixedPartitionPhysicalSizeShuffleFiniteDomain
          (E := K) (N := n) (ExternalLabel := ExternalFieldLabel Mode)
          (InternalLabel := QuarticVertexLabel Mode) anchor π heven,
        let layout : ExternalInsertionBlockLayout K n :=
          ((ExternalInsertionBlockLayout.fixedPartitionSizeShuffleEquiv
            (E := K) (N := n) π heven).symm p.1).1
        if ∀ B : layout.partition.parts,
            (p.2.1 B).externalLabel =
              evenExternalSubsetLabels labels (B : Finset (Fin (2 * K)))
                (layout.evenBlocks B) then
          ExternalInsertionWickDiagram.dysonAmplitude
            (layout.assembleDiagram (Finset.univ : Finset (Fin n)) p.2.1)
            ε β g times
        else 0 := by
  classical
  rw [sum_vacuumFreeFixedExternalInsertionWickDiagram_partition
    π labels (fun d : ExternalInsertionWickDiagram Mode K n =>
      d.dysonAmplitude ε β g times)]
  rw [ExternalInsertionBlockLayout.sum_vacuumFree_fixedPartition_eq_sizes_shuffles
    (E := K) (N := n) anchor π heven
    (fun d : ExternalInsertionWickDiagram Mode K n =>
      if d.externalLabel = labels then d.dysonAmplitude ε β g times else 0)]
  apply Finset.sum_congr rfl
  intro p _
  let layout : ExternalInsertionBlockLayout K n :=
    ((ExternalInsertionBlockLayout.fixedPartitionSizeShuffleEquiv
      (E := K) (N := n) π heven).symm p.1).1
  rw [ExternalInsertionBlockLayout.fixedPartitionPhysicalSizeShuffleEquiv_symm_diagram
    (E := K) (N := n) anchor π heven p]
  exact if_congr
    (layout.assembleDiagram_externalLabel_eq_iff
      (Finset.univ : Finset (Fin n)) p.2.1 labels) rfl rfl

open Classical in
/-- At fixed perturbation order and fixed physical external partition,
the genuine vacuum-free Dyson coefficient is a finite sum of *ordered*
Dyson amplitudes indexed by the exact physical owner size/shuffle
assignment. The local source labels are imposed blockwise; each
assembled diagram carries the local interaction orders induced by the
increasing ambient vertex order, rather than any extra permutations.
This is the coefficient-level endpoint of the purely combinatorial
reindexing, before identifying different owner shuffles with a single
physical diagram's full integrated shuffle orbit. -/
theorem sum_fixedExternalPartitionDysonFiber_eq_assignmentOrderedDyson
    {K n : ℕ} (anchor : Fin (2 * K))
    (π : Finpartition (Finset.univ : Finset (Fin (2 * K))))
    (heven : ∀ B : π.parts, Even (B : Finset (Fin (2 * K))).card)
    (ε : Mode → ℝ) (β : ℝ) (g : QuarticVertexLabel Mode → ℂ)
    (labels : Fin (2 * K) → ExternalFieldLabel Mode)
    (times : Fin (2 * K) → ℝ) :
    (∑ d : VacuumFreeFixedExternalInsertionWickDiagram Mode K n labels,
      if externalComponentPartition d.1.1.vertexGraph = π then
        d.1.1.dysonAmplitude ε β g times else 0) =
      ∑ p ∈ ExternalInsertionBlockLayout.fixedPartitionPhysicalSizeShuffleFiniteDomain
          (E := K) (N := n) (ExternalLabel := ExternalFieldLabel Mode)
          (InternalLabel := QuarticVertexLabel Mode) anchor π heven,
        let layout : ExternalInsertionBlockLayout K n :=
          ((ExternalInsertionBlockLayout.fixedPartitionSizeShuffleEquiv
            (E := K) (N := n) π heven).symm p.1).1
        if ∀ B : layout.partition.parts,
            (p.2.1 B).externalLabel =
              evenExternalSubsetLabels labels (B : Finset (Fin (2 * K)))
                (layout.evenBlocks B) then
          ExternalInsertionWickDiagram.orderedDysonAmplitude
            (layout.assembleDiagram (Finset.univ : Finset (Fin n)) p.2.1)
            ε β g times
            (layout.interactionOrderDecompositionEquiv.symm
              ((layout.interactionOrderDecompositionEquiv
                ((Finset.univ : Finset (Fin n)).orderIsoOfFin rfl).toEquiv).1,
                layout.interactionAssignmentShuffle))
        else 0 := by
  classical
  rw [sum_fixedExternalPartitionDysonFiber_eq_sizes_shuffles_localLabels
    anchor π heven ε β g labels times]
  simp only [ExternalInsertionBlockLayout.assembleDiagram_dysonAmplitude_eq_assignmentOrdered]

/-- The finite set of interaction-size vectors realizable by an actual
assignment of the `n` ambient interaction slots to the blocks of `π`.
Each vector is counted once, independently of the number of shuffles
realizing it. Zero-interaction blocks are retained. -/
noncomputable def ExternalInsertionBlockLayout.realizableInteractionSizeVectors
    {K n : ℕ}
    (π : Finpartition (Finset.univ : Finset (Fin (2 * K)))) :
    Finset (π.parts → ℕ) := by
  classical
  exact (Finset.univ : Finset (Fin n → π.parts)).image
    (fun owner =>
      ((Combinatorics.ownerSizeShuffleEquiv (ι := π.parts) (total := n)) owner).1)

/-- A size vector occurs in the finite owner-assignment domain precisely
when at least one order-preserving owner shuffle realizes it. -/
theorem ExternalInsertionBlockLayout.mem_realizableInteractionSizeVectors
    {K n : ℕ}
    (π : Finpartition (Finset.univ : Finset (Fin (2 * K))))
    (size : π.parts → ℕ) :
    size ∈ ExternalInsertionBlockLayout.realizableInteractionSizeVectors (n := n) π ↔
      Nonempty (Combinatorics.FamilySlotShuffleTo size n) := by
  classical
  let e := Combinatorics.ownerSizeShuffleEquiv (ι := π.parts) (total := n)
  change size ∈ (Finset.univ : Finset (Fin n → π.parts)).image
      (fun owner => (e owner).1) ↔ _
  constructor
  · intro hs
    obtain ⟨owner, _, howner⟩ := Finset.mem_image.mp hs
    change (e owner).1 = size at howner
    cases howner
    exact ⟨(e owner).2⟩
  · rintro ⟨σ⟩
    apply Finset.mem_image.mpr
    refine ⟨e.symm ⟨size, σ⟩, Finset.mem_univ _, ?_⟩
    exact congrArg Sigma.fst (e.apply_symm_apply ⟨size, σ⟩)

/-- A realizable family of interaction orders is exactly a natural
degree distribution whose sum is the total Dyson order. The converse
uses the existing canonical family-order decomposition, including
zero-size fibers; it does not choose an extra shuffle in the sum. -/
theorem ExternalInsertionBlockLayout.mem_realizableInteractionSizeVectors_iff_sum
    {K n : ℕ}
    (π : Finpartition (Finset.univ : Finset (Fin (2 * K))))
    (size : π.parts → ℕ) :
    size ∈ ExternalInsertionBlockLayout.realizableInteractionSizeVectors (n := n) π ↔
      ∑ B : π.parts, size B = n := by
  classical
  rw [ExternalInsertionBlockLayout.mem_realizableInteractionSizeVectors]
  constructor
  · rintro ⟨σ⟩
    simpa [Fintype.card_sigma] using (Fintype.card_congr σ.slotEquiv)
  · intro hsum
    let α := Σ B : π.parts, Fin (size B)
    have hcard : Fintype.card (Fin n) = Fintype.card α := by
      simpa [α] using hsum.symm
    let order : Fin n ≃ α := Fintype.equivOfCardEq hcard
    let dec := Combinatorics.familyOrderDecompositionEquivOfSize
      (F := fun B : π.parts => Fin (size B)) (α := α) (total := n)
      size (fun B => by simp) (Equiv.refl α)
    exact ⟨(dec order).2⟩

/-- The physically realizable interaction-size sum is exactly the
coefficient of the formal product of independent block series.
This is the finite Cauchy convolution of Mathlib's `PowerSeries.coeff_prod`,
transported from finitely supported degree assignments to the owner's
realizable size vectors. No factorials or per-shuffle weights occur. -/
theorem ExternalInsertionBlockLayout.sum_realizableSize_coeff_prod
    {K n : ℕ}
    (π : Finpartition (Finset.univ : Finset (Fin (2 * K))))
    (f : π.parts → PowerSeries ℂ) :
    (∑ size ∈ ExternalInsertionBlockLayout.realizableInteractionSizeVectors (n := n) π,
      ∏ B : π.parts, PowerSeries.coeff (size B) (f B)) =
        PowerSeries.coeff n (∏ B : π.parts, f B) := by
  classical
  let e : (π.parts →₀ ℕ) ≃ (π.parts → ℕ) := Finsupp.equivFunOnFinite
  have hmem (l : π.parts →₀ ℕ) :
      e l ∈ ExternalInsertionBlockLayout.realizableInteractionSizeVectors (n := n) π ↔
        l ∈ (Finset.univ : Finset π.parts).finsuppAntidiag n := by
    rw [ExternalInsertionBlockLayout.mem_realizableInteractionSizeVectors_iff_sum,
      Finset.mem_finsuppAntidiag]
    constructor
    · intro hs
      refine ⟨?_, Finset.subset_univ _⟩
      simpa only [e, Finsupp.equivFunOnFinite_apply] using hs
    · rintro ⟨hs, _⟩
      simpa only [e, Finsupp.equivFunOnFinite_apply] using hs
  have himage :
      ((Finset.univ : Finset π.parts).finsuppAntidiag n).image e =
        ExternalInsertionBlockLayout.realizableInteractionSizeVectors (n := n) π := by
    ext size
    constructor
    · intro hs
      obtain ⟨l, hl, hls⟩ := Finset.mem_image.mp hs
      rw [← hls]
      exact (hmem l).2 hl
    · intro hs
      apply Finset.mem_image.mpr
      refine ⟨e.symm size, ?_, e.apply_symm_apply size⟩
      apply (hmem _).1
      simpa using hs
  calc
    _ = ∑ l ∈ (Finset.univ : Finset π.parts).finsuppAntidiag n,
          ∏ B : π.parts, PowerSeries.coeff ((e l) B) (f B) := by
      rw [← himage, Finset.sum_image]
      intro a _ b _ hab
      exact e.injective hab
    _ = ∑ l ∈ (Finset.univ : Finset π.parts).finsuppAntidiag n,
          ∏ B : π.parts, PowerSeries.coeff (l B) (f B) := by
      apply Finset.sum_congr rfl
      intro l _
      apply Finset.prod_congr rfl
      intro B _
      simp [e]
    _ = _ := (PowerSeries.coeff_prod f n Finset.univ).symm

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
    (labels : Fin (2 * K) → ExternalFieldLabel Mode)
    (times : Fin (2 * K) → ℝ) :
    (∑ d : VacuumFreeFixedExternalInsertionWickDiagram Mode K n labels,
      if externalComponentPartition d.1.1.vertexGraph = π then
        d.1.1.dysonAmplitude ε β g times else 0) =
      ∑ size ∈ ExternalInsertionBlockLayout.realizableInteractionSizeVectors (n := n) π,
        externalPartitionSourceSign π *
          ∏ B : π.parts,
            ∑ d : {d : ExternalInsertionWickDiagram Mode
                ((B : Finset (Fin (2 * K))).card / 2) (size B) //
                d.vertexGraph.Preconnected},
              if d.1.externalLabel =
                  evenExternalSubsetLabels labels (B : Finset (Fin (2 * K))) (heven B)
              then d.1.dysonAmplitude ε β g
                (evenExternalSubsetTimes times (B : Finset (Fin (2 * K))) (heven B))
              else 0 := by
  classical
  let X := ExternalInsertionWickDiagram Mode K n
  let V := {d : X // HasNoVacuumComponent d.vertexGraph}
  let Q : V → Prop := fun d => externalComponentPartition d.1.vertexGraph = π
  let P := {d : V // Q d}
  let e := ExternalInsertionBlockLayout.fixedPartitionPhysicalSizeShuffleEquiv
    (E := K) (N := n) (ExternalLabel := ExternalFieldLabel Mode)
    (InternalLabel := QuarticVertexLabel Mode) anchor π heven
  let sizeOf : P → π.parts → ℕ := fun d => (e d).1.1
  let sizes := ExternalInsertionBlockLayout.realizableInteractionSizeVectors (n := n) π
  let amplitude : X → ℂ := fun d => d.dysonAmplitude ε β g times
  let w : V → ℂ := fun d => if d.1.externalLabel = labels then amplitude d.1 else 0
  let weight : P → ℂ := fun d => w d.1
  have hmem (d : P) : sizeOf d ∈ sizes :=
    (ExternalInsertionBlockLayout.mem_realizableInteractionSizeVectors π (sizeOf d)).2
      ⟨(e d).1.2⟩
  have hphysical :
      (∑ d : VacuumFreeFixedExternalInsertionWickDiagram Mode K n labels,
        if externalComponentPartition d.1.1.vertexGraph = π then amplitude d.1.1 else 0) =
        ∑ d : P, weight d := by
    rw [sum_vacuumFreeFixedExternalInsertionWickDiagram_partition π labels amplitude]
    change (∑ d : V, if Q d then w d else 0) = ∑ d : P, weight d
    simpa only [Finset.sum_filter] using
      (Finset.sum_subtype (p := Q) ((Finset.univ : Finset V).filter Q)
        (fun _ => by simp only [Finset.mem_filter, Finset.mem_univ, true_and]) w)
  have hgroup :
      (∑ d : P, weight d) =
        ∑ size ∈ sizes, ∑ d : {d : P // sizeOf d = size}, weight d.1 := by
    rw [(Finset.sum_fiberwise_of_maps_to
      (s := (Finset.univ : Finset P)) (t := sizes) (g := sizeOf)
      (fun d _ => hmem d) weight).symm]
    apply Finset.sum_congr rfl
    intro size _
    rw [← Finset.sum_subtype_eq_sum_filter, Finset.subtype_univ]
  calc
    _ = ∑ d : P, weight d := hphysical
    _ = ∑ size ∈ sizes,
          ∑ d : {d : P // sizeOf d = size}, weight d.1 := hgroup
    _ = _ := by
      apply Finset.sum_congr rfl
      intro size hs
      obtain ⟨σ⟩ :=
        (ExternalInsertionBlockLayout.mem_realizableInteractionSizeVectors π size).mp hs
      exact ExternalInsertionBlockLayout.sum_physicalFixedSizeDyson_eq_signedProduct
        anchor π heven σ labels ε β hβ g times

open Classical in
/-- The genuine fixed-external-partition physical Dyson coefficient is
the Koszul-signed coefficient of the product of *local preconnected Wick
diagram series*. This uses the realizable-size Cauchy bridge directly,
without introducing a separately defined generating-function model or
claiming invariance of an individual ordered-simplex integral. -/
theorem sum_fixedExternalPartitionDysonFiber_eq_signedCoeffPreconnectedSeries
    {K n : ℕ} (anchor : Fin (2 * K))
    (π : Finpartition (Finset.univ : Finset (Fin (2 * K))))
    (heven : ∀ B : π.parts, Even (B : Finset (Fin (2 * K))).card)
    (ε : Mode → ℝ) (β : ℝ) (hβ : 0 ≤ β)
    (g : QuarticVertexLabel Mode → ℂ)
    (labels : Fin (2 * K) → ExternalFieldLabel Mode)
    (times : Fin (2 * K) → ℝ) :
    (∑ d : VacuumFreeFixedExternalInsertionWickDiagram Mode K n labels,
      if externalComponentPartition d.1.1.vertexGraph = π then
        d.1.1.dysonAmplitude ε β g times else 0) =
      externalPartitionSourceSign π *
        PowerSeries.coeff n
          (∏ B : π.parts,
            PowerSeries.mk (fun m : ℕ =>
              ∑ d : {d : ExternalInsertionWickDiagram Mode
                  ((B : Finset (Fin (2 * K))).card / 2) m //
                  d.vertexGraph.Preconnected},
                if d.1.externalLabel =
                    evenExternalSubsetLabels labels (B : Finset (Fin (2 * K))) (heven B)
                then d.1.dysonAmplitude ε β g
                  (evenExternalSubsetTimes times (B : Finset (Fin (2 * K))) (heven B))
                else 0)) := by
  classical
  let blockCoeff (B : π.parts) (m : ℕ) : ℂ :=
    ∑ d : {d : ExternalInsertionWickDiagram Mode
        ((B : Finset (Fin (2 * K))).card / 2) m // d.vertexGraph.Preconnected},
      if d.1.externalLabel =
          evenExternalSubsetLabels labels (B : Finset (Fin (2 * K))) (heven B)
      then d.1.dysonAmplitude ε β g
        (evenExternalSubsetTimes times (B : Finset (Fin (2 * K))) (heven B))
      else 0
  let blockSeries (B : π.parts) : PowerSeries ℂ := PowerSeries.mk (blockCoeff B)
  let sizes := ExternalInsertionBlockLayout.realizableInteractionSizeVectors (n := n) π
  let sign := externalPartitionSourceSign π
  change _ = sign * PowerSeries.coeff n (∏ B : π.parts, blockSeries B)
  have hfactor :
      (∑ size ∈ sizes, ∏ B : π.parts, blockCoeff B (size B)) =
        PowerSeries.coeff n (∏ B : π.parts, blockSeries B) := by
    simpa only [blockSeries, PowerSeries.coeff_mk] using
      (ExternalInsertionBlockLayout.sum_realizableSize_coeff_prod (n := n) π blockSeries)
  calc
    _ = ∑ size ∈ sizes, sign * ∏ B : π.parts, blockCoeff B (size B) :=
      sum_fixedExternalPartitionDysonFiber_eq_sum_realizableSizes_signedProduct
        anchor π heven ε β hβ g labels times
    _ = sign * (∑ size ∈ sizes, ∏ B : π.parts, blockCoeff B (size B)) :=
      by rw [Finset.mul_sum]
    _ = _ := congrArg (fun z : ℂ => sign * z) hfactor

/-- The full fixed-order physical Dyson coefficient is reindexed by even
external-component partitions and independently labelled connected blocks.
The owner assignments, genuine assembled Dyson amplitudes, and ordered
interaction shuffles are kept explicitly. -/
theorem vacuumFreeExternalInsertionDysonCoefficient_eq_sum_evenPartitions_localLabelFamilies
    {K n : ℕ} (anchor : Fin (2 * K))
    (ε : Mode → ℝ) (β : ℝ) (g : QuarticVertexLabel Mode → ℂ)
    (labels : Fin (2 * K) → ExternalFieldLabel Mode)
    (times : Fin (2 * K) → ℝ) :
    vacuumFreeExternalInsertionDysonCoefficient ε β g labels times n =
      ∑ π : Finpartition (Finset.univ : Finset (Fin (2 * K))),
        if ∀ B : π.parts, Even (B : Finset (Fin (2 * K))).card then
          ∑ p ∈ ExternalInsertionBlockLayout.connectedAssemblyFiniteDomain
              (E := K) (N := n) (ExternalLabel := ExternalFieldLabel Mode)
              (InternalLabel := QuarticVertexLabel Mode) anchor,
            if p.1.partition = π then
              if ∀ B : p.1.partition.parts,
                  (p.2.1 B).externalLabel =
                    fun i => labels (p.1.sourceEquiv.symm ⟨B, i⟩) then
                ExternalInsertionWickDiagram.dysonAmplitude
                  (ExternalInsertionBlockLayout.assembleConnectedBlockFamily p).1
                  ε β g times
              else 0
            else 0
        else 0 := by
  classical
  rw [vacuumFreeExternalInsertionDysonCoefficient_eq_sum_evenPartitionFibers]
  simp_rw [sum_fixedExternalPartitionFiber_eq_sum_localLabelConnectedBlockFamilies anchor]

/-- Fully external-connected, vacuum-free Dyson coefficient using the actual
integrated signed Wick diagram amplitude, with all labels and times fixed. -/
noncomputable def connectedExternalInsertionDysonCoefficient {K : ℕ}
    (ε : Mode → ℝ) (β : ℝ) (g : QuarticVertexLabel Mode → ℂ)
    (labels : Fin (2 * K) → ExternalFieldLabel Mode)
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
    (labels : Fin (2 * K) → ExternalFieldLabel Mode)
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
      simpa only [Finset.sum_filter] using
        (Finset.sum_subtype (p := P) ((Finset.univ : Finset X).filter P)
          (fun d => by simp only [Finset.mem_filter, Finset.mem_univ, true_and])
          (fun d => if L d then w d else 0)).symm
    _ = ∑ d : X, if V d then (if L d then (if C d then w d else 0) else 0) else 0 := by
      apply Finset.sum_congr rfl
      intro d _
      by_cases hv : V d <;> by_cases hc : C d <;> by_cases hl : L d <;>
        simp only [hpre d, hv, hc, hl, true_and, false_and, and_false, ↓reduceIte]
    _ = ∑ d : {d : X // V d}, if L d.1 then (if C d.1 then w d.1 else 0) else 0 := by
      simpa only [Finset.sum_filter] using
        (Finset.sum_subtype (p := V) ((Finset.univ : Finset X).filter V)
          (fun d => by simp only [Finset.mem_filter, Finset.mem_univ, true_and])
          (fun d => if L d then (if C d then w d else 0) else 0))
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
    (labels : Fin (2 * K) → ExternalFieldLabel Mode)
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

/-- The formal Dyson series of the fully externally connected diagram sector,
defined from its physical connected-diagram coefficients. -/
noncomputable def connectedExternalInsertionDysonSeries {K : ℕ}
    (ε : Mode → ℝ) (β : ℝ) (g : QuarticVertexLabel Mode → ℂ)
    (labels : Fin (2 * K) → ExternalFieldLabel Mode)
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
    (labels : Fin (2 * K) → ExternalFieldLabel Mode)
    (times : Fin (2 * K) → ℝ) :
    (∑ d : VacuumFreeFixedExternalInsertionWickDiagram Mode K n labels,
      if externalComponentPartition d.1.1.vertexGraph = π then
        d.1.1.dysonAmplitude ε β g times else 0) =
      externalPartitionSourceSign π *
        PowerSeries.coeff n
          (∏ B : π.parts,
            connectedExternalInsertionDysonSeries ε β g
              (evenExternalSubsetLabels labels (B : Finset (Fin (2 * K))) (heven B))
              (evenExternalSubsetTimes times (B : Finset (Fin (2 * K))) (heven B))) := by
  classical
  have hpositive (B : π.parts) :
      0 < (B : Finset (Fin (2 * K))).card / 2 := by
    have hp : 0 < (B : Finset (Fin (2 * K))).card :=
      Finset.card_pos.mpr (π.nonempty_of_mem_parts B.2)
    obtain ⟨k, hk⟩ := heven B
    omega
  let preSeries (B : π.parts) : PowerSeries ℂ :=
    PowerSeries.mk (fun m : ℕ =>
      ∑ d : {d : ExternalInsertionWickDiagram Mode
          ((B : Finset (Fin (2 * K))).card / 2) m // d.vertexGraph.Preconnected},
        if d.1.externalLabel =
            evenExternalSubsetLabels labels (B : Finset (Fin (2 * K))) (heven B)
        then d.1.dysonAmplitude ε β g
          (evenExternalSubsetTimes times (B : Finset (Fin (2 * K))) (heven B))
        else 0)
  let connSeries (B : π.parts) : PowerSeries ℂ :=
    connectedExternalInsertionDysonSeries ε β g
      (evenExternalSubsetLabels labels (B : Finset (Fin (2 * K))) (heven B))
      (evenExternalSubsetTimes times (B : Finset (Fin (2 * K))) (heven B))
  have hblock (B : π.parts) : preSeries B = connSeries B := by
    apply PowerSeries.ext
    intro m
    simpa only [preSeries, connSeries, connectedExternalInsertionDysonSeries,
      PowerSeries.coeff_mk] using
      (sum_preconnectedDyson_eq_connectedCoefficient
        (n := m) (hpositive B) ε β g
        (evenExternalSubsetLabels labels (B : Finset (Fin (2 * K))) (heven B))
        (evenExternalSubsetTimes times (B : Finset (Fin (2 * K))) (heven B)))
  change _ = externalPartitionSourceSign π * PowerSeries.coeff n (∏ B : π.parts, connSeries B)
  calc
    _ = externalPartitionSourceSign π * PowerSeries.coeff n (∏ B : π.parts, preSeries B) :=
      sum_fixedExternalPartitionDysonFiber_eq_signedCoeffPreconnectedSeries
        anchor π heven ε β hβ g labels times
    _ = _ := by
      apply congrArg (fun z : ℂ => externalPartitionSourceSign π * z)
      apply congrArg (PowerSeries.coeff n)
      exact Finset.prod_congr rfl (fun B _ => hblock B)

open Classical in
/-- The full genuine vacuum-free physical Dyson coefficient is the sum
over even external-component partitions of Koszul-signed coefficients
of products of physically connected external-block Dyson series. -/
theorem vacuumFreeExternalInsertionDysonCoefficient_eq_sum_evenPartitionConnectedSeries
    {K n : ℕ} (anchor : Fin (2 * K))
    (ε : Mode → ℝ) (β : ℝ) (hβ : 0 ≤ β)
    (g : QuarticVertexLabel Mode → ℂ)
    (labels : Fin (2 * K) → ExternalFieldLabel Mode)
    (times : Fin (2 * K) → ℝ) :
    vacuumFreeExternalInsertionDysonCoefficient ε β g labels times n =
      ∑ π : Finpartition (Finset.univ : Finset (Fin (2 * K))),
        if heven : ∀ B : π.parts, Even (B : Finset (Fin (2 * K))).card then
          externalPartitionSourceSign π *
            PowerSeries.coeff n
              (∏ B : π.parts,
                connectedExternalInsertionDysonSeries ε β g
                  (evenExternalSubsetLabels labels (B : Finset (Fin (2 * K))) (heven B))
                  (evenExternalSubsetTimes times (B : Finset (Fin (2 * K))) (heven B)))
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
    (labels : Fin 2 → ExternalFieldLabel Mode)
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
    (labels : Fin 2 → ExternalFieldLabel Mode)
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
    (labels : Fin (2 * K) → ExternalFieldLabel Mode)
    (times : Fin (2 * K) → ℝ) :
    vacuumFreeExternalInsertionDysonSeries ε β g labels times =
      ∑ π : Finpartition (Finset.univ : Finset (Fin (2 * K))),
        if heven : ∀ B : π.parts, Even (B : Finset (Fin (2 * K))).card then
          PowerSeries.C (externalPartitionSourceSign π) *
            ∏ B : π.parts,
              connectedExternalInsertionDysonSeries ε β g
                (evenExternalSubsetLabels labels (B : Finset (Fin (2 * K))) (heven B))
                (evenExternalSubsetTimes times (B : Finset (Fin (2 * K))) (heven B))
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
