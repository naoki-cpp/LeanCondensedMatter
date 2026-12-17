import LeanCondensedMatter.Math.Combinatorics.Order.Finite
import LeanCondensedMatter.Math.Combinatorics.PerfectPairing.Core
import LeanCondensedMatter.Math.Combinatorics.Shuffle.SlotShuffle
import LeanCondensedMatter.SecondQuantization.Common.Diagrammatics.ExternalComponents
import LeanCondensedMatter.SecondQuantization.Common.Diagrammatics.ExternalComponents.Assembly
import LeanCondensedMatter.SecondQuantization.Common.Diagrammatics.ExternalComponents.Restriction
import LeanCondensedMatter.SecondQuantization.Common.Diagrammatics.ExternalComponents.TimeOrder
import LeanCondensedMatter.Math.Combinatorics.PerfectPairing.VertexDiagram
import LeanCondensedMatter.SecondQuantization.Fermionic.Diagrammatics.DysonDiagramExpansion.Amplitude
import LeanCondensedMatter.SecondQuantization.Fermionic.Diagrammatics.DysonDiagramExpansion.Series
import LeanCondensedMatter.SecondQuantization.Fermionic.Diagrammatics.LinkedCluster.ComponentFactorization
import LeanCondensedMatter.SecondQuantization.Fermionic.Diagrammatics.LinkedCluster.ComponentSign
import LeanCondensedMatter.SecondQuantization.Fermionic.Diagrammatics.LinkedCluster.VacuumCancellation
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.Order.Antidiag.Pi
import Mathlib.Data.Finset.BooleanAlgebra
import Mathlib.Data.Fintype.EquivFin
import Mathlib.RingTheory.PowerSeries.Basic

set_option linter.style.header false

/-!
# Signed connected-partition factorization of fermionic Dyson diagrams

On a fixed even partition of external legs, shuffle the connected components'
interaction slots. The global factorial from labelled orders cancels the owner
multiplicity and local factorials. The external Koszul sign is independent of
the owner assignment; odd external blocks have empty physical fibers.
-/

namespace SecondQuantization
namespace Fermionic

open Combinatorics

open Common
open scoped BigOperators

variable {Mode : Type*} [LinearOrder Mode] [Fintype Mode] {E : ℕ}

-- Compare ordinary fields after identifying the finite indices, before standardization.
private theorem sum_orderedDysonAmplitude_slotCongr_eq {p q n : ℕ}
    {S T : Finset (Fin n)}
    (d₁ : VertexDiagram.EvenBlocks 2 (Common.FieldLabel Mode) (QuarticVertexLabel Mode) p n S)
    (d₂ : VertexDiagram.EvenBlocks 2 (Common.FieldLabel Mode) (QuarticVertexLabel Mode) q n T)
    (t₁ : Fin (2 * p) → ℝ) (t₂ : Fin (2 * q) → ℝ)
    (ε : Mode → ℝ) (β : ℝ) (g : QuarticVertexLabel Mode → ℂ)
    (hp : p = q) (hST : S = T)
    (he : ∀ i, d₁.externalLabel ((finCongr (congrArg (fun k : ℕ => 2 * k) hp)).symm i) =
      d₂.externalLabel i)
    (hv : ∀ v : ↥T, d₁.vertexLabel ⟨v.1, hST.symm ▸ v.2⟩ = d₂.vertexLabel v)
    (hpair : d₁.pairing.transport
      (finCongr (congrArg (fun k : ℕ => 2 * k)
        (show 2 * S.card + p = 2 * T.card + q by rw [hp, hST]))).symm = d₂.pairing)
    (ht : ∀ i, t₁ ((finCongr (congrArg (fun k : ℕ => 2 * k) hp)).symm i) = t₂ i) :
    (∑ order, QuarticWickDiagram.orderedDysonAmplitude
      (d₁.slotCongr (Combinatorics.standardSlotEquiv S)) ε β g t₁ order) =
      ∑ order, QuarticWickDiagram.orderedDysonAmplitude
        (d₂.slotCongr (Combinatorics.standardSlotEquiv T)) ε β g t₂ order := by
  have hcards : 2 * S.card + p = 2 * T.card + q := by rw [hp, hST]
  rw [← Combinatorics.Pairing.cast_eq_transport hcards d₁.pairing] at hpair
  subst q
  subst T
  have hd : d₁ = d₂ :=
    VertexDiagram.EvenBlocks.ext (funext he) (funext hv) hpair
  rw [hd, show t₁ = t₂ from funext ht]

/-- The full global order sum factors into local full-order sums and the external Koszul sign. -/
private theorem ComponentAssembly.assembleConnectedBlocks_orderedSum_eq_subsetTimes
    {n : ℕ} (π : Finpartition (Finset.univ : Finset (Fin (2 * E))))
    (heven : ∀ B : π.parts, Even (B : Finset (Fin (2 * E))).card)
    {size : π.parts → ℕ} (σ : Combinatorics.FamilySlotShuffleTo size n)
    (F : ∀ B : π.parts,
      VertexDiagram.EvenBlocks 2 (Common.FieldLabel Mode) (QuarticVertexLabel Mode)
        ((B : Finset (Fin (2 * E))).card / 2) n
        ((ComponentAssembly.interactionBlock σ) (Finset.univ : Finset (Fin n)) B))
    (hconnected : ∀ B, (F B).vertexGraph.Preconnected)
    (ε : Mode → ℝ) (β : ℝ) (g : QuarticVertexLabel Mode → ℂ)
    (externalTime : Fin (2 * E) → ℝ) :
    let d : QuarticWickDiagram Mode E n :=
      (ComponentAssembly.assembleDiagram π heven σ) (Finset.univ : Finset (Fin n)) F
    (∑ order, d.orderedDysonAmplitude ε β g externalTime order) =
      externalPartitionSourceSign π *
        ∏ B : π.parts,
          ∑ order, QuarticWickDiagram.orderedDysonAmplitude
            ((F B).slotCongr (Combinatorics.standardSlotEquiv
              ((ComponentAssembly.interactionBlock σ) (Finset.univ : Finset (Fin n)) B)))
            ε β g (Finset.restrictEvenOrder externalTime
              (B : Finset (Fin (2 * E))) (heven B)) order := by
  classical
  let S : Finset (Fin n) := Finset.univ
  let d : QuarticWickDiagram Mode E n := (ComponentAssembly.assembleDiagram π heven σ) S F
  have hfull := ComponentAssembly.componentPartition_assembleDiagram π heven σ S F hconnected
  have hVac := hasNoVacuumComponent_of_assignedVertexPartition π _ d.vertexGraph hfull
  have hpart := ((componentPartition_eq_assignedVertexPartition_iff π _ d.vertexGraph).mp hfull).1
  let reindex : d.vertexGraph.componentPartition.parts ≃ π.parts :=
    (vacuumFreeComponentsEquivExternalBlocks d.vertexGraph hVac).trans
      (Equiv.subtypeEquivRight (fun _ => by rw [hpart]))
  have hblock (C : d.vertexGraph.componentPartition.parts) :
      (reindex C : Finset (Fin (2 * E))) =
        (C.1 : Finset ((Fin (2 * E) ⊕ ↥S))).toLeft :=
    vacuumFreeComponentsEquivExternalBlocks_apply d.vertexGraph hVac C
  have hlocal (B : π.parts) :
      (∑ order, QuarticWickDiagram.orderedDysonAmplitude
          (d.componentOrderedDiagram (reindex.symm B)) ε β g
          (d.componentExternalTime externalTime (reindex.symm B)) order) =
        ∑ order, QuarticWickDiagram.orderedDysonAmplitude
          ((F B).slotCongr (Combinatorics.standardSlotEquiv
            ((ComponentAssembly.interactionBlock σ) S B)))
          ε β g (fun i => externalTime ((ComponentAssembly.sourceEquiv π heven).symm ⟨B, i⟩)) order := by
    let C := reindex.symm B
    have hB : C.1.toLeft = B.1 := by
      change (reindex.symm B).1.toLeft = B.1
      rw [← hblock, Equiv.apply_symm_apply]
    have hsector : interactionSector C.1 = (ComponentAssembly.interactionBlock σ) S B :=
      ComponentAssembly.componentInteractionSector_eq π σ S d.vertexGraph hfull C B hB
    have hcount : d.externalPairCount C = B.1.card / 2 :=
      congrArg (fun t : Finset (Fin (2 * E)) => t.card / 2) hB
    refine sum_orderedDysonAmplitude_slotCongr_eq
      (d.restrictComponent C) (F B)
      (d.componentExternalTime externalTime C)
      (fun i => externalTime ((ComponentAssembly.sourceEquiv π heven).symm ⟨B, i⟩))
      ε β g hcount hsector ?_ ?_ ?_ ?_
    · intro i
      exact (Finset.restrictEvenOrder_eq_of_eq d.externalLabel (d.externalSector_card_even C)
        (heven B) hB i).trans
        (ComponentAssembly.assembleDiagram_externalLabel π heven σ S F B i)
    · intro v
      exact ComponentAssembly.assembleDiagram_vertexLabel π heven σ S F B v
    · refine ComponentAssembly.restrictComponent_pairing_transport_eq π heven σ S d hfull C B hB
        (F B).pairing (by rw [hsector, hcount]) ?_
      intro i
      simp only [d, ComponentAssembly.assembleDiagram_pairing]
      rw [Combinatorics.PairingOn.sigmaCongrRight_transport_partner]
    · intro i
      exact Finset.restrictEvenOrder_eq_of_eq externalTime (d.externalSector_card_even C) (heven B) hB i
  let blockOrder := Fintype.equivFin d.vertexGraph.componentPartition.parts
  change (∑ order, d.orderedDysonAmplitude ε β g externalTime order) = _
  rw [d.sum_orderedDysonAmplitude_eq_mul_prod_componentIntegrals
    ε β g externalTime blockOrder,
    ← externalPartitionSourceSign_eq_componentExternalOrderSign_of_vacuumFree d hVac blockOrder,
    hpart]
  apply congrArg (fun z : ℂ => externalPartitionSourceSign π * z)
  exact (Equiv.prod_comp reindex.symm
    (fun C : d.vertexGraph.componentPartition.parts =>
      ∑ order, QuarticWickDiagram.orderedDysonAmplitude
        (d.componentOrderedDiagram C) ε β g
        (d.componentExternalTime externalTime C) order)).symm.trans
    (Finset.prod_congr rfl (fun B _ => hlocal B))

open Classical in
/-- Sum over the connected families of a given size. The count of owner
assignments cancels the product of local factorials. -/
private theorem ComponentAssembly.sum_componentFamiliesOrderedDyson_eq_factorial_mul_signedProduct
    {n : ℕ}
    (π : Finpartition (Finset.univ : Finset (Fin (2 * E))))
    (heven : ∀ B : π.parts, Even (B : Finset (Fin (2 * E))).card)
    {size : π.parts → ℕ}
    (σ : Combinatorics.FamilySlotShuffleTo size n)
    (labels : Fin (2 * E) → Common.FieldLabel Mode)
    (ε : Mode → ℝ) (β : ℝ) (hβ : 0 ≤ β)
    (g : QuarticVertexLabel Mode → ℂ)
    (times : Fin (2 * E) → ℝ) :
    (∑ τ : Combinatorics.FamilySlotShuffleTo size n,
      externalPartitionSourceSign π *
        ∑ F : ComponentAssembly.ConnectedBlockFamily (r := 2) (ExternalLabel := Common.FieldLabel Mode)
          (InternalLabel := QuarticVertexLabel Mode) π τ,
        ∏ B : π.parts,
          if (F B).1.externalLabel = Finset.restrictEvenOrder labels B.1 (heven B) then
            ∑ order, QuarticWickDiagram.orderedDysonAmplitude
              ((F B).1.slotCongr (Combinatorics.standardSlotEquiv
                ((ComponentAssembly.interactionBlock τ)
                  (Finset.univ : Finset (Fin n)) B))) ε β g
              (Finset.restrictEvenOrder times B.1 (heven B)) order
          else 0) =
      (n.factorial : ℂ) * (externalPartitionSourceSign π *
        ∏ B : π.parts,
          ∑ d : {d : QuarticWickDiagram Mode
              ((B : Finset (Fin (2 * E))).card / 2) (size B) //
              d.vertexGraph.Preconnected},
            if d.1.externalLabel =
                Finset.restrictEvenOrder labels (B : Finset (Fin (2 * E))) (heven B)
            then d.1.dysonAmplitude ε β g
              (Finset.restrictEvenOrder times
                (B : Finset (Fin (2 * E))) (heven B))
            else 0) := by
  classical
  let S : Finset (Fin n) := Finset.univ
  have hcard : Fintype.card (Combinatorics.FamilySlotShuffleTo size n) *
      ∏ B : π.parts, (size B).factorial = n.factorial := by
    have h := Fintype.card_congr
      (Combinatorics.familyOrderDecompositionEquivOfSize (total := n)
        (fun B : π.parts => Fin (size B)) size (fun _ => Fintype.card_fin _)
        σ.slotEquiv.symm)
    simp only [Combinatorics.FamilyOrdersOf, Fintype.card_prod, Fintype.card_pi,
      Fintype.card_perm, Fintype.card_fin] at h
    exact (mul_comm _ _).trans h.symm
  -- The source sign is independent of the owner assignment. After removing
  -- it, each shuffle contributes the same product of local labelled sums.
  rw [← Finset.mul_sum, mul_left_comm, ← hcard, Nat.cast_mul, Nat.cast_prod, mul_assoc,
    ← Finset.prod_mul_distrib, ← nsmul_eq_mul, ← Finset.card_univ, ← Finset.sum_const]
  apply congrArg (externalPartitionSourceSign π * ·)
  refine Fintype.sum_congr _ _ fun τ => ?_
  let weight (B : π.parts)
      (d : {d : VertexDiagram.EvenBlocks 2
        (Common.FieldLabel Mode) (QuarticVertexLabel Mode)
        (B.1.card / 2) n ((ComponentAssembly.interactionBlock τ) S B) //
        d.vertexGraph.Preconnected}) : ℂ :=
    if d.1.externalLabel = Finset.restrictEvenOrder labels B.1 (heven B) then
      ∑ order, QuarticWickDiagram.orderedDysonAmplitude
        (d.1.slotCongr (Combinatorics.standardSlotEquiv ((ComponentAssembly.interactionBlock τ) S B)))
        ε β g (Finset.restrictEvenOrder times B.1 (heven B)) order
    else 0
  refine (Fintype.prod_sum weight).symm.trans ?_
  refine Finset.prod_congr rfl fun B _ => ?_
  have hsize : ((ComponentAssembly.interactionBlock τ) S B).card = size B := by
    have h := τ.card_ownerFiber B
    rw [Fintype.card_subtype] at h
    exact h
  conv_rhs => rw [← hsize]
  refine Eq.trans ?_ (sum_orderedDysonAmplitude_eq_factorial_mul_of_slotCongr
    (fun d : {d : QuarticWickDiagram Mode (B.1.card / 2)
        ((ComponentAssembly.interactionBlock τ) S B).card // d.vertexGraph.Preconnected} => d.1)
    (fun e => VertexDiagram.EvenBlocks.preconnectedSlotCongrEquiv e)
    (fun _ _ => rfl) ε β hβ g
    (Finset.restrictEvenOrder labels B.1 (heven B))
    (Finset.restrictEvenOrder times B.1 (heven B)))
  exact Fintype.sum_equiv (VertexDiagram.EvenBlocks.preconnectedSlotCongrEquiv
    (E := B.1.card / 2) (ExternalLabel := Common.FieldLabel Mode)
    (InternalLabel := QuarticVertexLabel Mode)
    (Combinatorics.standardSlotEquiv ((ComponentAssembly.interactionBlock τ) S B)))
    _ _ (fun _ => rfl)

omit [LinearOrder Mode] in
/-- Explicit finite enumeration of vacuum-free fixed-label diagrams, available
when the target type is mentioned in a theorem statement rather than inside
a `by classical` proof. -/
private noncomputable instance vacuumFreeFixedQuarticWickDiagramFintype
    {K n : ℕ} (labels : Fin (2 * K) → Common.FieldLabel Mode) :
    Fintype (VacuumFreeFixedQuarticWickDiagram Mode K n labels) := by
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
    (∑ d : VacuumFreeFixedQuarticWickDiagram Mode K n labels,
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
private theorem vacuumFreeSourceDysonCoefficient_eq_sum_evenPartitionFibers
    {K : ℕ} (ε : Mode → ℝ) (β : ℝ) (g : QuarticVertexLabel Mode → ℂ)
    (labels : Fin (2 * K) → Common.FieldLabel Mode)
    (times : Fin (2 * K) → ℝ) (n : ℕ) :
    vacuumFreeSourceDysonCoefficient ε β g labels times n =
      ∑ π : Finpartition (Finset.univ : Finset (Fin (2 * K))),
        if ∀ B : π.parts, Even (B : Finset (Fin (2 * K))).card then
          ∑ d : VacuumFreeFixedQuarticWickDiagram Mode K n labels,
            if externalComponentPartition d.1.1.vertexGraph = π then
              d.1.1.dysonAmplitude ε β g times else 0
        else 0 := by
  classical
  calc
    _ = ∑ π : Finpartition (Finset.univ : Finset (Fin (2 * K))),
        ∑ d : VacuumFreeFixedQuarticWickDiagram Mode K n labels,
          if externalComponentPartition d.1.1.vertexGraph = π then
            d.1.1.dysonAmplitude ε β g times else 0 := by
      unfold vacuumFreeSourceDysonCoefficient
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
/-- Transfer the external-label restriction to the weight and sum over the
vacuum-free diagrams in the specified external-partition fiber. -/
private theorem sum_vacuumFreeFixedQuarticWickDiagram_partition
    {K n : ℕ} {M : Type*} [AddCommMonoid M]
    (π : Finpartition (Finset.univ : Finset (Fin (2 * K))))
    (labels : Fin (2 * K) → Common.FieldLabel Mode)
    (weight : QuarticWickDiagram Mode K n → M) :
    (∑ d : VacuumFreeFixedQuarticWickDiagram Mode K n labels,
      if externalComponentPartition d.1.1.vertexGraph = π then
        weight d.1.1 else 0) =
      ∑ d : {d : {d : QuarticWickDiagram Mode K n //
          HasNoVacuumComponent d.vertexGraph} //
          externalComponentPartition d.1.vertexGraph = π},
        if d.1.1.externalLabel = labels then weight d.1.1 else 0 := by
  classical
  rw [sum_vacuumFreeFixedQuarticWickDiagram_eq_sum_if
    (Mode := Mode) labels
      (fun d : QuarticWickDiagram Mode K n =>
        if externalComponentPartition d.vertexGraph = π then weight d else 0)]
  calc
    _ = ∑ d : {d : QuarticWickDiagram Mode K n //
          HasNoVacuumComponent d.vertexGraph},
        if externalComponentPartition d.1.vertexGraph = π then
          if d.1.externalLabel = labels then weight d.1 else 0
        else 0 := Finset.sum_congr rfl (by intros; split_ifs <;> simp_all)
    _ = _ := by
      rw [← Finset.sum_filter, ← Finset.sum_subtype_eq_sum_filter, Finset.subtype_univ]

open Classical in
/-- On a fixed external-partition fiber the sum of all labelled interaction-order
integrals is `n!` times the canonical Dyson coefficient. This is an equality
of diagram sums, not a permutation-invariance assumption on a single diagram.
External labels, times and the vacuum-free condition are held fixed. -/
private theorem sum_fixedExternalPartition_orderedDysonAmplitude_eq_factorial_mul
    {K n : ℕ} (π : Finpartition (Finset.univ : Finset (Fin (2 * K))))
    (ε : Mode → ℝ) (β : ℝ) (hβ : 0 ≤ β)
    (g : QuarticVertexLabel Mode → ℂ)
    (labels : Fin (2 * K) → Common.FieldLabel Mode)
    (times : Fin (2 * K) → ℝ) :
    (∑ d : VacuumFreeFixedQuarticWickDiagram Mode K n labels,
      if externalComponentPartition d.1.1.vertexGraph = π then
        ∑ order : Equiv.Perm (Fin n),
          d.1.1.orderedDysonAmplitude ε β g times order
      else 0) =
      (n.factorial : ℂ) *
        ∑ d : VacuumFreeFixedQuarticWickDiagram Mode K n labels,
          if externalComponentPartition d.1.1.vertexGraph = π then
            d.1.1.dysonAmplitude ε β g times else 0 := by
  classical
  let P := {d : {d : QuarticWickDiagram Mode K n //
    HasNoVacuumComponent d.vertexGraph} //
    externalComponentPartition d.1.vertexGraph = π}
  rw [sum_vacuumFreeFixedQuarticWickDiagram_partition π labels
    (fun d : QuarticWickDiagram Mode K n =>
      ∑ order : Equiv.Perm (Fin n), d.orderedDysonAmplitude ε β g times order),
    sum_vacuumFreeFixedQuarticWickDiagram_partition π labels
      (fun d : QuarticWickDiagram Mode K n => d.dysonAmplitude ε β g times)]
  exact sum_orderedDysonAmplitude_eq_factorial_mul_of_slotCongr
    (fun d : P => d.1.1)
    (fun e => VertexDiagram.EvenBlocks.fixedPartitionVacuumFreeSlotCongrEquiv e π)
    (fun _ _ => rfl) ε β hβ g labels times

open Classical in
/-- The fixed-partition physical order-`n` Dyson fiber is the
Koszul-signed sum over realizable interaction-size vectors of products
of connected Dyson coefficients. The integrated interaction-shuffle
weights are preserved without an additional multiplicity. -/
private theorem sum_fixedExternalPartitionDysonFiber_eq_sum_realizableSizes_signedProduct
    {K n : ℕ}
    (π : Finpartition (Finset.univ : Finset (Fin (2 * K))))
    (heven : ∀ B : π.parts, Even (B : Finset (Fin (2 * K))).card)
    (ε : Mode → ℝ) (β : ℝ) (hβ : 0 ≤ β)
    (g : QuarticVertexLabel Mode → ℂ)
    (labels : Fin (2 * K) → Common.FieldLabel Mode)
    (times : Fin (2 * K) → ℝ) :
    (∑ d : VacuumFreeFixedQuarticWickDiagram Mode K n labels,
      if externalComponentPartition d.1.1.vertexGraph = π then
        d.1.1.dysonAmplitude ε β g times else 0) =
      ∑ size ∈ (Finset.univ : Finset π.parts).piAntidiag n,
        externalPartitionSourceSign π *
          ∏ B : π.parts,
            ∑ d : {d : QuarticWickDiagram Mode
                ((B : Finset (Fin (2 * K))).card / 2) (size B) //
                d.vertexGraph.Preconnected},
              if d.1.externalLabel =
                  Finset.restrictEvenOrder labels (B : Finset (Fin (2 * K))) (heven B)
              then d.1.dysonAmplitude ε β g
                (Finset.restrictEvenOrder times (B : Finset (Fin (2 * K))) (heven B))
              else 0 := by
  classical
  apply mul_left_cancel₀ (show (n.factorial : ℂ) ≠ 0 from by exact_mod_cast Nat.factorial_ne_zero n)
  rw [← sum_fixedExternalPartition_orderedDysonAmplitude_eq_factorial_mul
    π ε β hβ g labels times, Finset.mul_sum]
  let X := QuarticWickDiagram Mode K n
  let V := {d : X // HasNoVacuumComponent d.vertexGraph}
  let Q : V → Prop := fun d => externalComponentPartition d.1.vertexGraph = π
  let P := {d : V // Q d}
  let e := ComponentAssembly.fixedPartitionPhysicalSizeShuffleEquiv (r := 2)
    (E := K) (N := n) (ExternalLabel := Common.FieldLabel Mode)
    (InternalLabel := QuarticVertexLabel Mode) π heven
  let S : Finset (Fin n) := Finset.univ
  let sizes := (Finset.univ : Finset π.parts).piAntidiag n
  let family {s : π.parts → ℕ} (τ : Combinatorics.FamilySlotShuffleTo s n) :=
    ComponentAssembly.ConnectedBlockFamily (r := 2) (ExternalLabel := Common.FieldLabel Mode)
          (InternalLabel := QuarticVertexLabel Mode) π τ
  let Y := Σ s : ↥sizes, Σ τ : Combinatorics.FamilySlotShuffleTo s.1 n, family τ
  let f : (Σ z : (Σ s : π.parts → ℕ, Combinatorics.FamilySlotShuffleTo s n),
      family z.2) ≃ Y :=
    { toFun := fun z =>
        ⟨⟨z.1.1, Finset.mem_piAntidiag.mpr
          ⟨Combinatorics.FamilySlotShuffleTo.nonempty_iff_sum.mp ⟨z.1.2⟩,
            fun _ _ => Finset.mem_univ _⟩⟩, z.1.2, z.2⟩
      invFun := fun z => ⟨⟨z.1.1, z.2.1⟩, z.2.2⟩
      left_inv := by rintro ⟨⟨s, τ⟩, F⟩; rfl
      right_inv := by rintro ⟨⟨s, hs⟩, τ, F⟩; rfl }
  let amplitude : X → ℂ := fun d => ∑ order, d.orderedDysonAmplitude ε β g times order
  let weight (d : P) : ℂ := if d.1.1.externalLabel = labels then amplitude d.1.1 else 0
  let localWeight {s : π.parts → ℕ} (τ : Combinatorics.FamilySlotShuffleTo s n)
      (F : family τ) : ℂ :=
    externalPartitionSourceSign π *
      ∏ B : π.parts,
        if (F B).1.externalLabel = Finset.restrictEvenOrder labels B.1 (heven B) then
          ∑ order, QuarticWickDiagram.orderedDysonAmplitude
            ((F B).1.slotCongr (Combinatorics.standardSlotEquiv
              ((ComponentAssembly.interactionBlock τ) S B))) ε β g
            (Finset.restrictEvenOrder times B.1 (heven B)) order
        else 0
  calc
    _ = ∑ d : P, weight d :=
      sum_vacuumFreeFixedQuarticWickDiagram_partition π labels amplitude
    _ = ∑ z : Y, localWeight z.2.1 z.2.2 := by
      -- Reindex in the assembly direction: the inverse sends a family
      -- directly to its diagram, with no reconstruction equality to transport.
      symm
      refine Fintype.sum_equiv (e.trans f).symm _ _ ?_
      rintro ⟨s, τ, F⟩
      let D := fun B => (F B).1
      let d := ComponentAssembly.assembleDiagram π heven τ S D
      change localWeight τ F = if d.externalLabel = labels then amplitude d else 0
      unfold localWeight amplitude
      rw [Fintype.prod_ite_zero, mul_ite, mul_zero,
        ComponentAssembly.assembleConnectedBlocks_orderedSum_eq_subsetTimes
          π heven τ D (fun B => (F B).2) ε β g times]
      exact if_congr (ComponentAssembly.assembleDiagram_externalLabel_eq_iff
        π heven τ S D labels).symm rfl rfl
    _ = ∑ s : ↥sizes, ∑ τ : Combinatorics.FamilySlotShuffleTo s.1 n,
          ∑ F : family τ, localWeight τ F := by
      rw [Fintype.sum_sigma]
      apply Finset.sum_congr rfl
      intro s _
      exact Fintype.sum_sigma (fun z : Σ τ : Combinatorics.FamilySlotShuffleTo s.1 n,
        family τ => localWeight z.1 z.2)
    _ = _ := by
      conv_rhs => rw [← Finset.sum_coe_sort]
      apply Finset.sum_congr rfl
      intro s _
      obtain ⟨σ⟩ :=
        Combinatorics.FamilySlotShuffleTo.nonempty_iff_sum.mpr
          (Finset.mem_piAntidiag.mp s.2).1
      simpa only [localWeight, Finset.mul_sum] using
        (ComponentAssembly.sum_componentFamiliesOrderedDyson_eq_factorial_mul_signedProduct
          π heven σ labels ε β hβ g times)

/-- Fully external-connected, vacuum-free Dyson coefficient using the actual
integrated signed Wick diagram amplitude, with all labels and times fixed. -/
noncomputable def connectedSourceDysonCoefficient {K : ℕ}
    (ε : Mode → ℝ) (β : ℝ) (g : QuarticVertexLabel Mode → ℂ)
    (labels : Fin (2 * K) → Common.FieldLabel Mode)
    (times : Fin (2 * K) → ℝ) (n : ℕ) : ℂ := by
  classical
  exact ∑ d : VacuumFreeFixedQuarticWickDiagram Mode K n labels,
    if AllExternalVerticesConnected d.1.1.vertexGraph then
      d.1.1.dysonAmplitude ε β g times else 0

open Classical in
/-- For a nonempty external sector, summing all preconnected physical Wick
diagrams with a fixed label indicator is the established fully externally
connected Dyson coefficient. This uses graph connectivity and finite
subtype reindexing, not an additional diagram model. -/
private theorem sum_preconnectedDyson_eq_connectedCoefficient
    {K n : ℕ} (hK : 0 < K)
    (ε : Mode → ℝ) (β : ℝ) (g : QuarticVertexLabel Mode → ℂ)
    (labels : Fin (2 * K) → Common.FieldLabel Mode)
    (times : Fin (2 * K) → ℝ) :
    (∑ d : {d : QuarticWickDiagram Mode K n //
        d.vertexGraph.Preconnected},
      if d.1.externalLabel = labels then
        d.1.dysonAmplitude ε β g times else 0) =
      connectedSourceDysonCoefficient ε β g labels times n := by
  classical
  letI : Nonempty (Fin (2 * K)) := ⟨⟨0, by omega⟩⟩
  let X := QuarticWickDiagram Mode K n
  let P : X → Prop := fun d => d.vertexGraph.Preconnected
  let V : X → Prop := fun d => HasNoVacuumComponent d.vertexGraph
  let C : X → Prop := fun d => AllExternalVerticesConnected d.vertexGraph
  let L : X → Prop := fun d => d.externalLabel = labels
  let w : X → ℂ := fun d => d.dysonAmplitude ε β g times
  have hpre (d : X) : P d ↔ V d ∧ C d :=
    preconnected_iff_hasNoVacuumComponent_and_allExternalVerticesConnected d.vertexGraph
  unfold connectedSourceDysonCoefficient
  calc
    _ = ∑ d : X, if P d then (if L d then w d else 0) else 0 := by
      symm
      rw [← Finset.sum_filter, ← Finset.sum_subtype_eq_sum_filter, Finset.subtype_univ]
    _ = ∑ d : X, if V d then (if L d then (if C d then w d else 0) else 0) else 0 := by
      apply Finset.sum_congr rfl
      intro d _
      simp only [← ite_and, hpre d, and_assoc, and_comm]
    _ = ∑ d : {d : X // V d}, if L d.1 then (if C d.1 then w d.1 else 0) else 0 := by
      rw [← Finset.sum_filter, ← Finset.sum_subtype_eq_sum_filter, Finset.subtype_univ]
    _ = _ :=
      (sum_vacuumFreeFixedQuarticWickDiagram_eq_sum_if
        labels (fun d : X => if C d then w d else 0)).symm

/-- The fixed-label connected Dyson coefficient is the top external-partition
fiber of the vacuum-free diagram sum. For `K = 0` this is the empty partition,
not a one-block cumulant. -/
theorem connectedSourceDysonCoefficient_eq_topPartitionFiber
    {K : ℕ} (ε : Mode → ℝ) (β : ℝ) (g : QuarticVertexLabel Mode → ℂ)
    (labels : Fin (2 * K) → Common.FieldLabel Mode)
    (times : Fin (2 * K) → ℝ) (n : ℕ) :
    connectedSourceDysonCoefficient ε β g labels times n =
      ∑ d : VacuumFreeFixedQuarticWickDiagram Mode K n labels,
        if externalComponentPartition d.1.1.vertexGraph = ⊤ then
          d.1.1.dysonAmplitude ε β g times else 0 := by
  classical
  simp only [connectedSourceDysonCoefficient,
    ← allExternalVerticesConnected_iff_externalComponentPartition_eq_top]

/-- The formal Dyson series of the fully externally connected diagram sector,
defined from its physical connected-diagram coefficients. -/
noncomputable def connectedSourceDysonSeries {K : ℕ}
    (ε : Mode → ℝ) (β : ℝ) (g : QuarticVertexLabel Mode → ℂ)
    (labels : Fin (2 * K) → Common.FieldLabel Mode)
    (times : Fin (2 * K) → ℝ) : PowerSeries ℂ :=
  PowerSeries.mk (connectedSourceDysonCoefficient ε β g labels times)

open Classical in
/-- The integrated Dyson coefficient at a fixed external partition and
interaction order is the Koszul-signed Cauchy coefficient of the product
of connected Dyson diagram series. -/
private theorem sum_fixedExternalPartitionDysonFiber_eq_signedCoeffConnectedSeries
    {K n : ℕ}
    (π : Finpartition (Finset.univ : Finset (Fin (2 * K))))
    (heven : ∀ B : π.parts, Even (B : Finset (Fin (2 * K))).card)
    (ε : Mode → ℝ) (β : ℝ) (hβ : 0 ≤ β)
    (g : QuarticVertexLabel Mode → ℂ)
    (labels : Fin (2 * K) → Common.FieldLabel Mode)
    (times : Fin (2 * K) → ℝ) :
    (∑ d : VacuumFreeFixedQuarticWickDiagram Mode K n labels,
      if externalComponentPartition d.1.1.vertexGraph = π then
        d.1.1.dysonAmplitude ε β g times else 0) =
      externalPartitionSourceSign π *
        PowerSeries.coeff n
          (∏ B : π.parts,
            connectedSourceDysonSeries ε β g
              (Finset.restrictEvenOrder labels (B : Finset (Fin (2 * K))) (heven B))
              (Finset.restrictEvenOrder times (B : Finset (Fin (2 * K))) (heven B))) := by
  classical
  have hpositive (B : π.parts) :
      0 < (B : Finset (Fin (2 * K))).card / 2 := by
    have hp : 0 < (B : Finset (Fin (2 * K))).card :=
      Finset.card_pos.mpr (π.nonempty_of_mem_parts B.2)
    obtain ⟨k, hk⟩ := heven B
    omega
  rw [sum_fixedExternalPartitionDysonFiber_eq_sum_realizableSizes_signedProduct
    π heven ε β hβ g labels times, ← Finset.mul_sum, PowerSeries.coeff_prod]
  apply congrArg (fun z : ℂ => externalPartitionSourceSign π * z)
  have hs : (Finset.univ : Finset π.parts).piAntidiag n =
      ((Finset.univ : Finset π.parts).finsuppAntidiag n).map
        (Finsupp.equivFunOnFinite : (π.parts →₀ ℕ) ≃ (π.parts → ℕ)).toEmbedding := by
    ext size
    simp [Finset.mem_piAntidiag, Finset.mem_map_equiv, Finset.mem_finsuppAntidiag]
  rw [hs, Finset.sum_map]
  refine Finset.sum_congr rfl fun size _ => Finset.prod_congr rfl fun B _ => ?_
  rw [connectedSourceDysonSeries, PowerSeries.coeff_mk]
  exact sum_preconnectedDyson_eq_connectedCoefficient (hpositive B) ε β g _ _

open Classical in
/-- The full genuine vacuum-free physical Dyson coefficient is the sum
over even external-component partitions of Koszul-signed coefficients
of products of physically connected external-block Dyson series. -/
private theorem vacuumFreeSourceDysonCoefficient_eq_sum_evenPartitionConnectedSeries
    {K n : ℕ}
    (ε : Mode → ℝ) (β : ℝ) (hβ : 0 ≤ β)
    (g : QuarticVertexLabel Mode → ℂ)
    (labels : Fin (2 * K) → Common.FieldLabel Mode)
    (times : Fin (2 * K) → ℝ) :
    vacuumFreeSourceDysonCoefficient ε β g labels times n =
      ∑ π : Finpartition (Finset.univ : Finset (Fin (2 * K))),
        if heven : ∀ B : π.parts, Even (B : Finset (Fin (2 * K))).card then
          externalPartitionSourceSign π *
            PowerSeries.coeff n
              (∏ B : π.parts,
                connectedSourceDysonSeries ε β g
                  (Finset.restrictEvenOrder labels (B : Finset (Fin (2 * K))) (heven B))
                  (Finset.restrictEvenOrder times (B : Finset (Fin (2 * K))) (heven B)))
        else 0 := by
  classical
  rw [vacuumFreeSourceDysonCoefficient_eq_sum_evenPartitionFibers]
  apply Finset.sum_congr rfl
  intro π _
  split_ifs with heven
  · exact sum_fixedExternalPartitionDysonFiber_eq_signedCoeffConnectedSeries
      π heven ε β hβ g labels times
  · rfl

/-- A vacuum-free diagram with two external legs connects the pair, at any real `β`. -/
theorem vacuumFreeSourceDysonSeries_eq_connected_two
    (ε : Mode → ℝ) (β : ℝ) (g : QuarticVertexLabel Mode → ℂ)
    (labels : Fin 2 → Common.FieldLabel Mode)
    (times : Fin 2 → ℝ) :
    vacuumFreeSourceDysonSeries (E := 1) ε β g labels times =
      connectedSourceDysonSeries (K := 1) ε β g labels times := by
  classical
  apply PowerSeries.ext
  intro n
  simp only [vacuumFreeSourceDysonSeries, connectedSourceDysonSeries,
    PowerSeries.coeff_mk, vacuumFreeSourceDysonCoefficient,
    connectedSourceDysonCoefficient]
  exact Finset.sum_congr (by ext d; simp) fun d _ => by
    simp only [d.1.1.allExternalVerticesConnected_two, ↓reduceIte]

open Classical in
/-- The physical vacuum-free Dyson series is the finite Koszul-signed
external-partition sum of products of connected Dyson series in
`PowerSeries ℂ`. The equality preserves canonical source order and
the physical Dyson coefficients. -/
theorem vacuumFreeSourceDysonSeries_eq_sum_evenPartitionConnectedSeries
    {K : ℕ}
    (ε : Mode → ℝ) (β : ℝ) (hβ : 0 ≤ β)
    (g : QuarticVertexLabel Mode → ℂ)
    (labels : Fin (2 * K) → Common.FieldLabel Mode)
    (times : Fin (2 * K) → ℝ) :
    vacuumFreeSourceDysonSeries ε β g labels times =
      ∑ π : Finpartition (Finset.univ : Finset (Fin (2 * K))),
        if heven : ∀ B : π.parts, Even (B : Finset (Fin (2 * K))).card then
          PowerSeries.C (externalPartitionSourceSign π) *
            ∏ B : π.parts,
              connectedSourceDysonSeries ε β g
                (Finset.restrictEvenOrder labels (B : Finset (Fin (2 * K))) (heven B))
                (Finset.restrictEvenOrder times (B : Finset (Fin (2 * K))) (heven B))
        else 0 := by
  classical
  apply PowerSeries.ext
  intro n
  simp only [vacuumFreeSourceDysonSeries, PowerSeries.coeff_mk]
  rw [vacuumFreeSourceDysonCoefficient_eq_sum_evenPartitionConnectedSeries
    ε β hβ g labels times]
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro π _
  split_ifs with heven
  · simp only [PowerSeries.coeff_C_mul]
  · simp only [map_zero]

end Fermionic
end SecondQuantization
