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
import Mathlib.Tactic.Tauto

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
open Combinatorics.VertexDiagram.EvenBlocks (slotCongrEquiv)

open Common
open scoped BigOperators

variable {Mode : Type*} [LinearOrder Mode] [Fintype Mode] {r E : ℕ}

-- Compare ordinary fields after identifying the finite indices, before standardization.
private theorem sum_orderedDysonAmplitude_slotCongr_eq {p q n : ℕ}
    {S T : Finset (Fin n)}
    (d₁ : VertexDiagram.EvenBlocks r (Common.LadderLabel Mode) (NumberConservingVertexLabel Mode r) p n S)
    (d₂ : VertexDiagram.EvenBlocks r (Common.LadderLabel Mode) (NumberConservingVertexLabel Mode r) q n T)
    (t₁ : Fin (2 * p) → ℝ) (t₂ : Fin (2 * q) → ℝ)
    (ε : Mode → ℝ) (β : ℝ) (g : NumberConservingVertexLabel Mode r → ℂ)
    (hp : p = q) (hST : S = T)
    (he : ∀ i, d₁.externalLabel ((finCongr (congrArg (fun k : ℕ => 2 * k) hp)).symm i) =
      d₂.externalLabel i)
    (hv : ∀ v : ↥T, d₁.vertexLabel ⟨v.1, hST.symm ▸ v.2⟩ = d₂.vertexLabel v)
    (hpair : d₁.pairing.transport
      (finCongr (congrArg (fun k : ℕ => 2 * k)
        (show r * S.card + p = r * T.card + q by rw [hp, hST]))).symm = d₂.pairing)
    (ht : ∀ i, t₁ ((finCongr (congrArg (fun k : ℕ => 2 * k) hp)).symm i) = t₂ i) :
    (∑ order, WickDiagram.orderedDysonAmplitude
      (slotCongrEquiv (Combinatorics.standardSlotEquiv S rfl) d₁) ε β g t₁ order) =
      ∑ order, WickDiagram.orderedDysonAmplitude
        (slotCongrEquiv (Combinatorics.standardSlotEquiv T rfl) d₂) ε β g t₂ order := by
  have hcards : r * S.card + p = r * T.card + q := by rw [hp, hST]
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
      VertexDiagram.EvenBlocks r (Common.LadderLabel Mode) (NumberConservingVertexLabel Mode r)
        (B.1.halfCard (heven B)) n
        ((Finset.univ : Finset (Fin n)) ∩ σ.blockSlotSet B))
    (hconnected : ∀ B, (F B).vertexGraph.Preconnected)
    (ε : Mode → ℝ) (β : ℝ) (g : NumberConservingVertexLabel Mode r → ℂ)
    (externalTime : Fin (2 * E) → ℝ) :
    let d : WickDiagram Mode r E n :=
      (ComponentAssembly.assembleDiagram π heven σ) (Finset.univ : Finset (Fin n)) F
    (∑ order, d.orderedDysonAmplitude ε β g externalTime order) =
      Finpartition.koszulSign ℂ π *
        ∏ B : π.parts,
          ∑ order, WickDiagram.orderedDysonAmplitude
            (slotCongrEquiv (Combinatorics.standardSlotEquiv
              ((Finset.univ : Finset (Fin n)) ∩ σ.blockSlotSet B) rfl) (F B))
            ε β g (Finset.restrictEvenOrder externalTime
              (B : Finset (Fin (2 * E))) (heven B)) order := by
  classical
  let S : Finset (Fin n) := Finset.univ
  let d : WickDiagram Mode r E n := (ComponentAssembly.assembleDiagram π heven σ) S F
  have hfull := ComponentAssembly.componentPartition_assembleDiagram π heven σ S F hconnected
  have hVac := surjective_componentMk_inl_of_extendPart π _ d.vertexGraph hfull
  have hpart : d.vertexGraph.componentPartitionAlong Sum.inl = π :=
    ((π.fibers_eq_extendPart_iff _ d.vertexGraph.connectedComponentMk).mp hfull).1
  let reindex : d.vertexGraph.componentPartition.parts ≃ π.parts :=
    (Finpartition.fiberPartsEquivAlong d.vertexGraph.connectedComponentMk Sum.inl (fun {_} _ => hVac _)).trans
      (Equiv.subtypeEquivRight (fun _ => by
        rw [show Finpartition.fibers (d.vertexGraph.connectedComponentMk ∘ Sum.inl) = π from hpart]))
  have hblock (C : d.vertexGraph.componentPartition.parts) :
      (reindex C : Finset (Fin (2 * E))) =
        (C.1 : Finset ((Fin (2 * E) ⊕ ↥S))).toLeft :=
    Finpartition.fiberPartsEquivAlong_inl d.vertexGraph.connectedComponentMk (fun {_} _ => hVac _) C
  have hlocal (B : π.parts) :
      (∑ order, WickDiagram.orderedDysonAmplitude
          (d.componentOrderedDiagram (reindex.symm B)) ε β g
          (d.componentExternalTime externalTime (reindex.symm B)) order) =
        ∑ order, WickDiagram.orderedDysonAmplitude
          (slotCongrEquiv (Combinatorics.standardSlotEquiv
            (S ∩ σ.blockSlotSet B) rfl) (F B))
          ε β g (fun i => externalTime ((ComponentAssembly.sourceEquiv π heven).symm ⟨B, i⟩)) order := by
    let C := reindex.symm B
    have hB : C.1.toLeft = B.1 := by
      change (reindex.symm B).1.toLeft = B.1
      rw [← hblock, Equiv.apply_symm_apply]
    have hsector : rightSubtypeSector C.1 = S ∩ σ.blockSlotSet B := by
      rw [rightSubtypeSector_eq_filter C.1 (fun v => σ.owner v = B)
        (fun v => π.mem_iff_extendPart _ d.vertexGraph.componentPartition hfull C B hB (.inr v))]
      ext v
      simp only [S, Finset.mem_filter, Finset.mem_inter, σ.mem_blockSlotSet]
    have hcount : d.externalPairCount C = B.1.halfCard (heven B) :=
      Finset.halfCard_congr (d.externalSector_card_even C) (heven B) hB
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
    ← koszulSign_eq_componentExternalOrderSign_of_vacuumFree d hVac blockOrder,
    hpart]
  apply congrArg (fun z : ℂ => Finpartition.koszulSign ℂ π * z)
  exact (Equiv.prod_comp reindex.symm
    (fun C : d.vertexGraph.componentPartition.parts =>
      ∑ order, WickDiagram.orderedDysonAmplitude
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
    (labels : Fin (2 * E) → Common.LadderLabel Mode)
    (ε : Mode → ℝ) (β : ℝ) (hβ : 0 ≤ β)
    (g : NumberConservingVertexLabel Mode r → ℂ)
    (times : Fin (2 * E) → ℝ) :
    (∑ τ : Combinatorics.FamilySlotShuffleTo size n,
      Finpartition.koszulSign ℂ π *
        ∑ F : ComponentAssembly.ConnectedBlockFamily (r := r) (ExternalLabel := Common.LadderLabel Mode)
          (InternalLabel := NumberConservingVertexLabel Mode r) π heven τ,
        ∏ B : π.parts,
          if (F B).1.externalLabel = Finset.restrictEvenOrder labels B.1 (heven B) then
            ∑ order, WickDiagram.orderedDysonAmplitude
              (slotCongrEquiv (Combinatorics.standardSlotEquiv
                ((Finset.univ : Finset (Fin n)) ∩ τ.blockSlotSet B) rfl) (F B).1) ε β g
              (Finset.restrictEvenOrder times B.1 (heven B)) order
          else 0) =
      (n.factorial : ℂ) * (Finpartition.koszulSign ℂ π *
        ∏ B : π.parts,
          ∑ d : {d : WickDiagram Mode r
              (B.1.halfCard (heven B)) (size B) //
              d.vertexGraph.Connected},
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
      (Combinatorics.familyOrderDecompositionEquiv (total := n)
        (fun B : π.parts => Fin (size B)) size (fun _ => Fintype.card_fin _)
        σ.slotEquiv.symm)
    simp only [Combinatorics.FamilyOrders, Fintype.card_prod, Fintype.card_pi,
      Fintype.card_perm, Fintype.card_fin] at h
    exact (mul_comm _ _).trans h.symm
  -- The source sign is independent of the owner assignment. After removing
  -- it, each shuffle contributes the same product of local labelled sums.
  rw [← Finset.mul_sum, mul_left_comm, ← hcard, Nat.cast_mul, Nat.cast_prod, mul_assoc,
    ← Finset.prod_mul_distrib, ← nsmul_eq_mul, ← Finset.card_univ, ← Finset.sum_const]
  apply congrArg (Finpartition.koszulSign ℂ π * ·)
  refine Fintype.sum_congr _ _ fun τ => ?_
  let weight (B : π.parts)
      (d : {d : VertexDiagram.EvenBlocks r
        (Common.LadderLabel Mode) (NumberConservingVertexLabel Mode r)
        (B.1.halfCard (heven B)) n (S ∩ τ.blockSlotSet B) //
        d.vertexGraph.Connected}) : ℂ :=
    if d.1.externalLabel = Finset.restrictEvenOrder labels B.1 (heven B) then
      ∑ order, WickDiagram.orderedDysonAmplitude
        (slotCongrEquiv (Combinatorics.standardSlotEquiv (S ∩ τ.blockSlotSet B) rfl) d.1)
        ε β g (Finset.restrictEvenOrder times B.1 (heven B)) order
    else 0
  refine (Fintype.prod_sum weight).symm.trans ?_
  refine Finset.prod_congr rfl fun B _ => ?_
  have hsize : (S ∩ τ.blockSlotSet B).card = size B := by
    simp [S]
  conv_rhs => rw [← hsize]
  refine Eq.trans ?_ (sum_orderedDysonAmplitude_eq_factorial_mul_of_slotCongr
    (fun d : {d : WickDiagram Mode r (B.1.halfCard (heven B))
        (S ∩ τ.blockSlotSet B).card // d.vertexGraph.Connected} => d.1)
    (fun e => Equiv.subtypeEquiv (slotCongrEquiv e)
      (fun d => (d.slotCongrVertexGraphIso e).connected_iff))
    (fun _ _ => rfl) ε β hβ g
    (Finset.restrictEvenOrder labels B.1 (heven B))
    (Finset.restrictEvenOrder times B.1 (heven B)))
  let e := Combinatorics.standardSlotEquiv (S ∩ τ.blockSlotSet B) rfl
  exact Fintype.sum_equiv (Equiv.subtypeEquiv
    (slotCongrEquiv (E := B.1.halfCard (heven B)) (ExternalLabel := Common.LadderLabel Mode)
      (InternalLabel := NumberConservingVertexLabel Mode r) e)
    (fun d => (d.slotCongrVertexGraphIso e).connected_iff)) _ _ (fun _ => rfl)

omit [LinearOrder Mode] in
/-- Explicit finite enumeration of vacuum-free fixed-label diagrams, available
when the target type is mentioned in a theorem statement rather than inside
a `by classical` proof. -/
private noncomputable instance vacuumFreeFixedWickDiagramFintype
    {K n : ℕ} (labels : Fin (2 * K) → Common.LadderLabel Mode) :
    Fintype (VacuumFreeFixedWickDiagram Mode r K n labels) := by
  classical
  exact Fintype.ofFinite _

/-- A physical vacuum-free Wick diagram can never have an external
connected component with an odd number of fermion insertions. Therefore
the *actual integrated Dyson partition fiber* at an odd-block partition
vanishes term by term, without a cancellation or cumulant assumption. -/
theorem fixedExternalPartitionDysonFiber_eq_zero_of_oddBlock
    {K n : ℕ} (π : Finpartition (Finset.univ : Finset (Fin (2 * K))))
    (B : π.parts) (hodd : ¬ Even (B : Finset (Fin (2 * K))).card)
    (ε : Mode → ℝ) (β : ℝ) (g : NumberConservingVertexLabel Mode r → ℂ)
    (labels : Fin (2 * K) → Common.LadderLabel Mode)
    (times : Fin (2 * K) → ℝ) :
    (∑ d : VacuumFreeFixedWickDiagram Mode r K n labels,
      if d.1.1.vertexGraph.componentPartitionAlong Sum.inl = π then
        d.1.1.dysonAmplitude ε β g times else 0) = 0 := by
  classical
  apply Finset.sum_eq_zero
  intro d _
  by_cases hp : d.1.1.vertexGraph.componentPartitionAlong Sum.inl = π
  · have hB : B.1 ∈ (d.1.1.vertexGraph.componentPartitionAlong Sum.inl).parts := by
      rw [hp]
      exact B.2
    obtain ⟨C, hC⟩ :=
      (Finpartition.fiberPartsEquivAlong d.1.1.vertexGraph.connectedComponentMk Sum.inl
        (fun {_} _ => d.2 _)).surjective
        ⟨B.1, hB⟩
    have hleft : C.1.toLeft = B.1 :=
      (Finpartition.fiberPartsEquivAlong_inl d.1.1.vertexGraph.connectedComponentMk
        (fun {_} _ => d.2 _) C).symm.trans (congrArg Subtype.val hC)
    rw [← hleft] at hodd
    exact (hodd (d.1.1.externalSector_card_even C)).elim
  · simp only [hp, ↓reduceIte]

open Classical in
/-- Transfer the external-label restriction to the weight and sum over the
vacuum-free diagrams in the specified external-partition fiber. -/
private theorem sum_vacuumFreeFixedWickDiagram_partition
    {K n : ℕ} {M : Type*} [AddCommMonoid M]
    (π : Finpartition (Finset.univ : Finset (Fin (2 * K))))
    (labels : Fin (2 * K) → Common.LadderLabel Mode)
    (weight : WickDiagram Mode r K n → M) :
    (∑ d : VacuumFreeFixedWickDiagram Mode r K n labels,
      if d.1.1.vertexGraph.componentPartitionAlong Sum.inl = π then
        weight d.1.1 else 0) =
      ∑ d : {d : {d : WickDiagram Mode r K n //
          Function.Surjective (d.vertexGraph.connectedComponentMk ∘ Sum.inl)} //
          d.1.vertexGraph.componentPartitionAlong Sum.inl = π},
        if d.1.1.externalLabel = labels then weight d.1.1 else 0 := by
  classical
  rw [sum_vacuumFreeFixedWickDiagram_eq_sum_if
    (Mode := Mode) labels
      (fun d : WickDiagram Mode r K n =>
        if d.vertexGraph.componentPartitionAlong Sum.inl = π then weight d else 0)]
  calc
    _ = ∑ d : {d : WickDiagram Mode r K n //
          Function.Surjective (d.vertexGraph.connectedComponentMk ∘ Sum.inl)},
        if d.1.vertexGraph.componentPartitionAlong Sum.inl = π then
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
    (g : NumberConservingVertexLabel Mode r → ℂ)
    (labels : Fin (2 * K) → Common.LadderLabel Mode)
    (times : Fin (2 * K) → ℝ) :
    (∑ d : VacuumFreeFixedWickDiagram Mode r K n labels,
      if d.1.1.vertexGraph.componentPartitionAlong Sum.inl = π then
        ∑ order : Equiv.Perm (Fin n),
          d.1.1.orderedDysonAmplitude ε β g times order
      else 0) =
      (n.factorial : ℂ) *
        ∑ d : VacuumFreeFixedWickDiagram Mode r K n labels,
          if d.1.1.vertexGraph.componentPartitionAlong Sum.inl = π then
            d.1.1.dysonAmplitude ε β g times else 0 := by
  classical
  let P := {d : {d : WickDiagram Mode r K n //
    Function.Surjective (d.vertexGraph.connectedComponentMk ∘ Sum.inl)} //
    d.1.vertexGraph.componentPartitionAlong Sum.inl = π}
  rw [sum_vacuumFreeFixedWickDiagram_partition π labels
    (fun d : WickDiagram Mode r K n =>
      ∑ order : Equiv.Perm (Fin n), d.orderedDysonAmplitude ε β g times order),
    sum_vacuumFreeFixedWickDiagram_partition π labels
      (fun d : WickDiagram Mode r K n => d.dysonAmplitude ε β g times)]
  exact sum_orderedDysonAmplitude_eq_factorial_mul_of_slotCongr
    (fun d : P => d.1.1)
    (fun e => Equiv.subtypeEquiv
      (Equiv.subtypeEquiv (slotCongrEquiv e)
        (fun d => (d.slotCongrVertexGraphIso e).surjective_componentMk_comp_iff
          (f := Sum.inl) (g := Sum.inl) (fun _ => rfl)))
      (fun d => by
        change d.1.vertexGraph.componentPartitionAlong Sum.inl = π ↔
          (slotCongrEquiv e d.1).vertexGraph.componentPartitionAlong Sum.inl = π
        rw [SimpleGraph.Iso.componentPartitionAlong_eq (f := Sum.inl) (g := Sum.inl)
          (d.1.slotCongrVertexGraphIso e) (fun _ => rfl)]))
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
    (g : NumberConservingVertexLabel Mode r → ℂ)
    (labels : Fin (2 * K) → Common.LadderLabel Mode)
    (times : Fin (2 * K) → ℝ) :
    (∑ d : VacuumFreeFixedWickDiagram Mode r K n labels,
      if d.1.1.vertexGraph.componentPartitionAlong Sum.inl = π then
        d.1.1.dysonAmplitude ε β g times else 0) =
      ∑ size ∈ (Finset.univ : Finset π.parts).piAntidiag n,
        Finpartition.koszulSign ℂ π *
          ∏ B : π.parts,
            ∑ d : {d : WickDiagram Mode r
                (B.1.halfCard (heven B)) (size B) //
                d.vertexGraph.Connected},
              if d.1.externalLabel =
                  Finset.restrictEvenOrder labels (B : Finset (Fin (2 * K))) (heven B)
              then d.1.dysonAmplitude ε β g
                (Finset.restrictEvenOrder times (B : Finset (Fin (2 * K))) (heven B))
              else 0 := by
  classical
  apply mul_left_cancel₀ (show (n.factorial : ℂ) ≠ 0 from by exact_mod_cast Nat.factorial_ne_zero n)
  rw [← sum_fixedExternalPartition_orderedDysonAmplitude_eq_factorial_mul
    π ε β hβ g labels times, Finset.mul_sum]
  let X := WickDiagram Mode r K n
  let V := {d : X // Function.Surjective (d.vertexGraph.connectedComponentMk ∘ Sum.inl)}
  let Q : V → Prop := fun d => d.1.vertexGraph.componentPartitionAlong Sum.inl = π
  let P := {d : V // Q d}
  let e := ComponentAssembly.fixedPartitionPhysicalSizeShuffleEquiv (r := r)
    (E := K) (N := n) (ExternalLabel := Common.LadderLabel Mode)
    (InternalLabel := NumberConservingVertexLabel Mode r) π heven
  let S : Finset (Fin n) := Finset.univ
  let sizes := (Finset.univ : Finset π.parts).piAntidiag n
  let family {s : π.parts → ℕ} (τ : Combinatorics.FamilySlotShuffleTo s n) :=
    ComponentAssembly.ConnectedBlockFamily (r := r) (ExternalLabel := Common.LadderLabel Mode)
          (InternalLabel := NumberConservingVertexLabel Mode r) π heven τ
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
    Finpartition.koszulSign ℂ π *
      ∏ B : π.parts,
        if (F B).1.externalLabel = Finset.restrictEvenOrder labels B.1 (heven B) then
          ∑ order, WickDiagram.orderedDysonAmplitude
            (slotCongrEquiv (Combinatorics.standardSlotEquiv
              (S ∩ τ.blockSlotSet B) rfl) (F B).1) ε β g
            (Finset.restrictEvenOrder times B.1 (heven B)) order
        else 0
  calc
    _ = ∑ d : P, weight d :=
      sum_vacuumFreeFixedWickDiagram_partition π labels amplitude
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
          π heven τ D (fun B => (F B).2.preconnected) ε β g times]
      refine if_congr ?_ rfl rfl
      symm
      change d.externalLabel = labels ↔ ∀ B : π.parts, (D B).externalLabel =
        fun i => labels ((ComponentAssembly.sourceEquiv π heven).symm ⟨B, i⟩)
      rw [funext_iff, (ComponentAssembly.sourceEquiv π heven).forall_congr_left, Sigma.forall]
      simp only [d, ComponentAssembly.assembleDiagram_externalLabel, funext_iff]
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
    (ε : Mode → ℝ) (β : ℝ) (g : NumberConservingVertexLabel Mode r → ℂ)
    (labels : Fin (2 * K) → Common.LadderLabel Mode)
    (times : Fin (2 * K) → ℝ) (n : ℕ) : ℂ := by
  classical
  exact ∑ d : VacuumFreeFixedWickDiagram Mode r K n labels,
    if (Set.range (d.1.1.vertexGraph.connectedComponentMk ∘ Sum.inl)).Subsingleton then
      d.1.1.dysonAmplitude ε β g times else 0

/-- The fixed-label connected Dyson coefficient is the top external-partition
fiber of the vacuum-free diagram sum. For `K = 0` this is the empty partition,
not a one-block cumulant. -/
theorem connectedSourceDysonCoefficient_eq_topPartitionFiber
    {K : ℕ} (ε : Mode → ℝ) (β : ℝ) (g : NumberConservingVertexLabel Mode r → ℂ)
    (labels : Fin (2 * K) → Common.LadderLabel Mode)
    (times : Fin (2 * K) → ℝ) (n : ℕ) :
    connectedSourceDysonCoefficient ε β g labels times n =
      ∑ d : VacuumFreeFixedWickDiagram Mode r K n labels,
        if d.1.1.vertexGraph.componentPartitionAlong Sum.inl = ⊤ then
          d.1.1.dysonAmplitude ε β g times else 0 := by
  classical
  simp only [connectedSourceDysonCoefficient,
    SimpleGraph.componentPartitionAlong, ← Finpartition.subsingleton_range_iff_fibers_eq_top]

open Classical in
/-- On a nonempty external sector, the top partition and absence of vacuum
components together characterize connected diagrams. -/
private theorem sum_connectedDyson_eq_connectedCoefficient
    {K n : ℕ} [Nonempty (Fin (2 * K))]
    (ε : Mode → ℝ) (β : ℝ) (g : NumberConservingVertexLabel Mode r → ℂ)
    (labels : Fin (2 * K) → Common.LadderLabel Mode)
    (times : Fin (2 * K) → ℝ) :
    (∑ d : {d : WickDiagram Mode r K n //
        d.vertexGraph.Connected},
      if d.1.externalLabel = labels then
        d.1.dysonAmplitude ε β g times else 0) =
      connectedSourceDysonCoefficient ε β g labels times n := by
  classical
  rw [connectedSourceDysonCoefficient_eq_topPartitionFiber,
    sum_vacuumFreeFixedWickDiagram_partition ⊤ labels
      (fun d : WickDiagram Mode r K n => d.dysonAmplitude ε β g times)]
  let V (d : WickDiagram Mode r K n) := Function.Surjective (d.vertexGraph.connectedComponentMk ∘ Sum.inl)
  let C (d : WickDiagram Mode r K n) := d.vertexGraph.componentPartitionAlong Sum.inl = ⊤
  have h (d : WickDiagram Mode r K n) : V d ∧ C d ↔ d.vertexGraph.Connected := by
    simp only [C, SimpleGraph.componentPartitionAlong, ← Finpartition.subsingleton_range_iff_fibers_eq_top]
    exact (d.vertexGraph.preconnected_iff_surjective_and_subsingleton_range Sum.inl).symm.trans
      ⟨fun hp => ⟨hp⟩, fun hc => hc.preconnected⟩
  exact Fintype.sum_equiv ((Equiv.subtypeSubtypeEquivSubtypeInter V C).trans
    (Equiv.subtypeEquivRight h)).symm _ _ (fun _ => rfl)

/-- The formal Dyson series of the fully externally connected diagram sector,
defined from its physical connected-diagram coefficients. -/
noncomputable def connectedSourceDysonSeries {K : ℕ}
    (ε : Mode → ℝ) (β : ℝ) (g : NumberConservingVertexLabel Mode r → ℂ)
    (labels : Fin (2 * K) → Common.LadderLabel Mode)
    (times : Fin (2 * K) → ℝ) : PowerSeries ℂ :=
  PowerSeries.mk (connectedSourceDysonCoefficient ε β g labels times)

open Classical in
/-- The integrated Dyson coefficient at a fixed external partition and
interaction order is the Koszul-signed Cauchy coefficient of the product
of connected Dyson diagram series. -/
theorem sum_fixedExternalPartitionDysonFiber_eq_signedCoeffConnectedSeries
    {K n : ℕ}
    (π : Finpartition (Finset.univ : Finset (Fin (2 * K))))
    (heven : ∀ B : π.parts, Even (B : Finset (Fin (2 * K))).card)
    (ε : Mode → ℝ) (β : ℝ) (hβ : 0 ≤ β)
    (g : NumberConservingVertexLabel Mode r → ℂ)
    (labels : Fin (2 * K) → Common.LadderLabel Mode)
    (times : Fin (2 * K) → ℝ) :
    (∑ d : VacuumFreeFixedWickDiagram Mode r K n labels,
      if d.1.1.vertexGraph.componentPartitionAlong Sum.inl = π then
        d.1.1.dysonAmplitude ε β g times else 0) =
      Finpartition.koszulSign ℂ π *
        PowerSeries.coeff n
          (∏ B : π.parts,
            connectedSourceDysonSeries ε β g
              (Finset.restrictEvenOrder labels (B : Finset (Fin (2 * K))) (heven B))
              (Finset.restrictEvenOrder times (B : Finset (Fin (2 * K))) (heven B))) := by
  classical
  rw [sum_fixedExternalPartitionDysonFiber_eq_sum_realizableSizes_signedProduct
    π heven ε β hβ g labels times, ← Finset.mul_sum, PowerSeries.coeff_prod]
  apply congrArg (fun z : ℂ => Finpartition.koszulSign ℂ π * z)
  rw [Finset.finsuppAntidiag, Finset.sum_map, ← Finset.sum_attach]
  refine Finset.sum_congr rfl fun size _ => Finset.prod_congr rfl fun B _ => ?_
  rw [connectedSourceDysonSeries, PowerSeries.coeff_mk]
  obtain ⟨v, hv⟩ := π.nonempty_of_mem_parts B.2
  letI : Nonempty (Fin (2 * B.1.halfCard (heven B))) :=
    ⟨(B.1.evenOrderIso (heven B)).symm ⟨v, hv⟩⟩
  exact sum_connectedDyson_eq_connectedCoefficient ε β g _ _

/-- A vacuum-free diagram with two external legs connects the pair, at any real `β`. -/
theorem vacuumFreeSourceDysonSeries_eq_connected_two
    (ε : Mode → ℝ) (β : ℝ) (g : NumberConservingVertexLabel Mode r → ℂ)
    (labels : Fin 2 → Common.LadderLabel Mode)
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
    simp only [d.1.1.vertexGraph.subsingleton_range_componentMk_finTwo_of_even_left_components
      d.1.1.externalSector_card_even, ↓reduceIte]

open Classical in
/-- The physical vacuum-free Dyson series is the finite Koszul-signed
external-partition sum of products of connected Dyson series in
`PowerSeries ℂ`. The equality preserves canonical source order and
the physical Dyson coefficients. -/
theorem vacuumFreeSourceDysonSeries_eq_sum_evenPartitionConnectedSeries
    {K : ℕ}
    (ε : Mode → ℝ) (β : ℝ) (hβ : 0 ≤ β)
    (g : NumberConservingVertexLabel Mode r → ℂ)
    (labels : Fin (2 * K) → Common.LadderLabel Mode)
    (times : Fin (2 * K) → ℝ) :
    vacuumFreeSourceDysonSeries ε β g labels times =
      ∑ π : Finpartition (Finset.univ : Finset (Fin (2 * K))),
        if heven : ∀ B : π.parts, Even (B : Finset (Fin (2 * K))).card then
          PowerSeries.C (Finpartition.koszulSign ℂ π) *
            ∏ B : π.parts,
              connectedSourceDysonSeries ε β g
                (Finset.restrictEvenOrder labels (B : Finset (Fin (2 * K))) (heven B))
                (Finset.restrictEvenOrder times (B : Finset (Fin (2 * K))) (heven B))
        else 0 := by
  classical
  apply PowerSeries.ext
  intro n
  rw [map_sum]
  calc
    _ = ∑ π : Finpartition (Finset.univ : Finset (Fin (2 * K))),
        ∑ d : VacuumFreeFixedWickDiagram Mode r K n labels,
          if d.1.1.vertexGraph.componentPartitionAlong Sum.inl = π then
            d.1.1.dysonAmplitude ε β g times else 0 := by
      rw [vacuumFreeSourceDysonSeries, PowerSeries.coeff_mk, vacuumFreeSourceDysonCoefficient,
        Finset.sum_comm]
      simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
      exact Finset.sum_congr (by ext d; simp) (fun _ _ => rfl)
    _ = _ := by
      refine Finset.sum_congr rfl fun π _ => ?_
      split_ifs with heven
      · rw [PowerSeries.coeff_C_mul,
          sum_fixedExternalPartitionDysonFiber_eq_signedCoeffConnectedSeries
            π heven ε β hβ g labels times]
      · obtain ⟨B, hodd⟩ := not_forall.mp heven
        rw [map_zero, fixedExternalPartitionDysonFiber_eq_zero_of_oddBlock
          π B hodd ε β g labels times]

end Fermionic
end SecondQuantization
