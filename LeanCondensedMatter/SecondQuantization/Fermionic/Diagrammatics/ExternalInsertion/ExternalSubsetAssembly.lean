import LeanCondensedMatter.Math.Combinatorics.PerfectPairing.Core
import LeanCondensedMatter.Math.Combinatorics.Order.Finite
import LeanCondensedMatter.SecondQuantization.Common.Diagrammatics.ExternalInsertion.Components.ConnectedAssembly
import LeanCondensedMatter.SecondQuantization.Common.Diagrammatics.ExternalInsertion.Components.BlockConnectivity
import LeanCondensedMatter.SecondQuantization.Fermionic.Diagrammatics.ExternalInsertion.ComponentSign
import LeanCondensedMatter.SecondQuantization.Fermionic.Diagrammatics.ExternalInsertion.InteractionPictureVertexDyson
import LeanCondensedMatter.SecondQuantization.Fermionic.Diagrammatics.ExternalInsertion.ComponentIntegral
import Mathlib.Data.Fintype.EquivFin
import LeanCondensedMatter.SecondQuantization.Common.Diagrammatics.ExternalInsertion.Components.ComponentRestriction

set_option linter.style.header false

/-!
# Full-order external-subset component sums

Identify the canonical increasing order of external field subsets with the
source labels and times of connected components. Factor the full order sum
and cancel the owner multiplicity against local interaction factorials.
-/

namespace SecondQuantization
namespace Fermionic

open Common
open scoped BigOperators

variable {Mode : Type*} [LinearOrder Mode] [Fintype Mode] {E : ℕ}

-- Compare ordinary fields after identifying the finite indices, before standardization.
private theorem sum_orderedDysonAmplitude_slotCongr_eq {p q n : ℕ}
    {S T : Finset (Fin n)}
    (d₁ : ExternalInsertionDiagram (Common.FieldLabel Mode) (QuarticVertexLabel Mode) p n S)
    (d₂ : ExternalInsertionDiagram (Common.FieldLabel Mode) (QuarticVertexLabel Mode) q n T)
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
    (∑ order, ExternalInsertionWickDiagram.orderedDysonAmplitude
      (d₁.slotCongr (Combinatorics.standardSlotEquiv S)) ε β g t₁ order) =
      ∑ order, ExternalInsertionWickDiagram.orderedDysonAmplitude
        (d₂.slotCongr (Combinatorics.standardSlotEquiv T)) ε β g t₂ order := by
  have hcards : 2 * S.card + p = 2 * T.card + q := by rw [hp, hST]
  rw [← Combinatorics.Pairing.cast_eq_transport hcards d₁.pairing] at hpair
  subst q
  subst T
  have hd : d₁ = d₂ :=
    ExternalInsertionDiagram.ext (funext he) (funext hv) hpair
  rw [hd, show t₁ = t₂ from funext ht]

/-- The full global order sum factors into local full-order sums and the external Koszul sign. -/
theorem ExternalInsertion.assembleConnectedBlocks_orderedSum_eq_subsetTimes
    {n : ℕ} (π : Finpartition (Finset.univ : Finset (Fin (2 * E))))
    (heven : ∀ B : π.parts, Even (B : Finset (Fin (2 * E))).card)
    {size : π.parts → ℕ} (σ : Combinatorics.FamilySlotShuffleTo size n)
    (F : ∀ B : π.parts,
      ExternalInsertionDiagram (Common.FieldLabel Mode) (QuarticVertexLabel Mode)
        ((B : Finset (Fin (2 * E))).card / 2) n
        ((ExternalInsertion.interactionBlock σ) (Finset.univ : Finset (Fin n)) B))
    (hconnected : ∀ B, (F B).vertexGraph.Preconnected)
    (ε : Mode → ℝ) (β : ℝ) (g : QuarticVertexLabel Mode → ℂ)
    (externalTime : Fin (2 * E) → ℝ) :
    let d : ExternalInsertionWickDiagram Mode E n :=
      (ExternalInsertion.assembleDiagram π heven σ) (Finset.univ : Finset (Fin n)) F
    (∑ order, d.orderedDysonAmplitude ε β g externalTime order) =
      externalPartitionSourceSign π *
        ∏ B : π.parts,
          ∑ order, ExternalInsertionWickDiagram.orderedDysonAmplitude
            ((F B).slotCongr (Combinatorics.standardSlotEquiv
              ((ExternalInsertion.interactionBlock σ) (Finset.univ : Finset (Fin n)) B)))
            ε β g (Finset.restrictEvenOrder externalTime
              (B : Finset (Fin (2 * E))) (heven B)) order := by
  classical
  let S : Finset (Fin n) := Finset.univ
  let d : ExternalInsertionWickDiagram Mode E n := (ExternalInsertion.assembleDiagram π heven σ) S F
  have hfull := ExternalInsertion.componentPartition_assembleDiagram π heven σ S F hconnected
  have hVac := ExternalInsertion.hasNoVacuumComponent_of_partition_eq π heven σ S d.vertexGraph hfull
  have hpart := ExternalInsertion.externalComponentPartition_eq π heven σ S d.vertexGraph hfull
  let reindex : d.vertexGraph.componentPartition.parts ≃ π.parts :=
    (vacuumFreeComponentsEquivExternalBlocks d.vertexGraph hVac).trans
      (Equiv.subtypeEquivRight (fun _ => by rw [hpart]))
  have hblock (C : d.vertexGraph.componentPartition.parts) :
      (reindex C : Finset (Fin (2 * E))) =
        (C.1 : Finset (ExternalInsertionVertex E S)).toLeft :=
    vacuumFreeComponentsEquivExternalBlocks_apply d.vertexGraph hVac C
  have hlocal (B : π.parts) :
      (∑ order, ExternalInsertionWickDiagram.orderedDysonAmplitude
          (d.componentOrderedDiagram (reindex.symm B)) ε β g
          (d.componentExternalTime externalTime (reindex.symm B)) order) =
        ∑ order, ExternalInsertionWickDiagram.orderedDysonAmplitude
          ((F B).slotCongr (Combinatorics.standardSlotEquiv
            ((ExternalInsertion.interactionBlock σ) S B)))
          ε β g (fun i => externalTime ((ExternalInsertion.sourceEquiv π heven).symm ⟨B, i⟩)) order := by
    let C := reindex.symm B
    have hB : C.1.toLeft = B.1 := by
      change (reindex.symm B).1.toLeft = B.1
      rw [← hblock, Equiv.apply_symm_apply]
    have hsector : interactionSector C.1 = (ExternalInsertion.interactionBlock σ) S B :=
      (ExternalInsertion.componentInteractionSector_eq π heven σ) S d hfull C B hB
    have hcount : d.externalPairCount C = B.1.card / 2 :=
      congrArg (fun t : Finset (Fin (2 * E)) => t.card / 2) hB
    refine sum_orderedDysonAmplitude_slotCongr_eq
      (d.restrictComponent C) (F B)
      (d.componentExternalTime externalTime C)
      (fun i => externalTime ((ExternalInsertion.sourceEquiv π heven).symm ⟨B, i⟩))
      ε β g hcount hsector ?_ ?_ ?_ ?_
    · intro i
      exact (ExternalInsertion.componentExternalFamily_eq π heven S d C B hB d.externalLabel i).trans
        (ExternalInsertion.assembleDiagram_externalLabel π heven σ S F B i)
    · intro v
      exact ExternalInsertion.assembleDiagram_vertexLabel π heven σ S F B v
    · refine ExternalInsertion.restrictComponent_pairing_transport_eq π heven σ S d hfull C B hB
        (F B).pairing (by rw [hsector, hcount]) ?_
      intro i
      simp only [d, ExternalInsertion.assembleDiagram_pairing]
      rw [Combinatorics.PairingOn.sigmaCongrRight_transport_partner]
    · intro i
      exact ExternalInsertion.componentExternalFamily_eq π heven S d C B hB externalTime i
  let blockOrder := Fintype.equivFin d.vertexGraph.componentPartition.parts
  change (∑ order, d.orderedDysonAmplitude ε β g externalTime order) = _
  rw [d.sum_orderedDysonAmplitude_eq_mul_prod_componentIntegrals
    ε β g externalTime blockOrder,
    ← externalPartitionSourceSign_eq_componentExternalOrderSign_of_vacuumFree d hVac blockOrder,
    hpart]
  apply congrArg (fun z : ℂ => externalPartitionSourceSign π * z)
  exact (Equiv.prod_comp reindex.symm
    (fun C : d.vertexGraph.componentPartition.parts =>
      ∑ order, ExternalInsertionWickDiagram.orderedDysonAmplitude
        (d.componentOrderedDiagram C) ε β g
        (d.componentExternalTime externalTime C) order)).symm.trans
    (Finset.prod_congr rfl (fun B _ => hlocal B))

open Classical in
/-- Sum over the connected families of a given size. The count of owner
assignments cancels the product of local factorials. -/
theorem ExternalInsertion.sum_componentFamiliesOrderedDyson_eq_factorial_mul_signedProduct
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
        ∑ F : ExternalInsertion.ConnectedBlockFamily (ExternalLabel := Common.FieldLabel Mode)
          (InternalLabel := QuarticVertexLabel Mode) π τ,
        ∏ B : π.parts,
          if (F B).1.externalLabel = Finset.restrictEvenOrder labels B.1 (heven B) then
            ∑ order, ExternalInsertionWickDiagram.orderedDysonAmplitude
              ((F B).1.slotCongr (Combinatorics.standardSlotEquiv
                ((ExternalInsertion.interactionBlock τ)
                  (Finset.univ : Finset (Fin n)) B))) ε β g
              (Finset.restrictEvenOrder times B.1 (heven B)) order
          else 0) =
      (n.factorial : ℂ) * (externalPartitionSourceSign π *
        ∏ B : π.parts,
          ∑ d : {d : ExternalInsertionWickDiagram Mode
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
  let W (B : π.parts) : ℂ :=
    ∑ d : {d : ExternalInsertionWickDiagram Mode
        ((B : Finset (Fin (2 * E))).card / 2) (size B) //
        d.vertexGraph.Preconnected},
      if d.1.externalLabel = Finset.restrictEvenOrder labels B.1 (heven B)
      then d.1.dysonAmplitude ε β g (Finset.restrictEvenOrder times B.1 (heven B))
      else 0
  have hlocal (τ : Combinatorics.FamilySlotShuffleTo size n) :
      (externalPartitionSourceSign π *
        ∑ F : ExternalInsertion.ConnectedBlockFamily (ExternalLabel := Common.FieldLabel Mode)
          (InternalLabel := QuarticVertexLabel Mode) π τ,
        ∏ B : π.parts,
          if (F B).1.externalLabel = Finset.restrictEvenOrder labels B.1 (heven B) then
            ∑ order, ExternalInsertionWickDiagram.orderedDysonAmplitude
              ((F B).1.slotCongr (Combinatorics.standardSlotEquiv
                ((ExternalInsertion.interactionBlock τ) S B))) ε β g
              (Finset.restrictEvenOrder times B.1 (heven B)) order
          else 0) =
        externalPartitionSourceSign π *
          ∏ B : π.parts, ((size B).factorial : ℂ) * W B := by
    apply congrArg (fun z : ℂ => externalPartitionSourceSign π * z)
    let weight (B : π.parts)
        (d : {d : ExternalInsertionDiagram
          (Common.FieldLabel Mode) (QuarticVertexLabel Mode)
          (B.1.card / 2) n ((ExternalInsertion.interactionBlock τ) S B) //
          d.vertexGraph.Preconnected}) : ℂ :=
      if d.1.externalLabel = Finset.restrictEvenOrder labels B.1 (heven B) then
        ∑ order, ExternalInsertionWickDiagram.orderedDysonAmplitude
          (d.1.slotCongr (Combinatorics.standardSlotEquiv ((ExternalInsertion.interactionBlock τ) S B)))
          ε β g (Finset.restrictEvenOrder times B.1 (heven B)) order
      else 0
    refine (Fintype.prod_sum weight).symm.trans ?_
    apply Finset.prod_congr rfl
    intro B _
    let φ := ExternalInsertionDiagram.preconnectedSlotCongrEquiv
      (E := B.1.card / 2) (ExternalLabel := Common.FieldLabel Mode)
      (InternalLabel := QuarticVertexLabel Mode)
      (Combinatorics.standardSlotEquiv ((ExternalInsertion.interactionBlock τ) S B))
    calc
      _ = ∑ d : {d : ExternalInsertionWickDiagram Mode
          (B.1.card / 2) ((ExternalInsertion.interactionBlock τ) S B).card // d.vertexGraph.Preconnected},
          if d.1.externalLabel = Finset.restrictEvenOrder labels B.1 (heven B) then
            ∑ order, d.1.orderedDysonAmplitude ε β g
              (Finset.restrictEvenOrder times B.1 (heven B)) order
          else 0 := Fintype.sum_equiv φ _ _ (fun _ => rfl)
      _ = _ := by
        have hsize : ((ExternalInsertion.interactionBlock τ) S B).card = size B := by
          have h := τ.card_ownerFiber B
          rw [Fintype.card_subtype] at h
          exact h
        rw [hsize]
        exact sum_orderedDysonAmplitude_eq_factorial_mul_of_slotCongr
          (fun d : {d : ExternalInsertionWickDiagram Mode (B.1.card / 2) (size B) //
            d.vertexGraph.Preconnected} => d.1)
          (fun e => ExternalInsertionDiagram.preconnectedSlotCongrEquiv e)
          (fun _ _ => rfl) ε β hβ g
          (Finset.restrictEvenOrder labels B.1 (heven B))
          (Finset.restrictEvenOrder times B.1 (heven B))
  have hcard : Fintype.card (Combinatorics.FamilySlotShuffleTo size n) *
      ∏ B : π.parts, (size B).factorial = n.factorial := by
    have h := Fintype.card_congr
      (Combinatorics.familyOrderDecompositionEquivOfSize (total := n)
        (fun B : π.parts => Fin (size B)) size (fun _ => Fintype.card_fin _)
        σ.slotEquiv.symm)
    simp only [Combinatorics.FamilyOrdersOf, Fintype.card_prod, Fintype.card_pi,
      Fintype.card_perm, Fintype.card_fin] at h
    exact (mul_comm _ _).trans h.symm
  calc
    _ = ∑ _τ : Combinatorics.FamilySlotShuffleTo size n,
          externalPartitionSourceSign π *
            ∏ B : π.parts, ((size B).factorial : ℂ) * W B :=
      Finset.sum_congr rfl (fun τ _ => hlocal τ)
    _ = _ := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Finset.prod_mul_distrib]
      have hc : (Fintype.card (Combinatorics.FamilySlotShuffleTo size n) : ℂ) *
          ∏ B : π.parts, ((size B).factorial : ℂ) = (n.factorial : ℂ) := by
        exact_mod_cast hcard
      change _ = (n.factorial : ℂ) * (externalPartitionSourceSign π * ∏ B, W B)
      rw [← hc]
      ring

end Fermionic
end SecondQuantization
