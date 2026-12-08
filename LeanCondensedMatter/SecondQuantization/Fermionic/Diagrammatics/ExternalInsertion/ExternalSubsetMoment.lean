import LeanCondensedMatter.Math.Combinatorics.SetPartition.Reindexing
import LeanCondensedMatter.Math.Combinatorics.Order.Finite
import LeanCondensedMatter.SecondQuantization.Fermionic.Diagrammatics.ExternalInsertion.ExternalSubsetCoefficient

import LeanCondensedMatter.SecondQuantization.Fermionic.Diagrammatics.ExternalInsertion.InteractionPictureVertexDyson
import LeanCondensedMatter.SecondQuantization.Common.Diagrammatics.ExternalInsertion.Core.Diagram
import LeanCondensedMatter.SecondQuantization.Fermionic.ImaginaryTime.MixedTimeOrdering

set_option linter.style.header false

/-!
# Fermionic external-subset moments and source cumulants

Vacuum-normalized subset moments, signed connected partition sums, source cumulants, and their grand-canonical counterparts.
-/

namespace SecondQuantization
namespace Fermionic

open Common
open scoped BigOperators

section

variable {E : ℕ}

/-- Fermionic source cumulants, recursively reconstructed from the complete
subset moment function using the canonical fermionic partition signs.
The empty connected contribution is zero. -/
noncomputable def externalSubsetSourceCumulantSeries
    (M : Finset (Fin (2 * E)) → PowerSeries ℂ) :
    Finset (Fin (2 * E)) → PowerSeries ℂ :=
  Finpartition.weightedCumulantFromMoment
    (fun _ π => PowerSeries.C (externalPartitionSourceSign π)) M

@[simp]
theorem externalSubsetSourceCumulantSeries_empty
    (M : Finset (Fin (2 * E)) → PowerSeries ℂ) :
    externalSubsetSourceCumulantSeries M ∅ = 0 := by
  exact Finpartition.weightedCumulantFromMoment_empty
    (fun _ π => PowerSeries.C (externalPartitionSourceSign π)) M

end

variable {Mode : Type*} [LinearOrder Mode] [Fintype Mode] {E : ℕ}

/-- Physical, vacuum-normalized moment assigned to an external subset.
For odd subsets the operator expectation vanishes by fermion parity; for the
empty subset the normalized moment is one. -/
noncomputable def externalSubsetMomentSeries
    (ε : Mode → ℝ) (β : ℝ) (g : QuarticVertexLabel Mode → ℂ)
    (labels : Fin (2 * E) → Common.FieldLabel Mode)
    (times : Fin (2 * E) → ℝ)
    (S : Finset (Fin (2 * E))) : PowerSeries ℂ := by
  classical
  if hEmpty : S = ∅ then exact 1
  else if heven : Even S.card then
    exact vacuumFreeExternalInsertionDysonSeries ε β g
      (Finset.restrictEvenOrder labels S heven)
      (Finset.restrictEvenOrder times S heven)
  else exact 0

private noncomputable abbrev externalSubsetPartitionEquiv
    (S : Finset (Fin (2 * E))) (heven : Even S.card) :=
  Finpartition.reindexUnivEquiv S (Finset.evenOrderIso S heven).toEquiv

private noncomputable abbrev externalSubsetPartsEquiv
    (S : Finset (Fin (2 * E))) (heven : Even S.card) :=
  Finpartition.reindexUnivPartsEquiv S (Finset.evenOrderIso S heven).toEquiv

open Classical in
/-- The canonical fermionic source sign is unchanged when the
canonically increasing local external slots of an even source subset
are relabelled by their actual ambient source positions. The
even-block condition removes any dependence on arbitrary block order. -/
private theorem externalSubsetPartitionEquiv_sourceSign
    (S : Finset (Fin (2 * E))) (heven : Even S.card)
    (π : Finpartition (Finset.univ : Finset (Fin (2 * (S.card / 2)))))
    (hEven : ∀ B : π.parts, Even (B : Finset (Fin (2 * (S.card / 2)))).card) :
    externalPartitionSourceSign π =
      externalPartitionSourceSign (externalSubsetPartitionEquiv S heven π) := by
  classical
  let σ := externalSubsetPartitionEquiv S heven π
  let e := Finset.evenOrderIso S heven
  let be : π.parts ≃ σ.parts := externalSubsetPartsEquiv S heven π
  let hc : Fintype.card π.parts = Fintype.card σ.parts := Fintype.card_congr be
  let orderπ : π.parts ≃ Fin (Fintype.card π.parts) := Fintype.equivFin _
  let orderσ : σ.parts ≃ Fin (Fintype.card σ.parts) :=
    (be.symm.trans orderπ).trans (finCongr hc)
  change externalPartitionOrderSign π orderπ =
    externalPartitionOrderSign σ (Fintype.equivFin _)
  rw [← externalPartitionOrderSign_eq_of_blockOrder σ
    ((Finpartition.reindexUniv_forall_part_card S (Finset.evenOrderIso S heven).toEquiv π Even).mp hEven)
    orderσ (Fintype.equivFin _)]
  exact congrArg (fun k : ℕ => (Common.Statistics.fermion.zetaInt : ℂ) ^ k)
    (Finpartition.reindexUniv_orderedBlockInversionCount S e π orderπ)

open Classical in
/-- The physical moment of any nonempty even external source subset has
an explicit signed connected-partition expansion on its *canonically
renumbered* external slots. Block signs and amplitudes use the
canonical increasing source-subset order. -/
theorem externalSubsetMomentSeries_eq_signedConnectedSum_localIndices
    (ε : Mode → ℝ) (β : ℝ) (hβ : 0 ≤ β)
    (g : QuarticVertexLabel Mode → ℂ)
    (labels : Fin (2 * E) → Common.FieldLabel Mode)
    (times : Fin (2 * E) → ℝ)
    (S : Finset (Fin (2 * E))) (hS : S ≠ ∅) (heven : Even S.card) :
    externalSubsetMomentSeries ε β g labels times S =
      ∑ π : Finpartition
          (Finset.univ : Finset (Fin (2 * (S.card / 2)))),
        if hevenBlocks : ∀ B : π.parts,
            Even (B : Finset (Fin (2 * (S.card / 2)))).card then
          PowerSeries.C (externalPartitionSourceSign π) *
            ∏ B : π.parts,
              connectedExternalInsertionDysonSeries ε β g
                (Finset.restrictEvenOrder
                  (Finset.restrictEvenOrder labels S heven)
                  (B : Finset (Fin (2 * (S.card / 2)))) (hevenBlocks B))
                (Finset.restrictEvenOrder
                  (Finset.restrictEvenOrder times S heven)
                  (B : Finset (Fin (2 * (S.card / 2)))) (hevenBlocks B))
        else 0 := by
  classical
  have hpositive : 0 < 2 * (S.card / 2) := by
    rw [Nat.two_mul_div_two_of_even heven]
    exact Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hS)
  simp only [externalSubsetMomentSeries, hS, heven, dite_eq_left]
  exact vacuumFreeExternalInsertionDysonSeries_eq_sum_evenPartitionConnectedSeries
    (anchor := (⟨0, hpositive⟩ : Fin (2 * (S.card / 2))))
    ε β hβ g (Finset.restrictEvenOrder labels S heven)
      (Finset.restrictEvenOrder times S heven)

/-- A connected-diagram contribution for each external subset. Odd and empty
subsets contribute zero. This is defined from the actual integrated diagrams,
not by a formal inversion of the moment function. -/
noncomputable def externalSubsetConnectedDiagramSeries
    (ε : Mode → ℝ) (β : ℝ) (g : QuarticVertexLabel Mode → ℂ)
    (labels : Fin (2 * E) → Common.FieldLabel Mode)
    (times : Fin (2 * E) → ℝ)
    (S : Finset (Fin (2 * E))) : PowerSeries ℂ := by
  classical
  if hEmpty : S = ∅ then exact 0
  else if heven : Even S.card then
    exact connectedExternalInsertionDysonSeries ε β g
      (Finset.restrictEvenOrder labels S heven)
      (Finset.restrictEvenOrder times S heven)
  else exact 0

/-- The connected series depends only on the ordered source indices, up to a cast of
the pair count. -/
private theorem connectedExternalInsertionDysonSeries_eq_of_index_cast
    {K L : ℕ} (hKL : K = L)
    (ε : Mode → ℝ) (β : ℝ) (g : QuarticVertexLabel Mode → ℂ)
    {ι : Type*} (labels : ι → Common.FieldLabel Mode) (times : ι → ℝ)
    (f : Fin (2 * K) → ι) (q : Fin (2 * L) → ι)
    (h : ∀ i, f i = q (Fin.cast (congrArg (2 * ·) hKL) i)) :
    connectedExternalInsertionDysonSeries ε β g (labels ∘ f) (times ∘ f) =
      connectedExternalInsertionDysonSeries ε β g (labels ∘ q) (times ∘ q) := by
  cases hKL
  have hf : f = q := funext (fun i => by simpa using h i)
  rw [hf]

/-- A nonempty even external subset can be evaluated using any increasing
enumeration of its slots. This is reindexing of fields and times, not
permutation invariance of Dyson integrals. -/
theorem externalSubsetConnectedDiagramSeries_eq_of_enumeration
    (ε : Mode → ℝ) (β : ℝ) (g : QuarticVertexLabel Mode → ℂ)
    (labels : Fin (2 * E) → Common.FieldLabel Mode) (times : Fin (2 * E) → ℝ)
    {S : Finset (Fin (2 * E))} {K : ℕ} (hc : S.card = 2 * K) (hK : 0 < K)
    (f : Fin (2 * K) → Fin (2 * E)) (hf : StrictMono f)
    (hm : ∀ i, f i ∈ S) :
    externalSubsetConnectedDiagramSeries ε β g labels times S =
      connectedExternalInsertionDysonSeries ε β g (labels ∘ f) (times ∘ f) := by
  classical
  have hS : S ≠ ∅ := by
    intro h
    have hz : S.card = 0 := by simp [h]
    omega
  have he : Even S.card := ⟨K, by omega⟩
  have hk : S.card / 2 = K := by omega
  have hf' := Finset.orderEmbOfFin_unique hc hm hf
  have horder : S.evenOrderIso he =
      (Fin.castOrderIso (congrArg (2 * ·) hk)).trans (S.orderIsoOfFin hc) :=
    Subsingleton.elim _ _
  simp only [externalSubsetConnectedDiagramSeries, dite_eq_right hS, dite_eq_left he]
  apply connectedExternalInsertionDysonSeries_eq_of_index_cast hk ε β g labels times
    (fun i => (S.evenOrderIso he i).1) f
  intro i
  rw [hf', horder]
  rfl

open Classical in
/-- The physical fully connected Dyson series of a locally numbered
external block agrees with the connected series of that block in the
original ambient source coordinates. This is a genuine equality of
external fields and times, not a permutation-invariance assumption
about individual Dyson integrals. -/
private theorem externalSubsetConnectedSeries_comp
    (ε : Mode → ℝ) (β : ℝ) (g : QuarticVertexLabel Mode → ℂ)
    (labels : Fin (2 * E) → Common.FieldLabel Mode)
    (times : Fin (2 * E) → ℝ)
    (S : Finset (Fin (2 * E))) (heven : Even S.card)
    (π : Finpartition (Finset.univ : Finset (Fin (2 * (S.card / 2)))))
    (hEven : ∀ B : π.parts, Even (B : Finset (Fin (2 * (S.card / 2)))).card)
    (B : π.parts) :
    connectedExternalInsertionDysonSeries ε β g
        (Finset.restrictEvenOrder
          (Finset.restrictEvenOrder labels S heven) B.1 (hEven B))
        (Finset.restrictEvenOrder
          (Finset.restrictEvenOrder times S heven) B.1 (hEven B)) =
      externalSubsetConnectedDiagramSeries ε β g labels times
        ((externalSubsetPartsEquiv S heven π B).1) := by
  classical
  let σ := externalSubsetPartitionEquiv S heven π
  let be := externalSubsetPartsEquiv S heven π
  let e := Finset.evenOrderIso S heven
  let T := (be B).1
  have hImage :
      T = B.1.map (S.orderEmbOfFin
        (Nat.two_mul_div_two_of_even heven).symm).toEmbedding := rfl
  have hcard : T.card = B.1.card :=
    Finpartition.reindexUnivPartsEquiv_card S e.toEquiv π B
  have hEvenT : Even T.card := hcard.symm ▸ hEven B
  have hNotEmpty : T ≠ ∅ := σ.ne_empty (be B).2
  change _ = externalSubsetConnectedDiagramSeries ε β g labels times T
  simp only [externalSubsetConnectedDiagramSeries, hNotEmpty, hEvenT, dite_eq_left]
  have hK : B.1.card / 2 = T.card / 2 := congrArg (· / 2) hcard.symm
  let localIndex (i : Fin (2 * (B.1.card / 2))) : Fin (2 * E) :=
    (e ((Finset.evenOrderIso B.1 (hEven B)) i).1).1
  let ambientIndex (i : Fin (2 * (T.card / 2))) : Fin (2 * E) :=
    (Finset.evenOrderIso T hEvenT i).1
  have horder (i : Fin (2 * (B.1.card / 2))) :
      localIndex i = ambientIndex (Fin.cast (congrArg (2 * ·) hK) i) :=
    Finset.evenOrderIso_comp_of_eq S heven B.1 (hEven B)
      T hEvenT hImage i
  change connectedExternalInsertionDysonSeries ε β g
      (fun i => labels (localIndex i)) (fun i => times (localIndex i)) =
    connectedExternalInsertionDysonSeries ε β g
      (fun i => labels (ambientIndex i)) (fun i => times (ambientIndex i))
  exact connectedExternalInsertionDysonSeries_eq_of_index_cast
    hK ε β g labels times localIndex ambientIndex horder

/-- The Koszul-signed external-partition moment transform of fully
connected physical Dyson diagram contributions. -/
noncomputable def externalSubsetSignedConnectedMomentSeries
    (ε : Mode → ℝ) (β : ℝ) (g : QuarticVertexLabel Mode → ℂ)
    (labels : Fin (2 * E) → Common.FieldLabel Mode)
    (times : Fin (2 * E) → ℝ)
    (S : Finset (Fin (2 * E))) : PowerSeries ℂ :=
  Finpartition.weightedMomentFromCumulant
    (fun _ π => PowerSeries.C (externalPartitionSourceSign π))
    (externalSubsetConnectedDiagramSeries ε β g labels times) S

open Classical in
/-- For every nonempty even external source subset, the physical
vacuum-free Dyson moment equals the Koszul-signed partition transform
of fully connected diagram series. -/
theorem externalSubsetMomentSeries_eq_signedConnected_nonempty_even
    (ε : Mode → ℝ) (β : ℝ) (hβ : 0 ≤ β)
    (g : QuarticVertexLabel Mode → ℂ)
    (labels : Fin (2 * E) → Common.FieldLabel Mode)
    (times : Fin (2 * E) → ℝ)
    (S : Finset (Fin (2 * E))) (hS : S ≠ ∅) (heven : Even S.card) :
    externalSubsetMomentSeries ε β g labels times S =
      externalSubsetSignedConnectedMomentSeries ε β g labels times S := by
  classical
  rw [externalSubsetMomentSeries_eq_signedConnectedSum_localIndices
    ε β hβ g labels times S hS heven]
  unfold externalSubsetSignedConnectedMomentSeries Finpartition.weightedMomentFromCumulant
  rw [← Equiv.sum_comp (externalSubsetPartitionEquiv S heven)]
  apply Finset.sum_congr rfl
  intro π _
  let σ := externalSubsetPartitionEquiv S heven π
  let be := externalSubsetPartsEquiv S heven π
  let κ := externalSubsetConnectedDiagramSeries ε β g labels times
  by_cases hEven : ∀ B : π.parts,
      Even (B : Finset (Fin (2 * (S.card / 2)))).card
  · let blockSeries (B : π.parts) : PowerSeries ℂ :=
      connectedExternalInsertionDysonSeries ε β g
        (Finset.restrictEvenOrder
          (Finset.restrictEvenOrder labels S heven) B.1 (hEven B))
        (Finset.restrictEvenOrder
          (Finset.restrictEvenOrder times S heven) B.1 (hEven B))
    simp only [dite_eq_left hEven]
    change PowerSeries.C (externalPartitionSourceSign π) * (∏ B : π.parts, blockSeries B) =
      PowerSeries.C (externalPartitionSourceSign σ) * Finpartition.partitionProduct κ σ
    rw [externalSubsetPartitionEquiv_sourceSign S heven π hEven]
    apply congrArg (fun z : PowerSeries ℂ => PowerSeries.C (externalPartitionSourceSign σ) * z)
    calc
      (∏ B : π.parts, blockSeries B) = ∏ B : π.parts, κ (be B).1 :=
        Finset.prod_congr rfl (fun B _ =>
          externalSubsetConnectedSeries_comp ε β g labels times S heven π hEven B)
      _ = ∏ T : σ.parts, κ T.1 := Equiv.prod_comp be (fun T : σ.parts => κ T.1)
      _ = _ := by
        rw [Finpartition.partitionProduct]
        exact Finset.prod_coe_sort σ.parts κ
  · have hOddBlocks : ¬ ∀ T : σ.parts, Even (T : Finset (Fin (2 * E))).card :=
      fun h => hEven ((Finpartition.reindexUniv_forall_part_card S (Finset.evenOrderIso S heven).toEquiv π Even).mpr h)
    obtain ⟨T, hOdd⟩ := not_forall.mp hOddBlocks
    have hNotEmpty : T.1 ≠ ∅ := σ.ne_empty T.2
    have hzero : κ T.1 = 0 := by
      change externalSubsetConnectedDiagramSeries ε β g labels times T.1 = 0
      unfold externalSubsetConnectedDiagramSeries
      rw [dite_eq_right hNotEmpty, dite_eq_right hOdd]
    have hprod : Finpartition.partitionProduct κ σ = 0 :=
      Finset.prod_eq_zero T.2 hzero
    simp only [dite_eq_right hEven]
    change (0 : PowerSeries ℂ) =
      PowerSeries.C (externalPartitionSourceSign σ) * Finpartition.partitionProduct κ σ
    rw [hprod, mul_zero]

@[simp]
theorem externalSubsetMomentSeries_empty
    (ε : Mode → ℝ) (β : ℝ) (g : QuarticVertexLabel Mode → ℂ)
    (labels : Fin (2 * E) → Common.FieldLabel Mode)
    (times : Fin (2 * E) → ℝ) :
    externalSubsetMomentSeries ε β g labels times ∅ = 1 := by
  simp [externalSubsetMomentSeries]

@[simp]
theorem externalSubsetConnectedDiagramSeries_empty
    (ε : Mode → ℝ) (β : ℝ) (g : QuarticVertexLabel Mode → ℂ)
    (labels : Fin (2 * E) → Common.FieldLabel Mode)
    (times : Fin (2 * E) → ℝ) :
    externalSubsetConnectedDiagramSeries ε β g labels times ∅ = 0 := by
  simp [externalSubsetConnectedDiagramSeries]

/-- The signed connected-diagram partition formula has the same
vacuum normalization as the physical subset Dyson moment: it is one at
the empty source set, without assigning an empty connected diagram. -/
@[simp]
theorem externalSubsetSignedConnectedMomentSeries_empty
    (ε : Mode → ℝ) (β : ℝ) (g : QuarticVertexLabel Mode → ℂ)
    (labels : Fin (2 * E) → Common.FieldLabel Mode)
    (times : Fin (2 * E) → ℝ) :
    externalSubsetSignedConnectedMomentSeries ε β g labels times ∅ = 1 := by
  unfold externalSubsetSignedConnectedMomentSeries
  rw [Finpartition.weightedMomentFromCumulant_empty]
  simp [externalPartitionSourceSign_top]

/-- Odd external subsets carry neither a normalized moment nor a connected
Wick-diagram contribution. -/
theorem externalSubsetSeries_eq_zero_of_odd
    (ε : Mode → ℝ) (β : ℝ) (g : QuarticVertexLabel Mode → ℂ)
    (labels : Fin (2 * E) → Common.FieldLabel Mode)
    (times : Fin (2 * E) → ℝ)
    (S : Finset (Fin (2 * E))) (hodd : ¬ Even S.card) :
    externalSubsetMomentSeries ε β g labels times S = 0 ∧
      externalSubsetConnectedDiagramSeries ε β g labels times S = 0 := by
  have hne : S ≠ ∅ := fun h => hodd (by simpa [h])
  simp [externalSubsetMomentSeries, externalSubsetConnectedDiagramSeries, hne, hodd]


/-- The signed connected-partition expression respects fermion parity:
an odd number of source insertions gives zero term by term. No hypothesis
identifying the diagrammatic moments with the partition expression is used. -/
theorem externalSubsetSignedConnectedMomentSeries_eq_zero_of_odd
    (ε : Mode → ℝ) (β : ℝ) (g : QuarticVertexLabel Mode → ℂ)
    (labels : Fin (2 * E) → Common.FieldLabel Mode)
    (times : Fin (2 * E) → ℝ)
    (S : Finset (Fin (2 * E))) (hodd : ¬ Even S.card) :
    externalSubsetSignedConnectedMomentSeries ε β g labels times S = 0 := by
  classical
  unfold externalSubsetSignedConnectedMomentSeries Finpartition.weightedMomentFromCumulant
  apply Finset.sum_eq_zero
  intro π _
  obtain ⟨B, hB, hBodd⟩ : ∃ B ∈ π.parts, ¬ Even B.card := by
    by_contra! h
    apply hodd
    rw [← π.sum_card_parts]
    exact Finset.even_sum (s := π.parts)
      (fun B : Finset (Fin (2 * E)) => B.card) h
  rw [Finpartition.partitionProduct,
    Finset.prod_eq_zero hB
      (externalSubsetSeries_eq_zero_of_odd ε β g labels times B hBodd).2,
    mul_zero]

/-- The physical signed partition identity for nonempty even external
subsets extends to all subsets by vacuum normalization for the empty
subset and fermion parity for odd subsets. -/
theorem externalSubsetMomentSeries_eq_signedConnected_of_nonempty_even
    (ε : Mode → ℝ) (β : ℝ) (g : QuarticVertexLabel Mode → ℂ)
    (labels : Fin (2 * E) → Common.FieldLabel Mode)
    (times : Fin (2 * E) → ℝ)
    (hEven : ∀ S : Finset (Fin (2 * E)), S ≠ ∅ → Even S.card →
      externalSubsetMomentSeries ε β g labels times S =
        externalSubsetSignedConnectedMomentSeries ε β g labels times S) :
    ∀ S : Finset (Fin (2 * E)),
      externalSubsetMomentSeries ε β g labels times S =
        externalSubsetSignedConnectedMomentSeries ε β g labels times S := by
  intro S
  rcases eq_or_ne S ∅ with rfl | hEmpty
  · simp
  rcases em (Even S.card) with hParity | hParity
  · exact hEven S hEmpty hParity
  · rw [(externalSubsetSeries_eq_zero_of_odd ε β g labels times S hParity).1,
      externalSubsetSignedConnectedMomentSeries_eq_zero_of_odd
        ε β g labels times S hParity]

/-- Every vacuum-normalized physical Dyson moment is the fermionic
Koszul-signed partition transform of fully connected diagram series.
Empty and odd subsets follow from normalization and fermion parity. -/
theorem externalSubsetMomentSeries_eq_signedConnected
    (ε : Mode → ℝ) (β : ℝ) (hβ : 0 ≤ β)
    (g : QuarticVertexLabel Mode → ℂ)
    (labels : Fin (2 * E) → Common.FieldLabel Mode)
    (times : Fin (2 * E) → ℝ) :
    ∀ S : Finset (Fin (2 * E)),
      externalSubsetMomentSeries ε β g labels times S =
        externalSubsetSignedConnectedMomentSeries ε β g labels times S :=
  externalSubsetMomentSeries_eq_signedConnected_of_nonempty_even ε β g labels times
    (externalSubsetMomentSeries_eq_signedConnected_nonempty_even ε β hβ g labels times)

/-- The *physical* signed external-source moment identity holds
unconditionally for two external fermion insertions. A nonempty even
subset of two slots has cardinality two, and every proper nonempty
subset is odd. The only surviving term is therefore the connected
top-partition term, which equals the vacuum-free Dyson series by the
actual two-insertion graph theorem. -/
theorem externalSubsetMomentSeries_eq_signedConnected_two
    (ε : Mode → ℝ) (β : ℝ) (g : QuarticVertexLabel Mode → ℂ)
    (labels : Fin 2 → Common.FieldLabel Mode)
    (times : Fin 2 → ℝ) :
    ∀ S : Finset (Fin 2),
      externalSubsetMomentSeries (E := 1) ε β g labels times S =
        externalSubsetSignedConnectedMomentSeries (E := 1) ε β g labels times S := by
  classical
  apply externalSubsetMomentSeries_eq_signedConnected_of_nonempty_even
    (E := 1) ε β g labels times
  intro S hEmpty hEven
  have hcard : S.card = 2 := by
    have hpos := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hEmpty)
    have hle : S.card ≤ 2 := by
      simpa using Finset.card_le_card (Finset.subset_univ S)
    obtain ⟨k, hk⟩ := hEven
    omega
  have hproper :
      ∀ B : Finset (Fin 2), B ⊂ S →
        externalSubsetConnectedDiagramSeries (E := 1) ε β g labels times B = 0 := by
    intro B hB
    have hlt := Finset.card_lt_card hB
    rcases (show B.card = 0 ∨ B.card = 1 by omega) with hzero | hone
    · simp [Finset.card_eq_zero.mp hzero, externalSubsetConnectedDiagramSeries]
    · exact (externalSubsetSeries_eq_zero_of_odd (E := 1)
        ε β g labels times B (by simp [hone])).2
  calc
    _ = externalSubsetConnectedDiagramSeries (E := 1) ε β g labels times S := by
      simp only [externalSubsetMomentSeries, externalSubsetConnectedDiagramSeries,
        hEmpty, hEven, dite_eq_left]
      have hK : S.card / 2 = 1 := by omega
      have htwo : ∀ (ls : Fin (2 * (S.card / 2)) → Common.FieldLabel Mode)
          (ts : Fin (2 * (S.card / 2)) → ℝ),
          vacuumFreeExternalInsertionDysonSeries ε β g ls ts =
            connectedExternalInsertionDysonSeries ε β g ls ts := by
        rw [hK]
        exact vacuumFreeExternalInsertionDysonSeries_eq_connected_two ε β g
      exact htwo _ _
    _ = _ :=
      (Finpartition.weightedMomentFromCumulant_eq_of_proper_zero
        (fun _ π => PowerSeries.C (externalPartitionSourceSign (E := 1) π))
        (externalSubsetConnectedDiagramSeries (E := 1) ε β g labels times)
        S hEmpty (by rw [externalPartitionSourceSign_top (E := 1) S, map_one]) hproper).symm

/-- The source cumulant of physical vacuum-normalized Dyson moments
equals the fully externally connected diagram series for any finite
number of external insertions.

The proof applies signed moment reconstruction and injectivity to the
physical Koszul-signed partition identity. Vacuum normalization alone
does not require all external insertions to be connected. -/
theorem externalSubsetSourceCumulantSeries_eq_connectedDiagramSeries
    (ε : Mode → ℝ) (β : ℝ) (hβ : 0 ≤ β)
    (g : QuarticVertexLabel Mode → ℂ)
    (labels : Fin (2 * E) → Common.FieldLabel Mode)
    (times : Fin (2 * E) → ℝ) :
    externalSubsetSourceCumulantSeries
        (externalSubsetMomentSeries ε β g labels times) =
      externalSubsetConnectedDiagramSeries ε β g labels times := by
  unfold externalSubsetSourceCumulantSeries
  exact Finpartition.weightedCumulantFromMoment_eq_of_moment_eq
    (fun _ π => PowerSeries.C (externalPartitionSourceSign π)) _ _
    (fun S => by simp [externalPartitionSourceSign_top]) (by simp)
    (externalSubsetMomentSeries_eq_signedConnected ε β hβ g labels times)


/-- For two external insertions, the source cumulant equals the
connected physical Dyson series without a sign restriction on β. -/
theorem externalSubsetSourceCumulantSeries_eq_connectedDiagramSeries_two
    (ε : Mode → ℝ) (β : ℝ) (g : QuarticVertexLabel Mode → ℂ)
    (labels : Fin 2 → Common.FieldLabel Mode)
    (times : Fin 2 → ℝ) :
    externalSubsetSourceCumulantSeries (E := 1)
        (externalSubsetMomentSeries (E := 1) ε β g labels times) =
      externalSubsetConnectedDiagramSeries (E := 1) ε β g labels times := by
  unfold externalSubsetSourceCumulantSeries
  exact Finpartition.weightedCumulantFromMoment_eq_of_moment_eq
    (fun _ π => PowerSeries.C (externalPartitionSourceSign (E := 1) π)) _ _
    (fun S => by rw [externalPartitionSourceSign_top (E := 1) S, map_one])
    (externalSubsetConnectedDiagramSeries_empty (E := 1) ε β g labels times)
    (externalSubsetMomentSeries_eq_signedConnected_two ε β g labels times)


/-- Vacuum-normalized source moment at physical dispersion ε and chemical potential μ.
The effective-dispersion diagram series is multiplied by exactly the product of
the physical external-field factors; empty and odd subsets retain their normalization. -/
noncomputable def grandCanonicalExternalSubsetMomentSeries
    (ε : Mode → ℝ) (β μ : ℝ) (g : QuarticVertexLabel Mode → ℂ)
    (labels : Fin (2 * E) → Common.FieldLabel Mode)
    (times : Fin (2 * E) → ℝ)
    (S : Finset (Fin (2 * E))) : PowerSeries ℂ :=
  (∏ i ∈ S, PowerSeries.C (externalFieldChemicalPotentialFactor μ (times i) (labels i))) *
    externalSubsetMomentSeries (fun k => ε k - μ) β g labels times S

/-- Fully connected physical-H diagrams at explicit chemical potential.
The external factors multiply the actual effective-dispersion connected diagram
sum, rather than defining connectivity through moment inversion. -/
noncomputable def grandCanonicalExternalSubsetConnectedDiagramSeries
    (ε : Mode → ℝ) (β μ : ℝ) (g : QuarticVertexLabel Mode → ℂ)
    (labels : Fin (2 * E) → Common.FieldLabel Mode)
    (times : Fin (2 * E) → ℝ)
    (S : Finset (Fin (2 * E))) : PowerSeries ℂ :=
  (∏ i ∈ S, PowerSeries.C (externalFieldChemicalPotentialFactor μ (times i) (labels i))) *
    externalSubsetConnectedDiagramSeries (fun k => ε k - μ) β g labels times S

/-- On the full nonempty external sector, the local numbering agrees with
the original numbering up to the cardinality cast. The grand-canonical
connected subset series is therefore the scalar-weighted connected series. -/
theorem grandCanonicalExternalSubsetConnectedDiagramSeries_univ
    (hE : 0 < E) (ε : Mode → ℝ) (β μ : ℝ)
    (g : QuarticVertexLabel Mode → ℂ)
    (labels : Fin (2 * E) → Common.FieldLabel Mode)
    (times : Fin (2 * E) → ℝ) :
    grandCanonicalExternalSubsetConnectedDiagramSeries ε β μ g labels times Finset.univ =
      PowerSeries.C (externalFieldFamilyChemicalPotentialFactor μ labels times) *
        connectedExternalInsertionDysonSeries (fun k => ε k - μ) β g labels times := by
  classical
  let S : Finset (Fin (2 * E)) := Finset.univ
  have hcard : S.card = 2 * E := by simp [S]
  have hK : S.card / 2 = E := by omega
  have hS : S ≠ ∅ := by
    intro h
    have hz : S.card = 0 := by simp [h]
    omega
  have heven : Even S.card := ⟨E, by omega⟩
  let e := Finset.evenOrderIso S heven
  let localIndex (p : Fin (2 * (S.card / 2))) : Fin (2 * E) := (e p).1
  have horder (p : Fin (2 * (S.card / 2))) :
      localIndex p = id (Fin.cast (congrArg (2 * ·) hK) p) :=
    Combinatorics.evenOrderIso_univ_apply heven (congrArg (2 * ·) hK) p
  unfold grandCanonicalExternalSubsetConnectedDiagramSeries
  change (∏ p : Fin (2 * E), PowerSeries.C
    (externalFieldChemicalPotentialFactor μ (times p) (labels p))) *
      externalSubsetConnectedDiagramSeries (fun k => ε k - μ) β g labels times S = _
  rw [← map_prod, ← externalFieldFamilyChemicalPotentialFactor]
  apply congrArg (fun z : PowerSeries ℂ =>
    PowerSeries.C (externalFieldFamilyChemicalPotentialFactor μ labels times) * z)
  simp only [externalSubsetConnectedDiagramSeries, dite_eq_right hS, dite_eq_left heven]
  change connectedExternalInsertionDysonSeries (fun k => ε k - μ) β g
      (fun p => labels (localIndex p)) (fun p => times (localIndex p)) =
    connectedExternalInsertionDysonSeries (fun k => ε k - μ) β g
      (fun p => labels (id p)) (fun p => times (id p))
  exact connectedExternalInsertionDysonSeries_eq_of_index_cast
    hK (fun k => ε k - μ) β g labels times localIndex id horder

omit [LinearOrder Mode] [Fintype Mode] in
/-- The finite subset product of external factors agrees with the product in
its canonical even-slot indexing. -/
private theorem externalSubsetChemicalPotentialFactor_eq_family
    (μ : ℝ) (labels : Fin (2 * E) → Common.FieldLabel Mode)
    (times : Fin (2 * E) → ℝ)
    (S : Finset (Fin (2 * E))) (heven : Even S.card) :
    (∏ i ∈ S, PowerSeries.C (externalFieldChemicalPotentialFactor μ (times i) (labels i))) =
      PowerSeries.C (externalFieldFamilyChemicalPotentialFactor μ
        (Finset.restrictEvenOrder labels S heven)
        (Finset.restrictEvenOrder times S heven)) := by
  unfold externalFieldFamilyChemicalPotentialFactor
  rw [map_prod]
  rw [← Finset.prod_coe_sort S
    (fun i => PowerSeries.C (externalFieldChemicalPotentialFactor μ (times i) (labels i)))]
  exact (Equiv.prod_comp (Finset.evenOrderIso S heven).toEquiv
    (fun i : S => PowerSeries.C
      (externalFieldChemicalPotentialFactor μ (times i.1) (labels i.1)))).symm

/-- For every nonempty even subset, the explicit-μ source moment recovers the
physical-H operator Dyson series upon multiplication by the normalized grand-canonical
vacuum series. This identifies the physical normalization independently of the
signed partition formula. -/
theorem grandCanonicalExternalSubsetMomentSeries_mul_normalizedPartition_eq_vertexDysonSeries
    (ε : Mode → ℝ) (β μ : ℝ) (hβ : 0 ≤ β)
    (g : QuarticVertexLabel Mode → ℂ)
    (labels : Fin (2 * E) → Common.FieldLabel Mode)
    (times : Fin (2 * E) → ℝ)
    (S : Finset (Fin (2 * E))) (hS : S ≠ ∅) (heven : Even S.card) :
    grandCanonicalExternalSubsetMomentSeries ε β μ g labels times S *
        PowerSeries.normalizeByConstantCoeff
          (Common.dysonTraceSeries (fermionEnergy (fun k => ε k - μ)) β
            (Common.fieldInteractionOn Finset.univ create annihilate Common.quarticLocalLeg g)) =
      externalInsertionVertexDysonSeries ε β μ g
        (Finset.restrictEvenOrder labels S heven)
        (Finset.restrictEvenOrder times S heven) := by
  unfold grandCanonicalExternalSubsetMomentSeries
  rw [externalSubsetChemicalPotentialFactor_eq_family μ labels times S heven]
  simp only [externalSubsetMomentSeries, hS, heven, dite_eq_left]
  exact (externalInsertionVertexDysonSeries_eq_shiftedVacuumFree_mul_normalizedDysonPartitionSeries
    ε β μ hβ g (Finset.restrictEvenOrder labels S heven)
      (Finset.restrictEvenOrder times S heven)).symm

/-- The signed physical moment identity at arbitrary real chemical potential.
Only the pre-existing nonnegative inverse-temperature hypothesis is needed. -/
theorem grandCanonicalExternalSubsetMomentSeries_eq_signedConnected
    (ε : Mode → ℝ) (β μ : ℝ) (hβ : 0 ≤ β)
    (g : QuarticVertexLabel Mode → ℂ)
    (labels : Fin (2 * E) → Common.FieldLabel Mode)
    (times : Fin (2 * E) → ℝ)
    (S : Finset (Fin (2 * E))) :
    grandCanonicalExternalSubsetMomentSeries ε β μ g labels times S =
      Finpartition.weightedMomentFromCumulant
        (fun _ π => PowerSeries.C (externalPartitionSourceSign π))
        (grandCanonicalExternalSubsetConnectedDiagramSeries ε β μ g labels times) S := by
  unfold grandCanonicalExternalSubsetMomentSeries grandCanonicalExternalSubsetConnectedDiagramSeries
  rw [Finpartition.weightedMomentFromCumulant_mul_elementWeights,
    externalSubsetMomentSeries_eq_signedConnected (fun k => ε k - μ) β hβ g labels times S]
  rfl

/-- Transport the effective-dispersion cumulant identity by external element weights. -/
private theorem grandCanonicalExternalSubsetSourceCumulantSeries_eq_connected_of_shifted
    (ε : Mode → ℝ) (β μ : ℝ) (g : QuarticVertexLabel Mode → ℂ)
    (labels : Fin (2 * E) → Common.FieldLabel Mode) (times : Fin (2 * E) → ℝ)
    (hshift : externalSubsetSourceCumulantSeries
        (externalSubsetMomentSeries (fun k => ε k - μ) β g labels times) =
      externalSubsetConnectedDiagramSeries (fun k => ε k - μ) β g labels times) :
    externalSubsetSourceCumulantSeries
        (grandCanonicalExternalSubsetMomentSeries ε β μ g labels times) =
      grandCanonicalExternalSubsetConnectedDiagramSeries ε β μ g labels times := by
  unfold grandCanonicalExternalSubsetMomentSeries grandCanonicalExternalSubsetConnectedDiagramSeries
  unfold externalSubsetSourceCumulantSeries at hshift ⊢
  rw [Finpartition.weightedCumulantFromMoment_mul_elementWeights _ _ _
    (fun S => by simp [externalPartitionSourceSign_top]) (by simp), hshift]

/-- Finite-mode fermionic arbitrary-external linked-cluster theorem at explicit μ:
the physical-H vacuum-normalized source cumulant equals the fully connected
grand-canonical diagram series. -/
theorem grandCanonicalExternalSubsetSourceCumulantSeries_eq_connectedDiagramSeries
    (ε : Mode → ℝ) (β μ : ℝ) (hβ : 0 ≤ β)
    (g : QuarticVertexLabel Mode → ℂ)
    (labels : Fin (2 * E) → Common.FieldLabel Mode)
    (times : Fin (2 * E) → ℝ) :
    externalSubsetSourceCumulantSeries
        (grandCanonicalExternalSubsetMomentSeries ε β μ g labels times) =
      grandCanonicalExternalSubsetConnectedDiagramSeries ε β μ g labels times :=
  grandCanonicalExternalSubsetSourceCumulantSeries_eq_connected_of_shifted
    ε β μ g labels times
    (externalSubsetSourceCumulantSeries_eq_connectedDiagramSeries (fun k => ε k - μ) β hβ g labels times)

/-- The direct two-external-insertion source-cumulant theorem retains its
stronger absence of a sign restriction on β at arbitrary chemical potential. -/
theorem grandCanonicalExternalSubsetSourceCumulantSeries_eq_connectedDiagramSeries_two
    (ε : Mode → ℝ) (β μ : ℝ) (g : QuarticVertexLabel Mode → ℂ)
    (labels : Fin 2 → Common.FieldLabel Mode)
    (times : Fin 2 → ℝ) :
    externalSubsetSourceCumulantSeries (E := 1)
        (grandCanonicalExternalSubsetMomentSeries (E := 1) ε β μ g labels times) =
      grandCanonicalExternalSubsetConnectedDiagramSeries (E := 1) ε β μ g labels times :=
  grandCanonicalExternalSubsetSourceCumulantSeries_eq_connected_of_shifted
    (E := 1) ε β μ g labels times
    (externalSubsetSourceCumulantSeries_eq_connectedDiagramSeries_two (fun k => ε k - μ) β g labels times)

/-! ## Two-external-leg physical endpoints -/

/-- The physical two-point coefficient is the two-external specialization of the vertex Dyson
coefficient at explicit chemical potential. -/
noncomputable def twoPointDysonCoefficient {n : ℕ}
    (ε : Mode → ℝ) (β μ : ℝ) (g : QuarticVertexLabel Mode → ℂ)
    (i j : Mode) (τ τ' : ℝ) : ℂ :=
  externalInsertionVertexDysonCoefficient (E := 1) ε β μ g
    (twoPointExternalLabels i j) (twoPointExternalTimes τ τ') n

/-- Physical two-point coefficients at arbitrary chemical potential. -/
theorem twoPointDysonCoefficient_eq_shiftedDispersion {n : ℕ}
    (ε : Mode → ℝ) (β μ : ℝ) (g : QuarticVertexLabel Mode → ℂ)
    (i j : Mode) (τ τ' : ℝ) :
    twoPointDysonCoefficient (n := n) ε β μ g i j τ τ' =
      twoPointChemicalPotentialFactor μ τ τ' *
        twoPointDysonCoefficient (n := n) (fun k => ε k - μ) β 0 g i j τ τ' := by
  unfold twoPointDysonCoefficient
  rw [externalInsertionVertexDysonCoefficient_eq_shiftedDispersion,
    externalFieldFamilyChemicalPotentialFactor_twoPoint]

/-- The connected two-point coefficient, including the physical external-field factor. -/
noncomputable def connectedTwoPointDysonCoefficient (ε : Mode → ℝ) (β μ : ℝ)
    (g : QuarticVertexLabel Mode → ℂ) (i j : Mode) (τ τ' : ℝ) (n : ℕ) : ℂ :=
  twoPointChemicalPotentialFactor μ τ τ' *
    connectedExternalInsertionDysonCoefficient (K := 1) (fun k => ε k - μ) β g
      (twoPointExternalLabels i j) (twoPointExternalTimes τ τ') n

/-- The physical unnormalized two-point series. -/
noncomputable def twoPointDysonSeries (ε : Mode → ℝ) (β μ : ℝ)
    (g : QuarticVertexLabel Mode → ℂ) (i j : Mode) (τ τ' : ℝ) : PowerSeries ℂ :=
  externalInsertionVertexDysonSeries (E := 1) ε β μ g
    (twoPointExternalLabels i j) (twoPointExternalTimes τ τ')

/-- The connected two-point series obtained from the general connected diagram sum. -/
noncomputable def connectedTwoPointDysonSeries (ε : Mode → ℝ) (β μ : ℝ)
    (g : QuarticVertexLabel Mode → ℂ) (i j : Mode) (τ τ' : ℝ) : PowerSeries ℂ :=
  PowerSeries.C (twoPointChemicalPotentialFactor μ τ τ') *
    connectedExternalInsertionDysonSeries (K := 1) (fun k => ε k - μ) β g
      (twoPointExternalLabels i j) (twoPointExternalTimes τ τ')

/-- The physical two-point series divided by the free-state-normalized vacuum series. -/
noncomputable def partitionFunctionNormalizedTwoPointDysonSeries (ε : Mode → ℝ) (β μ : ℝ)
    (g : QuarticVertexLabel Mode → ℂ) (i j : Mode) (τ τ' : ℝ) : PowerSeries ℂ :=
  twoPointDysonSeries ε β μ g i j τ τ' *
    (PowerSeries.normalizeByConstantCoeff
      (Common.dysonTraceSeries (fermionEnergy (fun k => ε k - μ)) β (Common.fieldInteractionOn Finset.univ create annihilate Common.quarticLocalLeg g)))⁻¹

/-- The full physical two-point series factors into the connected and vacuum series. -/
theorem twoPointDysonSeries_eq_connectedTwoPointDysonSeries_mul_normalizedDysonPartitionSeries
    (ε : Mode → ℝ) (β μ : ℝ) (hβ : 0 ≤ β)
    (g : QuarticVertexLabel Mode → ℂ) (i j : Mode) (τ τ' : ℝ) :
    twoPointDysonSeries ε β μ g i j τ τ' =
      connectedTwoPointDysonSeries ε β μ g i j τ τ' *
        PowerSeries.normalizeByConstantCoeff
          (Common.dysonTraceSeries (fermionEnergy (fun k => ε k - μ)) β (Common.fieldInteractionOn Finset.univ create annihilate Common.quarticLocalLeg g)) := by
  unfold twoPointDysonSeries connectedTwoPointDysonSeries
  rw [externalInsertionVertexDysonSeries_eq_shiftedVacuumFree_mul_normalizedDysonPartitionSeries
      ε β μ hβ, externalFieldFamilyChemicalPotentialFactor_twoPoint,
    vacuumFreeExternalInsertionDysonSeries_eq_connected_two]

/-- Coefficientwise two-point linked-cluster identity. -/
theorem twoPointDysonCoefficient_eq_sum_connectedTwoPointDysonCoefficient_mul_normalizedDysonPartitionCoeff
    (ε : Mode → ℝ) (β μ : ℝ) (hβ : 0 ≤ β)
    (g : QuarticVertexLabel Mode → ℂ) (i j : Mode) (τ τ' : ℝ) (n : ℕ) :
    twoPointDysonCoefficient (n := n) ε β μ g i j τ τ' =
      ∑ m ∈ Finset.range (n + 1),
        connectedTwoPointDysonCoefficient ε β μ g i j τ τ' m *
          PowerSeries.coeff (n - m)
            (PowerSeries.normalizeByConstantCoeff
              (Common.dysonTraceSeries (fermionEnergy (fun k => ε k - μ))
                β (Common.fieldInteractionOn Finset.univ create annihilate Common.quarticLocalLeg g))) := by
  have h := congrArg (PowerSeries.coeff n)
    (twoPointDysonSeries_eq_connectedTwoPointDysonSeries_mul_normalizedDysonPartitionSeries
      ε β μ hβ g i j τ τ')
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at h
  simpa only [twoPointDysonSeries, connectedTwoPointDysonSeries,
    externalInsertionVertexDysonSeries, connectedExternalInsertionDysonSeries,
    twoPointDysonCoefficient, connectedTwoPointDysonCoefficient,
    PowerSeries.coeff_C_mul, PowerSeries.coeff_mk] using h

/-- The finite-mode two-point linked-cluster theorem. -/
theorem partitionFunctionNormalizedTwoPointDysonSeries_eq_connectedTwoPointDysonSeries
    (ε : Mode → ℝ) (β μ : ℝ) (hβ : 0 ≤ β)
    (g : QuarticVertexLabel Mode → ℂ) (i j : Mode) (τ τ' : ℝ) :
    partitionFunctionNormalizedTwoPointDysonSeries ε β μ g i j τ τ' =
      connectedTwoPointDysonSeries ε β μ g i j τ τ' := by
  rw [partitionFunctionNormalizedTwoPointDysonSeries]
  refine Eq.symm ((PowerSeries.eq_mul_inv_iff_mul_eq ?_).2 (Eq.symm ?_))
  · rw [PowerSeries.constantCoeff_normalizeByConstantCoeff
      (Common.constantCoeff_dysonTraceSeries_ne_zero (fermionEnergy (fun k => ε k - μ)) β (Common.fieldInteractionOn Finset.univ create annihilate Common.quarticLocalLeg g))]
    exact one_ne_zero
  · exact twoPointDysonSeries_eq_connectedTwoPointDysonSeries_mul_normalizedDysonPartitionSeries
      ε β μ hβ g i j τ τ'

/-- The two-point connected series equals the full two-external source cumulant, for any β. -/
theorem connectedTwoPointDysonSeries_eq_grandCanonicalSourceCumulant
    (ε : Mode → ℝ) (β μ : ℝ) (g : QuarticVertexLabel Mode → ℂ)
    (i j : Mode) (τ τ' : ℝ) :
    connectedTwoPointDysonSeries ε β μ g i j τ τ' =
      externalSubsetSourceCumulantSeries (E := 1)
        (grandCanonicalExternalSubsetMomentSeries (E := 1) ε β μ g
          (twoPointExternalLabels i j) (twoPointExternalTimes τ τ')) Finset.univ := by
  rw [grandCanonicalExternalSubsetSourceCumulantSeries_eq_connectedDiagramSeries_two,
    connectedTwoPointDysonSeries,
    grandCanonicalExternalSubsetConnectedDiagramSeries_univ (by decide : 0 < 1),
    externalFieldFamilyChemicalPotentialFactor_twoPoint]

/-- Select proper 1PI diagrams directly using the two-external-leg specialization. The amplitude is the general external-insertion amplitude, not an amputated
self-energy. -/
noncomputable def oneParticleIrreducibleTwoPointDysonCoefficient (ε : Mode → ℝ) (β : ℝ)
    (g : QuarticVertexLabel Mode → ℂ) (i j : Mode) (τ τ' : ℝ) (n : ℕ) : ℂ := by
  classical
  exact ∑ d : FixedExternalInsertionWickDiagram Mode 1 n (twoPointExternalLabels i j),
    if ExternalInsertionDiagram.IsOneParticleIrreducible d.1 then
      d.1.dysonAmplitude ε β g (twoPointExternalTimes τ τ') else 0

/-- The unamputated 1PI two-point series. -/
noncomputable def oneParticleIrreducibleTwoPointDysonSeries (ε : Mode → ℝ) (β : ℝ)
    (g : QuarticVertexLabel Mode → ℂ) (i j : Mode) (τ τ' : ℝ) : PowerSeries ℂ :=
  PowerSeries.mk (oneParticleIrreducibleTwoPointDysonCoefficient ε β g i j τ τ')

end Fermionic
end SecondQuantization
