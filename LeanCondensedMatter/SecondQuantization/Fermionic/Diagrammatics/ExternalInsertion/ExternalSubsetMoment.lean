import LeanCondensedMatter.SecondQuantization.Fermionic.Diagrammatics.ExternalInsertion.ExternalSubsetCoefficient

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
    (labels : Fin (2 * E) → ExternalFieldLabel Mode)
    (times : Fin (2 * E) → ℝ)
    (S : Finset (Fin (2 * E))) : PowerSeries ℂ := by
  classical
  if hEmpty : S = ∅ then exact 1
  else if heven : Even S.card then
    exact vacuumFreeExternalInsertionDysonSeries ε β g
      (evenExternalSubsetLabels labels S heven)
      (evenExternalSubsetTimes times S heven)
  else exact 0

/-- Transport a partition of the canonically renumbered external slots
back to its actual finite ambient source subset. The construction
preserves whole blocks rather than merely their cardinalities. -/
private noncomputable def externalSubsetReindexPartition
    (S : Finset (Fin (2 * E))) (heven : Even S.card)
    (π : Finpartition (Finset.univ : Finset (Fin (2 * (S.card / 2))))) :
    Finpartition S := by
  classical
  let e := evenExternalSubsetOrderIso S heven
  let emb : Fin (2 * (S.card / 2)) ↪ Fin (2 * E) :=
    ⟨fun i => (e i).1, fun i j hij => e.injective (Subtype.ext hij)⟩
  let part : Finset (Fin (2 * (S.card / 2))) → Finset (Fin (2 * E)) :=
    fun B => B.map emb
  refine Finpartition.ofExistsUnique (π.parts.image part) ?_ ?_ ?_
  · intro T hT
    obtain ⟨B, _, rfl⟩ := Finset.mem_image.mp hT
    intro x hx
    obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp hx
    exact (e i).2
  · intro x hx
    let i := e.symm ⟨x, hx⟩
    have hi : (e i).1 = x := by simp [i]
    obtain ⟨B, hB, hiB⟩ := π.exists_mem (Finset.mem_univ i)
    refine ⟨part B, ⟨Finset.mem_image.mpr ⟨B, hB, rfl⟩, ?_⟩, ?_⟩
    · exact Finset.mem_map.mpr ⟨i, hiB, hi⟩
    intro T ⟨hT, hxT⟩
    obtain ⟨C, hC, hCT⟩ := Finset.mem_image.mp hT
    have hiC : i ∈ C := by
      rw [← hCT] at hxT
      obtain ⟨j, hjC, hjx⟩ := Finset.mem_map.mp hxT
      have hji : j = i :=
        e.injective (Subtype.ext (hjx.trans hi.symm))
      simpa [hji] using hjC
    calc
      T = part C := hCT.symm
      _ = part B := congrArg part (π.eq_of_mem_parts hC hB hiC hiB)
  · intro hEmpty
    obtain ⟨B, hB, hBEmpty⟩ := Finset.mem_image.mp hEmpty
    obtain ⟨i, hiB⟩ := π.nonempty_of_mem_parts hB
    have hi : (e i).1 ∈ part B := Finset.mem_map.mpr ⟨i, hiB, rfl⟩
    rw [hBEmpty] at hi
    simpa using hi

/-- Pull a partition of the actual source subset back to canonical
local source-slot coordinates using the same increasing order isomorphism. -/
private noncomputable def externalSubsetLocalPartition
    (S : Finset (Fin (2 * E))) (heven : Even S.card)
    (σ : Finpartition S) :
    Finpartition (Finset.univ : Finset (Fin (2 * (S.card / 2)))) := by
  classical
  let e := evenExternalSubsetOrderIso S heven
  let preimage : Finset (Fin (2 * E)) → Finset (Fin (2 * (S.card / 2))) :=
    fun T => Finset.univ.filter (fun i => (e i).1 ∈ T)
  refine Finpartition.ofExistsUnique (σ.parts.image preimage) ?_ ?_ ?_
  · intro T _ i _
    exact Finset.mem_univ i
  · intro i _
    obtain ⟨T, hT, hiT⟩ := σ.exists_mem (e i).2
    refine ⟨preimage T, ⟨Finset.mem_image.mpr ⟨T, hT, rfl⟩, ?_⟩, ?_⟩
    · simp [preimage, hiT]
    intro U ⟨hU, hiU⟩
    obtain ⟨V, hV, hVU⟩ := Finset.mem_image.mp hU
    have hiV : (e i).1 ∈ V := by
      rw [← hVU] at hiU
      exact (Finset.mem_filter.mp hiU).2
    calc
      U = preimage V := hVU.symm
      _ = preimage T := congrArg preimage (σ.eq_of_mem_parts hV hT hiV hiT)
  · intro hEmpty
    obtain ⟨T, hT, hTEmpty⟩ := Finset.mem_image.mp hEmpty
    obtain ⟨x, hxT⟩ := σ.nonempty_of_mem_parts hT
    have hxS : x ∈ S := σ.le hT hxT
    let i := e.symm ⟨x, hxS⟩
    have hiT : i ∈ preimage T := by simp [preimage, i, hxT]
    rw [hTEmpty] at hiT
    simpa using hiT

/-- Reindexing external-source partitions along the canonical increasing
order isomorphism is a genuine equivalence, not a mere relabeling of
the number of blocks. Its two directions preserve all source supports. -/
private noncomputable def externalSubsetPartitionEquiv
    (S : Finset (Fin (2 * E))) (heven : Even S.card) :
    Finpartition (Finset.univ : Finset (Fin (2 * (S.card / 2)))) ≃
      Finpartition S := by
  classical
  let e := evenExternalSubsetOrderIso S heven
  let emb : Fin (2 * (S.card / 2)) ↪ Fin (2 * E) :=
    ⟨fun i => (e i).1, fun i j hij => e.injective (Subtype.ext hij)⟩
  let f : Finset (Fin (2 * (S.card / 2))) → Finset (Fin (2 * E)) :=
    fun B => B.map emb
  let g : Finset (Fin (2 * E)) → Finset (Fin (2 * (S.card / 2))) :=
    fun T => Finset.univ.filter (fun i => (e i).1 ∈ T)
  have hgf (B : Finset (Fin (2 * (S.card / 2)))) :
      g (f B) = B := by
    ext i
    constructor
    · intro hi
      obtain ⟨j, hj, hji⟩ := Finset.mem_map.mp (Finset.mem_filter.mp hi).2
      have h : j = i := emb.injective hji
      simpa [h] using hj
    · intro hi
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, Finset.mem_map.mpr ⟨i, hi, rfl⟩⟩
  have hfg (T : Finset (Fin (2 * E))) (hT : T ⊆ S) :
      f (g T) = T := by
    ext x
    constructor
    · intro hx
      obtain ⟨i, hi, hix⟩ := Finset.mem_map.mp hx
      have hmem : (e i).1 ∈ T := (Finset.mem_filter.mp hi).2
      exact hix ▸ hmem
    · intro hx
      let i := e.symm ⟨x, hT hx⟩
      apply Finset.mem_map.mpr
      refine ⟨i, ?_, ?_⟩
      · simp [g, i, hx]
      · change (e (e.symm ⟨x, hT hx⟩)).1 = x
        simp
  refine
    { toFun := externalSubsetReindexPartition S heven
      invFun := externalSubsetLocalPartition S heven
      left_inv := ?_
      right_inv := ?_ }
  · intro π
    apply Finpartition.ext
    change (π.parts.image f).image g = π.parts
    ext B
    constructor
    · intro hB
      obtain ⟨T, hT, hTB⟩ := Finset.mem_image.mp hB
      obtain ⟨C, hC, hCT⟩ := Finset.mem_image.mp hT
      have hBC : B = C := by
        calc
          B = g T := hTB.symm
          _ = g (f C) := congrArg g hCT.symm
          _ = C := hgf C
      simpa [hBC] using hC
    · intro hB
      exact Finset.mem_image.mpr
        ⟨f B, Finset.mem_image.mpr ⟨B, hB, rfl⟩, hgf B⟩
  · intro σ
    apply Finpartition.ext
    change (σ.parts.image g).image f = σ.parts
    ext T
    constructor
    · intro hT
      obtain ⟨B, hB, hBT⟩ := Finset.mem_image.mp hT
      obtain ⟨C, hC, hCB⟩ := Finset.mem_image.mp hB
      have hTC : T = C := by
        calc
          T = f B := hBT.symm
          _ = f (g C) := congrArg f hCB.symm
          _ = C := hfg C (σ.le hC)
      simpa [hTC] using hC
    · intro hT
      exact Finset.mem_image.mpr
        ⟨g T, Finset.mem_image.mpr ⟨T, hT, rfl⟩, hfg T (σ.le hT)⟩

/-- Corresponding blocks under the source-subset partition
equivalence. It is the restriction of the partition equivalence to
the actual finite block families, so finite products reindex
without introducing a block multiplicity. -/
private noncomputable def externalSubsetPartsEquiv
    (S : Finset (Fin (2 * E))) (heven : Even S.card)
    (π : Finpartition (Finset.univ : Finset (Fin (2 * (S.card / 2))))) :
    π.parts ≃ (externalSubsetPartitionEquiv S heven π).parts := by
  classical
  let e := evenExternalSubsetOrderIso S heven
  let emb : Fin (2 * (S.card / 2)) ↪ Fin (2 * E) :=
    ⟨fun i => (e i).1, fun i j hij => e.injective (Subtype.ext hij)⟩
  let σ := externalSubsetPartitionEquiv S heven π
  have hparts : σ.parts =
      π.parts.image (fun B => B.map emb) := rfl
  let f : π.parts → σ.parts := fun B =>
    ⟨B.1.map emb, by
      rw [hparts]
      exact Finset.mem_image.mpr ⟨B.1, B.2, rfl⟩⟩
  have hf : Function.Injective f := by
    intro B C hBC
    apply Subtype.ext
    exact (Finset.map_injective emb) (congrArg Subtype.val hBC)
  have hg : Function.Surjective f := by
    intro T
    have hT : T.1 ∈ π.parts.image (fun B => B.map emb) := by
      rw [← hparts]
      exact T.2
    obtain ⟨B, hB, hBT⟩ := Finset.mem_image.mp hT
    exact ⟨⟨B, hB⟩, Subtype.ext hBT⟩
  exact Equiv.ofBijective f ⟨hf, hg⟩

/-- In the increasing-order partition shuffle of a source subset,
the ambient shuffle positions occupied by a block are exactly the
positions whose source labels belong to that block. This is the
subset counterpart of `shuffleOfIncreasingOrderFull_blockSlotSet`. -/
private theorem externalSubsetShuffle_blockSlotSet
    (S : Finset (Fin (2 * E)))
    (σ : Finpartition S) (B : σ.parts) :
    σ.shuffleOfIncreasingOrder.blockSlotSet B =
      Finset.univ.filter (fun i : Fin S.card =>
        ((S.orderIsoOfFin rfl) i).1 ∈ (B : Finset (Fin (2 * E)))) := by
  classical
  let o : Fin S.card ≃ ↥S := (S.orderIsoOfFin rfl).toEquiv
  let orders := σ.partOrdersOfOrder o
  have hslot (j : Fin (B : Finset (Fin (2 * E))).card) :
      σ.shuffleOfIncreasingOrder.slotEquiv ⟨B, j⟩ =
        o.symm (σ.equivSigmaParts.symm ⟨B, orders B j⟩) := by
    rfl
  ext i
  simp only [Combinatorics.FamilySlotShuffleTo.blockSlotSet, Finset.mem_image,
    Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨j, hj⟩
    rw [← hj, hslot]
    change (o (o.symm (σ.equivSigmaParts.symm ⟨B, orders B j⟩))).1 ∈
      (B : Finset (Fin (2 * E)))
    simpa [Finpartition.equivSigmaParts] using (orders B j).2
  · intro hi
    let t : ↥(B : Finset (Fin (2 * E))) :=
      ⟨((S.orderIsoOfFin rfl) i).1, hi⟩
    let j := (orders B).symm t
    refine ⟨j, ?_⟩
    rw [hslot]
    have ht : σ.equivSigmaParts.symm ⟨B, orders B j⟩ = o i := by
      apply Subtype.ext
      change (orders B j).1 = (o i).1
      simp [j, t, o]
    rw [ht]
    exact o.symm_apply_apply i

/-- The inversion count of the canonical shuffle of a partition
of a subset is the number of cross-block inversions of the *actual
ambient labels*. The canonical source-order map is increasing, so
the result does not depend on gaps in the source subset. -/
private theorem externalSubsetShuffle_blockInversionCount
    (S : Finset (Fin (2 * E)))
    (σ : Finpartition S) (C D : σ.parts) (hCD : C ≠ D) :
    σ.shuffleOfIncreasingOrder.blockInversionCount C D =
      ∑ x ∈ (C : Finset (Fin (2 * E))),
        ∑ y ∈ (D : Finset (Fin (2 * E))),
          if y < x then (1 : ℕ) else 0 := by
  classical
  let o := S.orderIsoOfFin rfl
  let emb : Fin S.card ↪ Fin (2 * E) :=
    ⟨fun i => (o i).1, fun i j h => o.injective (Subtype.ext h)⟩
  let idx (T : Finset (Fin (2 * E))) : Finset (Fin S.card) :=
    Finset.univ.filter (fun i => emb i ∈ T)
  have hmem (T : σ.parts) :
      (idx T.1).map emb = (T : Finset (Fin (2 * E))) := by
    ext x
    constructor
    · intro hx
      obtain ⟨i, hi, hix⟩ := Finset.mem_map.mp hx
      exact hix ▸ (Finset.mem_filter.mp hi).2
    · intro hx
      let i := o.symm ⟨x, σ.le T.2 hx⟩
      apply Finset.mem_map.mpr
      refine ⟨i, ?_, ?_⟩
      · have hiEq : emb i = x := by
          change (o (o.symm ⟨x, σ.le T.2 hx⟩)).1 = x
          simp
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hiEq ▸ hx⟩
      · change (o (o.symm ⟨x, σ.le T.2 hx⟩)).1 = x
        simp
  have horder (i j : Fin S.card) :
      (emb j < emb i) ↔ j < i := by
    change (o j).1 < (o i).1 ↔ j < i
    exact o.lt_iff_lt
  rw [σ.shuffleOfIncreasingOrder.blockInversionCount_eq_sum_blockSlotSet hCD,
    externalSubsetShuffle_blockSlotSet S σ C,
    externalSubsetShuffle_blockSlotSet S σ D]
  change (∑ x ∈ idx C.1, ∑ y ∈ idx D.1, if y < x then 1 else 0) = _
  calc
    _ = ∑ x ∈ idx C.1, ∑ y ∈ idx D.1,
          if emb y < emb x then 1 else 0 := by
      apply Finset.sum_congr rfl
      intro x _
      apply Finset.sum_congr rfl
      intro y _
      simp only [horder]
    _ = ∑ x ∈ (idx C.1).map emb,
          ∑ y ∈ (idx D.1).map emb, if y < x then 1 else 0 := by
      simp only [Finset.sum_map]
    _ = _ := by rw [hmem C, hmem D]

/-- A source partition has only even-sized blocks if and only if its
image under the canonical order-preserving reindexing does. This permits
restricting both signed connected-partition sums to the same physical
even-block sector, without changing block multiplicities. -/
private theorem externalSubsetPartitionEquiv_evenBlocks
    (S : Finset (Fin (2 * E))) (heven : Even S.card)
    (π : Finpartition (Finset.univ : Finset (Fin (2 * (S.card / 2))))) :
    (∀ B : π.parts, Even (B : Finset (Fin (2 * (S.card / 2)))).card) ↔
      ∀ T : (externalSubsetPartitionEquiv S heven π).parts,
        Even (T : Finset (Fin (2 * E))).card := by
  classical
  let e := evenExternalSubsetOrderIso S heven
  let emb : Fin (2 * (S.card / 2)) ↪ Fin (2 * E) :=
    ⟨fun i => (e i).1, fun i j hij => e.injective (Subtype.ext hij)⟩
  let be := externalSubsetPartsEquiv S heven π
  have hcard (B : π.parts) : (be B).1.card = B.1.card := by
    change (B.1.map emb).card = B.1.card
    simp
  constructor
  · intro hEven T
    obtain ⟨B, rfl⟩ := be.surjective T
    simpa only [hcard B] using hEven B
  · intro hEven B
    simpa only [hcard B] using hEven (be B)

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
  let e := evenExternalSubsetOrderIso S heven
  let emb : Fin (2 * (S.card / 2)) ↪ Fin (2 * E) :=
    ⟨fun i => (e i).1, fun i j hij => e.injective (Subtype.ext hij)⟩
  let be : π.parts ≃ σ.parts := externalSubsetPartsEquiv S heven π
  let hc : Fintype.card π.parts = Fintype.card σ.parts := Fintype.card_congr be
  let orderπ : π.parts ≃ Fin (Fintype.card π.parts) := Fintype.equivFin _
  let orderσ : σ.parts ≃ Fin (Fintype.card σ.parts) :=
    (be.symm.trans orderπ).trans (finCongr hc)
  have horder (B C : π.parts) :
      orderπ B < orderπ C ↔ orderσ (be B) < orderσ (be C) := by
    simp [orderσ, Fin.cast_lt_cast]
  have hsource (B C : π.parts) (hBC : B ≠ C) :
      π.shuffleOfIncreasingOrder.blockInversionCount B C =
        ∑ x ∈ (B : Finset (Fin (2 * (S.card / 2)))),
          ∑ y ∈ (C : Finset (Fin (2 * (S.card / 2)))),
            if y < x then (1 : ℕ) else 0 := by
    calc
      _ = (externalPartitionShuffleFull π).blockInversionCount B C :=
        ((π.shuffleOfIncreasingOrder).castTotalEquiv_blockInversionCount (by simp) B C).symm
      _ = _ := by
        rw [(externalPartitionShuffleFull π).blockInversionCount_eq_sum_blockSlotSet hBC]
        change
          (∑ x ∈ ((Combinatorics.FamilySlotShuffleTo.castTotalEquiv (by simp))
              π.shuffleOfIncreasingOrder).blockSlotSet B,
            ∑ y ∈ ((Combinatorics.FamilySlotShuffleTo.castTotalEquiv (by simp))
              π.shuffleOfIncreasingOrder).blockSlotSet C, if y < x then 1 else 0) = _
        rw [π.shuffleOfIncreasingOrderFull_blockSlotSet B,
          π.shuffleOfIncreasingOrderFull_blockSlotSet C]
  have hlocalOrder (i j : Fin (2 * (S.card / 2))) :
      emb i < emb j ↔ i < j := by
    change (e i).1 < (e j).1 ↔ i < j
    exact e.lt_iff_lt
  have hInv (B C : π.parts) :
      π.shuffleOfIncreasingOrder.blockInversionCount B C =
        σ.shuffleOfIncreasingOrder.blockInversionCount (be B) (be C) := by
    by_cases hBC : B = C
    · subst C
      simp only [Combinatorics.FamilySlotShuffleTo.blockInversionCount_self]
    · rw [hsource B C hBC,
        externalSubsetShuffle_blockInversionCount S σ (be B) (be C) (be.injective.ne hBC)]
      change (∑ x ∈ B.1, ∑ y ∈ C.1, if y < x then (1 : ℕ) else 0) =
        ∑ x ∈ B.1.map emb, ∑ y ∈ C.1.map emb, if y < x then 1 else 0
      simp only [Finset.sum_map, hlocalOrder]
  have hcount :
      π.shuffleOfIncreasingOrder.orderedBlockInversionCount orderπ =
        σ.shuffleOfIncreasingOrder.orderedBlockInversionCount orderσ :=
    π.shuffleOfIncreasingOrder.orderedBlockInversionCount_eq_of_blockInversionCount
      σ.shuffleOfIncreasingOrder be hInv orderπ orderσ horder
  calc
    externalPartitionSourceSign π = externalPartitionOrderSign π orderπ := rfl
    _ = externalPartitionOrderSign σ orderσ := by
      unfold externalPartitionOrderSign
      exact congrArg (fun k : ℕ => (Common.Statistics.fermion.zetaInt : ℂ) ^ k)
        hcount
    _ = externalPartitionSourceSign σ :=
      externalPartitionOrderSign_eq_of_blockOrder σ
        ((externalSubsetPartitionEquiv_evenBlocks S heven π).mp hEven)
        orderσ (Fintype.equivFin _)

/-- An increasing source-slot enumeration restricted to an
increasing subfamily agrees with the canonical enumeration of
the corresponding ambient image. -/
private theorem externalSubsetOrderEmb_image
    {n m k : ℕ} (S : Finset (Fin n)) (hS : S.card = m)
    (B : Finset (Fin m)) (hB : B.card = k) (i : Fin k) :
    (S.orderEmbOfFin hS) (B.orderEmbOfFin hB i) =
      ((B.map (S.orderEmbOfFin hS).toEmbedding).orderEmbOfFin
        (by simp [hB])) i := by
  classical
  let e := S.orderEmbOfFin hS
  let T := B.map e.toEmbedding
  have hcard : T.card = k := by simp [T, hB]
  have hmem (j : Fin k) : e (B.orderEmbOfFin hB j) ∈ T := by
    exact Finset.mem_map.mpr
      ⟨B.orderEmbOfFin hB j, Finset.orderEmbOfFin_mem B hB j, rfl⟩
  have hmono : StrictMono (fun j : Fin k => e (B.orderEmbOfFin hB j)) :=
    e.strictMono.comp (B.orderEmbOfFin hB).strictMono
  have hu := Finset.orderEmbOfFin_unique hcard hmem hmono
  exact congrFun hu i

/-- Restricting the increasing source order to a connected
subblock agrees with the increasing enumeration of that block in the
original ambient source coordinates. This is the order-level
compatibility needed for both labels and insertion times. -/
private theorem externalSubsetOrderIso_comp
    (S : Finset (Fin (2 * E))) (heven : Even S.card)
    (B : Finset (Fin (2 * (S.card / 2)))) (hB : Even B.card)
    (hT : Even (B.map
      (S.orderEmbOfFin (Nat.two_mul_div_two_of_even heven).symm).toEmbedding).card)
    (i : Fin (2 * (B.card / 2))) :
    ((evenExternalSubsetOrderIso S heven)
      ((evenExternalSubsetOrderIso B hB i).1)).1 =
    ((evenExternalSubsetOrderIso
        (B.map (S.orderEmbOfFin
          (Nat.two_mul_div_two_of_even heven).symm).toEmbedding) hT)
        (Fin.cast (by simp) i)).1 := by
  classical
  let hcardS : S.card = 2 * (S.card / 2) :=
    (Nat.two_mul_div_two_of_even heven).symm
  let emb := (S.orderEmbOfFin hcardS).toEmbedding
  let T := B.map emb
  have hcardB : B.card = 2 * (B.card / 2) :=
    (Nat.two_mul_div_two_of_even hB).symm
  have hcardT : T.card = 2 * (B.card / 2) := by simpa [T] using hcardB
  have hsize : 2 * (B.card / 2) = 2 * (T.card / 2) := by simp [T]
  have hg := externalSubsetOrderEmb_image S hcardS B hcardB i
  have hcanon : T.orderIsoOfFin hcardT =
      (Fin.castOrderIso hsize).trans (evenExternalSubsetOrderIso T hT) :=
    Subsingleton.elim _ _
  have ht : (T.orderEmbOfFin hcardT) i =
      ((evenExternalSubsetOrderIso T hT) (Fin.cast hsize i)).1 := by
    exact congrArg
      (fun iso : Fin (2 * (B.card / 2)) ≃o ↥T => (iso i).1) hcanon
  calc
    _ = (T.orderEmbOfFin hcardT) i := hg
    _ = _ := ht

/-- Transport nested canonical order enumerations to any provably
equal ambient block, rather than relying on definitional equality of
the two finite-set image implementations. -/
private theorem externalSubsetOrderIso_comp_of_eq
    (S : Finset (Fin (2 * E))) (heven : Even S.card)
    (B : Finset (Fin (2 * (S.card / 2)))) (hB : Even B.card)
    (T : Finset (Fin (2 * E))) (hT : Even T.card)
    (hT_eq : T = B.map
      (S.orderEmbOfFin (Nat.two_mul_div_two_of_even heven).symm).toEmbedding)
    (i : Fin (2 * (B.card / 2))) :
    ((evenExternalSubsetOrderIso S heven)
      ((evenExternalSubsetOrderIso B hB i).1)).1 =
    ((evenExternalSubsetOrderIso T hT)
      (Fin.cast (by simp [hT_eq]) i)).1 := by
  subst T
  exact externalSubsetOrderIso_comp S heven B hB hT i

open Classical in
/-- The physical moment of any nonempty even external source subset has
an explicit signed connected-partition expansion on its *canonically
renumbered* external slots. Block signs and amplitudes use the
canonical increasing source-subset order. -/
theorem externalSubsetMomentSeries_eq_signedConnectedSum_localIndices
    (ε : Mode → ℝ) (β : ℝ) (hβ : 0 ≤ β)
    (g : QuarticVertexLabel Mode → ℂ)
    (labels : Fin (2 * E) → ExternalFieldLabel Mode)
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
                (evenExternalSubsetLabels
                  (evenExternalSubsetLabels labels S heven)
                  (B : Finset (Fin (2 * (S.card / 2)))) (hevenBlocks B))
                (evenExternalSubsetTimes
                  (evenExternalSubsetTimes times S heven)
                  (B : Finset (Fin (2 * (S.card / 2)))) (hevenBlocks B))
        else 0 := by
  classical
  have hpositive : 0 < 2 * (S.card / 2) := by
    rw [Nat.two_mul_div_two_of_even heven]
    exact Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hS)
  simp only [externalSubsetMomentSeries, hS, heven, dite_eq_left]
  exact vacuumFreeExternalInsertionDysonSeries_eq_sum_evenPartitionConnectedSeries
    (anchor := (⟨0, hpositive⟩ : Fin (2 * (S.card / 2))))
    ε β hβ g (evenExternalSubsetLabels labels S heven)
      (evenExternalSubsetTimes times S heven)

/-- A connected-diagram contribution for each external subset. Odd and empty
subsets contribute zero. This is defined from the actual integrated diagrams,
not by a formal inversion of the moment function. -/
noncomputable def externalSubsetConnectedDiagramSeries
    (ε : Mode → ℝ) (β : ℝ) (g : QuarticVertexLabel Mode → ℂ)
    (labels : Fin (2 * E) → ExternalFieldLabel Mode)
    (times : Fin (2 * E) → ℝ)
    (S : Finset (Fin (2 * E))) : PowerSeries ℂ := by
  classical
  if hEmpty : S = ∅ then exact 0
  else if heven : Even S.card then
    exact connectedExternalInsertionDysonSeries ε β g
      (evenExternalSubsetLabels labels S heven)
      (evenExternalSubsetTimes times S heven)
  else exact 0

/-- Postcomposition preserves heterogeneous equality of reindexed
finite-slot families when their indices agree after a cardinality cast. -/
private theorem externalSubsetFunctions_heq_of_cast
    {α ι : Type*} {n m : ℕ} (h : n = m) (F : ι → α)
    (f : Fin (2 * n) → ι) (g : Fin (2 * m) → ι)
    (hfg : ∀ i, f i = g (Fin.cast (congrArg (2 * ·) h) i)) :
    HEq (fun i => F (f i)) (fun i => F (g i)) := by
  cases h
  apply heq_of_eq
  funext i
  exact congrArg F (by simpa using hfg i)

/-- A connected Dyson series is unchanged by heterogeneous equality
of the ordered external fields and insertion times across equal pair counts. -/
private theorem connectedExternalInsertionDysonSeries_heq_of_fields
    {K L : ℕ} (hKL : K = L)
    (ε : Mode → ℝ) (β : ℝ) (g : QuarticVertexLabel Mode → ℂ)
    (labelsK : Fin (2 * K) → ExternalFieldLabel Mode)
    (labelsL : Fin (2 * L) → ExternalFieldLabel Mode)
    (timesK : Fin (2 * K) → ℝ)
    (timesL : Fin (2 * L) → ℝ)
    (hLabels : HEq labelsK labelsL)
    (hTimes : HEq timesK timesL) :
    HEq (connectedExternalInsertionDysonSeries ε β g labelsK timesK)
      (connectedExternalInsertionDysonSeries ε β g labelsL timesL) := by
  cases hKL
  have hL : labelsK = labelsL := eq_of_heq hLabels
  have hT : timesK = timesL := eq_of_heq hTimes
  cases hL
  cases hT
  rfl

open Classical in
/-- The physical fully connected Dyson series of a locally numbered
external block agrees with the connected series of that block in the
original ambient source coordinates. This is a genuine equality of
external fields and times, not a permutation-invariance assumption
about individual Dyson integrals. -/
private theorem externalSubsetConnectedSeries_comp
    (ε : Mode → ℝ) (β : ℝ) (g : QuarticVertexLabel Mode → ℂ)
    (labels : Fin (2 * E) → ExternalFieldLabel Mode)
    (times : Fin (2 * E) → ℝ)
    (S : Finset (Fin (2 * E))) (heven : Even S.card)
    (π : Finpartition (Finset.univ : Finset (Fin (2 * (S.card / 2)))))
    (hEven : ∀ B : π.parts, Even (B : Finset (Fin (2 * (S.card / 2)))).card)
    (B : π.parts) :
    connectedExternalInsertionDysonSeries ε β g
        (evenExternalSubsetLabels
          (evenExternalSubsetLabels labels S heven) B.1 (hEven B))
        (evenExternalSubsetTimes
          (evenExternalSubsetTimes times S heven) B.1 (hEven B)) =
      externalSubsetConnectedDiagramSeries ε β g labels times
        ((externalSubsetPartsEquiv S heven π B).1) := by
  classical
  let σ := externalSubsetPartitionEquiv S heven π
  let be := externalSubsetPartsEquiv S heven π
  let e := evenExternalSubsetOrderIso S heven
  let emb : Fin (2 * (S.card / 2)) ↪ Fin (2 * E) :=
    ⟨fun i => (e i).1, fun i j hij => e.injective (Subtype.ext hij)⟩
  let T := (be B).1
  have hImage : T = B.1.map emb := rfl
  have hImageOrder :
      T = B.1.map (S.orderEmbOfFin
        (Nat.two_mul_div_two_of_even heven).symm).toEmbedding := by
    exact hImage
  have hEvenT : Even T.card :=
    (externalSubsetPartitionEquiv_evenBlocks S heven π).mp hEven (be B)
  have hNotEmpty : T ≠ ∅ := σ.ne_empty (be B).2
  change _ = externalSubsetConnectedDiagramSeries ε β g labels times T
  simp only [externalSubsetConnectedDiagramSeries, hNotEmpty, hEvenT, dite_eq_left]
  have hK : B.1.card / 2 = T.card / 2 := by
    simp only [hImage, Finset.card_map]
  let localIndex (i : Fin (2 * (B.1.card / 2))) : Fin (2 * E) :=
    (e ((evenExternalSubsetOrderIso B.1 (hEven B)) i).1).1
  let ambientIndex (i : Fin (2 * (T.card / 2))) : Fin (2 * E) :=
    (evenExternalSubsetOrderIso T hEvenT i).1
  have horder (i : Fin (2 * (B.1.card / 2))) :
      localIndex i = ambientIndex (Fin.cast (congrArg (2 * ·) hK) i) :=
    externalSubsetOrderIso_comp_of_eq S heven B.1 (hEven B)
      T hEvenT hImageOrder i
  change connectedExternalInsertionDysonSeries ε β g
      (fun i => labels (localIndex i)) (fun i => times (localIndex i)) =
    connectedExternalInsertionDysonSeries ε β g
      (fun i => labels (ambientIndex i)) (fun i => times (ambientIndex i))
  exact eq_of_heq (connectedExternalInsertionDysonSeries_heq_of_fields
    hK ε β g _ _ _ _
    (externalSubsetFunctions_heq_of_cast hK labels localIndex ambientIndex horder)
    (externalSubsetFunctions_heq_of_cast hK times localIndex ambientIndex horder))

/-- The Koszul-signed external-partition moment transform of fully
connected physical Dyson diagram contributions. -/
noncomputable def externalSubsetSignedConnectedMomentSeries
    (ε : Mode → ℝ) (β : ℝ) (g : QuarticVertexLabel Mode → ℂ)
    (labels : Fin (2 * E) → ExternalFieldLabel Mode)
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
    (labels : Fin (2 * E) → ExternalFieldLabel Mode)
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
        (evenExternalSubsetLabels
          (evenExternalSubsetLabels labels S heven) B.1 (hEven B))
        (evenExternalSubsetTimes
          (evenExternalSubsetTimes times S heven) B.1 (hEven B))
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
      fun h => hEven ((externalSubsetPartitionEquiv_evenBlocks S heven π).mpr h)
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
    (labels : Fin (2 * E) → ExternalFieldLabel Mode)
    (times : Fin (2 * E) → ℝ) :
    externalSubsetMomentSeries ε β g labels times ∅ = 1 := by
  simp [externalSubsetMomentSeries]

@[simp]
theorem externalSubsetConnectedDiagramSeries_empty
    (ε : Mode → ℝ) (β : ℝ) (g : QuarticVertexLabel Mode → ℂ)
    (labels : Fin (2 * E) → ExternalFieldLabel Mode)
    (times : Fin (2 * E) → ℝ) :
    externalSubsetConnectedDiagramSeries ε β g labels times ∅ = 0 := by
  simp [externalSubsetConnectedDiagramSeries]

/-- The signed connected-diagram partition formula has the same
vacuum normalization as the physical subset Dyson moment: it is one at
the empty source set, without assigning an empty connected diagram. -/
@[simp]
theorem externalSubsetSignedConnectedMomentSeries_empty
    (ε : Mode → ℝ) (β : ℝ) (g : QuarticVertexLabel Mode → ℂ)
    (labels : Fin (2 * E) → ExternalFieldLabel Mode)
    (times : Fin (2 * E) → ℝ) :
    externalSubsetSignedConnectedMomentSeries ε β g labels times ∅ = 1 := by
  unfold externalSubsetSignedConnectedMomentSeries
  rw [Finpartition.weightedMomentFromCumulant_empty]
  simp [externalPartitionSourceSign_top]

/-- Odd external subsets carry neither a normalized moment nor a connected
Wick-diagram contribution. -/
theorem externalSubsetSeries_eq_zero_of_odd
    (ε : Mode → ℝ) (β : ℝ) (g : QuarticVertexLabel Mode → ℂ)
    (labels : Fin (2 * E) → ExternalFieldLabel Mode)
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
    (labels : Fin (2 * E) → ExternalFieldLabel Mode)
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
    (labels : Fin (2 * E) → ExternalFieldLabel Mode)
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
    (labels : Fin (2 * E) → ExternalFieldLabel Mode)
    (times : Fin (2 * E) → ℝ) :
    ∀ S : Finset (Fin (2 * E)),
      externalSubsetMomentSeries ε β g labels times S =
        externalSubsetSignedConnectedMomentSeries ε β g labels times S := by
  apply externalSubsetMomentSeries_eq_signedConnected_of_nonempty_even
    ε β g labels times
  intro S hS heven
  exact externalSubsetMomentSeries_eq_signedConnected_nonempty_even
    ε β hβ g labels times S hS heven

/-- The *physical* signed external-source moment identity holds
unconditionally for two external fermion insertions. A nonempty even
subset of two slots has cardinality two, and every proper nonempty
subset is odd. The only surviving term is therefore the connected
top-partition term, which equals the vacuum-free Dyson series by the
actual two-insertion graph theorem. -/
theorem externalSubsetMomentSeries_eq_signedConnected_two
    (ε : Mode → ℝ) (β : ℝ) (g : QuarticVertexLabel Mode → ℂ)
    (labels : Fin 2 → ExternalFieldLabel Mode)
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
      exact (Eq.rec (motive := fun K _ =>
        ∀ (ls : Fin (2 * K) → ExternalFieldLabel Mode) (ts : Fin (2 * K) → ℝ),
          vacuumFreeExternalInsertionDysonSeries ε β g ls ts =
            connectedExternalInsertionDysonSeries ε β g ls ts)
        (vacuumFreeExternalInsertionDysonSeries_eq_connected_two ε β g) hK.symm)
        (evenExternalSubsetLabels (E := 1) labels S hEven)
        (evenExternalSubsetTimes (E := 1) times S hEven)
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
    (labels : Fin (2 * E) → ExternalFieldLabel Mode)
    (times : Fin (2 * E) → ℝ) :
    externalSubsetSourceCumulantSeries
        (externalSubsetMomentSeries ε β g labels times) =
      externalSubsetConnectedDiagramSeries ε β g labels times := by
  unfold externalSubsetSourceCumulantSeries
  exact Finpartition.weightedCumulantFromMoment_eq_of_moment_eq
    (fun _ π => PowerSeries.C (externalPartitionSourceSign π)) _ _
    (fun S => by simp [externalPartitionSourceSign_top]) (by simp) (by simp)
    (externalSubsetMomentSeries_eq_signedConnected ε β hβ g labels times)


/-- For two external insertions, the source cumulant equals the
connected physical Dyson series without a sign restriction on β. -/
theorem externalSubsetSourceCumulantSeries_eq_connectedDiagramSeries_two
    (ε : Mode → ℝ) (β : ℝ) (g : QuarticVertexLabel Mode → ℂ)
    (labels : Fin 2 → ExternalFieldLabel Mode)
    (times : Fin 2 → ℝ) :
    externalSubsetSourceCumulantSeries (E := 1)
        (externalSubsetMomentSeries (E := 1) ε β g labels times) =
      externalSubsetConnectedDiagramSeries (E := 1) ε β g labels times := by
  unfold externalSubsetSourceCumulantSeries
  exact Finpartition.weightedCumulantFromMoment_eq_of_moment_eq
    (fun _ π => PowerSeries.C (externalPartitionSourceSign (E := 1) π)) _ _
    (fun S => by rw [externalPartitionSourceSign_top (E := 1) S, map_one])
    (externalSubsetMomentSeries_empty (E := 1) ε β g labels times)
    (externalSubsetConnectedDiagramSeries_empty (E := 1) ε β g labels times)
    (externalSubsetMomentSeries_eq_signedConnected_two ε β g labels times)


/-- Vacuum-normalized source moment at physical dispersion ε and chemical potential μ.
The effective-dispersion diagram series is multiplied by exactly the product of
the physical external-field factors; empty and odd subsets retain their normalization. -/
noncomputable def grandCanonicalExternalSubsetMomentSeries
    (ε : Mode → ℝ) (β μ : ℝ) (g : QuarticVertexLabel Mode → ℂ)
    (labels : Fin (2 * E) → ExternalFieldLabel Mode)
    (times : Fin (2 * E) → ℝ)
    (S : Finset (Fin (2 * E))) : PowerSeries ℂ :=
  (∏ i ∈ S, PowerSeries.C (externalFieldChemicalPotentialFactor μ (times i) (labels i))) *
    externalSubsetMomentSeries (fun k => ε k - μ) β g labels times S

/-- Fully connected physical-H diagrams at explicit chemical potential.
The external factors multiply the actual effective-dispersion connected diagram
sum, rather than defining connectivity through moment inversion. -/
noncomputable def grandCanonicalExternalSubsetConnectedDiagramSeries
    (ε : Mode → ℝ) (β μ : ℝ) (g : QuarticVertexLabel Mode → ℂ)
    (labels : Fin (2 * E) → ExternalFieldLabel Mode)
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
    (labels : Fin (2 * E) → ExternalFieldLabel Mode)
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
  let e := evenExternalSubsetOrderIso S heven
  have hidx (v : S) : (e.symm v).val = v.1.val := by
    change ((S.orderIsoOfFin _).symm v).val = v.1.val
    exact Combinatorics.univ_orderIsoOfFin_symm_val _ v
  let localIndex (p : Fin (2 * (S.card / 2))) : Fin (2 * E) := (e p).1
  have horder (p : Fin (2 * (S.card / 2))) :
      localIndex p = id (Fin.cast (congrArg (2 * ·) hK) p) := by
    apply Fin.ext
    simpa only [localIndex, id_eq, Fin.val_cast, OrderIso.symm_apply_apply] using
      (hidx (e p)).symm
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
  exact eq_of_heq (connectedExternalInsertionDysonSeries_heq_of_fields
    hK (fun k => ε k - μ) β g _ _ _ _
    (externalSubsetFunctions_heq_of_cast hK labels localIndex id horder)
    (externalSubsetFunctions_heq_of_cast hK times localIndex id horder))

omit [LinearOrder Mode] [Fintype Mode] in
/-- The finite subset product of external factors agrees with the product in
its canonical even-slot indexing. -/
private theorem externalSubsetChemicalPotentialFactor_eq_family
    (μ : ℝ) (labels : Fin (2 * E) → ExternalFieldLabel Mode)
    (times : Fin (2 * E) → ℝ)
    (S : Finset (Fin (2 * E))) (heven : Even S.card) :
    (∏ i ∈ S, PowerSeries.C (externalFieldChemicalPotentialFactor μ (times i) (labels i))) =
      PowerSeries.C (externalFieldFamilyChemicalPotentialFactor μ
        (evenExternalSubsetLabels labels S heven)
        (evenExternalSubsetTimes times S heven)) := by
  unfold externalFieldFamilyChemicalPotentialFactor
  rw [map_prod]
  rw [← Finset.prod_coe_sort S
    (fun i => PowerSeries.C (externalFieldChemicalPotentialFactor μ (times i) (labels i)))]
  exact (Equiv.prod_comp (evenExternalSubsetOrderIso S heven).toEquiv
    (fun i : S => PowerSeries.C
      (externalFieldChemicalPotentialFactor μ (times i.1) (labels i.1)))).symm

/-- For every nonempty even subset, the explicit-μ source moment recovers the
physical-H operator Dyson series upon multiplication by the normalized grand-canonical
vacuum series. This identifies the physical normalization independently of the
signed partition formula. -/
theorem grandCanonicalExternalSubsetMomentSeries_mul_normalizedPartition_eq_vertexDysonSeries
    (ε : Mode → ℝ) (β μ : ℝ) (hβ : 0 ≤ β)
    (g : QuarticVertexLabel Mode → ℂ)
    (labels : Fin (2 * E) → ExternalFieldLabel Mode)
    (times : Fin (2 * E) → ℝ)
    (S : Finset (Fin (2 * E))) (hS : S ≠ ∅) (heven : Even S.card) :
    grandCanonicalExternalSubsetMomentSeries ε β μ g labels times S *
        PowerSeries.normalizeByConstantCoeff
          (Common.dysonTraceSeries (fermionEnergy (fun k => ε k - μ)) β
            (quarticInteraction g)) =
      externalInsertionVertexDysonSeries ε β μ g
        (evenExternalSubsetLabels labels S heven)
        (evenExternalSubsetTimes times S heven) := by
  unfold grandCanonicalExternalSubsetMomentSeries
  rw [externalSubsetChemicalPotentialFactor_eq_family μ labels times S heven]
  simp only [externalSubsetMomentSeries, hS, heven, dite_eq_left]
  exact (externalInsertionVertexDysonSeries_eq_shiftedVacuumFree_mul_normalizedDysonPartitionSeries
    ε β μ hβ g (evenExternalSubsetLabels labels S heven)
      (evenExternalSubsetTimes times S heven)).symm

/-- Transport the physical signed moment theorem by the product of the
external field factors. This preserves the fermionic partition signs exactly. -/
private theorem grandCanonicalExternalSubsetMomentSeries_eq_signedConnected_of_shifted
    (ε : Mode → ℝ) (β μ : ℝ)
    (g : QuarticVertexLabel Mode → ℂ)
    (labels : Fin (2 * E) → ExternalFieldLabel Mode)
    (times : Fin (2 * E) → ℝ)
    (hshift : ∀ S : Finset (Fin (2 * E)),
      externalSubsetMomentSeries (fun k => ε k - μ) β g labels times S =
        externalSubsetSignedConnectedMomentSeries (fun k => ε k - μ) β g labels times S)
    (S : Finset (Fin (2 * E))) :
    grandCanonicalExternalSubsetMomentSeries ε β μ g labels times S =
      Finpartition.weightedMomentFromCumulant
        (fun _ π => PowerSeries.C (externalPartitionSourceSign π))
        (grandCanonicalExternalSubsetConnectedDiagramSeries ε β μ g labels times) S := by
  unfold grandCanonicalExternalSubsetMomentSeries grandCanonicalExternalSubsetConnectedDiagramSeries
  rw [Finpartition.weightedMomentFromCumulant_mul_elementWeights, hshift S]
  rfl

/-- The signed physical moment identity at arbitrary real chemical potential.
Only the pre-existing nonnegative inverse-temperature hypothesis is needed. -/
theorem grandCanonicalExternalSubsetMomentSeries_eq_signedConnected
    (ε : Mode → ℝ) (β μ : ℝ) (hβ : 0 ≤ β)
    (g : QuarticVertexLabel Mode → ℂ)
    (labels : Fin (2 * E) → ExternalFieldLabel Mode)
    (times : Fin (2 * E) → ℝ)
    (S : Finset (Fin (2 * E))) :
    grandCanonicalExternalSubsetMomentSeries ε β μ g labels times S =
      Finpartition.weightedMomentFromCumulant
        (fun _ π => PowerSeries.C (externalPartitionSourceSign π))
        (grandCanonicalExternalSubsetConnectedDiagramSeries ε β μ g labels times) S :=
  grandCanonicalExternalSubsetMomentSeries_eq_signedConnected_of_shifted
    ε β μ g labels times
    (externalSubsetMomentSeries_eq_signedConnected (fun k => ε k - μ) β hβ g labels times) S

/-- The arbitrary-μ connected source cumulant follows from the transported
physical signed moment identity by the existing weighted inversion. -/
private theorem grandCanonicalExternalSubsetSourceCumulantSeries_eq_connected_of_shifted
    (ε : Mode → ℝ) (β μ : ℝ)
    (g : QuarticVertexLabel Mode → ℂ)
    (labels : Fin (2 * E) → ExternalFieldLabel Mode)
    (times : Fin (2 * E) → ℝ)
    (hshift : ∀ S : Finset (Fin (2 * E)),
      externalSubsetMomentSeries (fun k => ε k - μ) β g labels times S =
        externalSubsetSignedConnectedMomentSeries (fun k => ε k - μ) β g labels times S) :
    externalSubsetSourceCumulantSeries
        (grandCanonicalExternalSubsetMomentSeries ε β μ g labels times) =
      grandCanonicalExternalSubsetConnectedDiagramSeries ε β μ g labels times := by
  unfold externalSubsetSourceCumulantSeries
  exact Finpartition.weightedCumulantFromMoment_eq_of_moment_eq
    (fun _ π => PowerSeries.C (externalPartitionSourceSign π)) _ _
    (fun S => by simp [externalPartitionSourceSign_top])
    (by simp [grandCanonicalExternalSubsetMomentSeries])
    (by simp [grandCanonicalExternalSubsetConnectedDiagramSeries])
    (grandCanonicalExternalSubsetMomentSeries_eq_signedConnected_of_shifted
      ε β μ g labels times hshift)

/-- Finite-mode fermionic arbitrary-external linked-cluster theorem at explicit μ:
the physical-H vacuum-normalized source cumulant equals the fully connected
grand-canonical diagram series. -/
theorem grandCanonicalExternalSubsetSourceCumulantSeries_eq_connectedDiagramSeries
    (ε : Mode → ℝ) (β μ : ℝ) (hβ : 0 ≤ β)
    (g : QuarticVertexLabel Mode → ℂ)
    (labels : Fin (2 * E) → ExternalFieldLabel Mode)
    (times : Fin (2 * E) → ℝ) :
    externalSubsetSourceCumulantSeries
        (grandCanonicalExternalSubsetMomentSeries ε β μ g labels times) =
      grandCanonicalExternalSubsetConnectedDiagramSeries ε β μ g labels times :=
  grandCanonicalExternalSubsetSourceCumulantSeries_eq_connected_of_shifted
    ε β μ g labels times
    (externalSubsetMomentSeries_eq_signedConnected (fun k => ε k - μ) β hβ g labels times)

/-- The direct two-external-insertion source-cumulant theorem retains its
stronger absence of a sign restriction on β at arbitrary chemical potential. -/
theorem grandCanonicalExternalSubsetSourceCumulantSeries_eq_connectedDiagramSeries_two
    (ε : Mode → ℝ) (β μ : ℝ) (g : QuarticVertexLabel Mode → ℂ)
    (labels : Fin 2 → ExternalFieldLabel Mode)
    (times : Fin 2 → ℝ) :
    externalSubsetSourceCumulantSeries (E := 1)
        (grandCanonicalExternalSubsetMomentSeries (E := 1) ε β μ g labels times) =
      grandCanonicalExternalSubsetConnectedDiagramSeries (E := 1) ε β μ g labels times :=
  grandCanonicalExternalSubsetSourceCumulantSeries_eq_connected_of_shifted
    (E := 1) ε β μ g labels times
    (externalSubsetMomentSeries_eq_signedConnected_two (fun k => ε k - μ) β g labels times)

end Fermionic
end SecondQuantization
