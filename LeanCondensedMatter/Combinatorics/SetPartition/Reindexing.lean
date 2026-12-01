import Mathlib.Order.Partition.Finpartition

set_option linter.style.header false

/-!
# Reindexing finite set partitions

Partitions and their block families transported along equivalences to finite subsets.
-/

namespace Finpartition

variable {α β : Type*} [Fintype α] [DecidableEq α] [DecidableEq β]

/-- Map the blocks of a partition along an equivalence onto a finite subset. -/
private noncomputable def reindexUniv
    (S : Finset β) (e : α ≃ ↥S)
    (π : Finpartition (Finset.univ : Finset α)) :
    Finpartition S := by
  classical
  let emb : α ↪ β :=
    ⟨fun i => (e i).1, fun i j hij => e.injective (Subtype.ext hij)⟩
  let part := (Finset.mapEmbedding emb).toEmbedding
  refine Finpartition.ofExistsUnique (π.parts.map part) ?_ ?_ ?_
  · intro T hT
    obtain ⟨B, _, rfl⟩ := Finset.mem_map.mp hT
    intro x hx
    obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp hx
    exact (e i).2
  · intro x hx
    let i := e.symm ⟨x, hx⟩
    have hi : (e i).1 = x := by simp [i]
    obtain ⟨B, hB, hiB⟩ := π.exists_mem (Finset.mem_univ i)
    refine ⟨part B, ⟨Finset.mem_map.mpr ⟨B, hB, rfl⟩, ?_⟩, ?_⟩
    · exact Finset.mem_map.mpr ⟨i, hiB, hi⟩
    intro T ⟨hT, hxT⟩
    obtain ⟨C, hC, hCT⟩ := Finset.mem_map.mp hT
    have hiC : i ∈ C := by
      rw [← hCT, ← hi] at hxT
      exact (Finset.mem_map' emb).mp hxT
    exact hCT.symm.trans (congrArg part (π.eq_of_mem_parts hC hB hiC hiB))
  · intro hEmpty
    obtain ⟨B, hB, hBEmpty⟩ := Finset.mem_map.mp hEmpty
    exact π.ne_empty hB (Finset.map_eq_empty.mp hBEmpty)

/-- Pull back a partition of a finite subset along an equivalence. -/
private noncomputable def pullbackUniv
    (S : Finset β) (e : α ≃ ↥S)
    (σ : Finpartition S) :
    Finpartition (Finset.univ : Finset α) := by
  classical
  let preimage : Finset β → Finset α :=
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
    exact hVU.symm.trans (congrArg preimage (σ.eq_of_mem_parts hV hT hiV hiT))
  · intro hEmpty
    obtain ⟨T, hT, hTEmpty⟩ := Finset.mem_image.mp hEmpty
    obtain ⟨x, hxT⟩ := σ.nonempty_of_mem_parts hT
    have hxS : x ∈ S := σ.le hT hxT
    let i := e.symm ⟨x, hxS⟩
    have hiT : i ∈ preimage T := by simp [preimage, i, hxT]
    rw [hTEmpty] at hiT
    simpa using hiT

/-- Transport partitions of a finite type to partitions of an equivalent finite subset. -/
noncomputable def reindexUnivEquiv
    (S : Finset β) (e : α ≃ ↥S) :
    Finpartition (Finset.univ : Finset α) ≃
      Finpartition S := by
  classical
  let emb : α ↪ β :=
    ⟨fun i => (e i).1, fun i j hij => e.injective (Subtype.ext hij)⟩
  let f : Finset α → Finset β :=
    fun B => B.map emb
  let g : Finset β → Finset α :=
    fun T => Finset.univ.filter (fun i => (e i).1 ∈ T)
  have hgf (B : Finset α) :
      g (f B) = B := by
    ext i
    simp only [g, Finset.mem_filter, Finset.mem_univ, true_and]
    exact Finset.mem_map' emb
  have hfg (T : Finset β) (hT : T ⊆ S) :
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
    { toFun := reindexUniv S e
      invFun := pullbackUniv S e
      left_inv := ?_
      right_inv := ?_ }
  · intro π
    apply Finpartition.ext
    change (π.parts.map (Finset.mapEmbedding emb).toEmbedding).image g = π.parts
    rw [Finset.map_eq_image, Finset.image_image]
    exact (Finset.image_congr (g := id) (fun B _ => hgf B)).trans Finset.image_id
  · intro σ
    apply Finpartition.ext
    change (σ.parts.image g).map (Finset.mapEmbedding emb).toEmbedding = σ.parts
    rw [Finset.map_eq_image, Finset.image_image]
    exact (Finset.image_congr (g := id) (fun T hT => hfg T (σ.le hT))).trans Finset.image_id

/-- The induced equivalence between the individual block families. -/
noncomputable def reindexUnivPartsEquiv
    (S : Finset β) (e : α ≃ ↥S)
    (π : Finpartition (Finset.univ : Finset α)) :
    π.parts ≃ (reindexUnivEquiv S e π).parts := by
  classical
  let emb : α ↪ β :=
    ⟨fun i => (e i).1, fun i j hij => e.injective (Subtype.ext hij)⟩
  exact Finset.equivMap (Finset.mapEmbedding emb).toEmbedding π.parts

/-- Reindexing preserves the cardinality of each block. -/
theorem reindexUnivPartsEquiv_card
    (S : Finset β) (e : α ≃ ↥S) (π : Finpartition (Finset.univ : Finset α))
    (B : π.parts) : (reindexUnivPartsEquiv S e π B).1.card = B.1.card :=
  Finset.card_map _

/-- Every predicate on block cardinalities is invariant under reindexing. -/
theorem reindexUniv_forall_part_card
    (S : Finset β) (e : α ≃ ↥S) (π : Finpartition (Finset.univ : Finset α))
    (P : ℕ → Prop) :
    (∀ B : π.parts, P B.1.card) ↔ ∀ T : (reindexUnivEquiv S e π).parts, P T.1.card :=
  (reindexUnivPartsEquiv S e π).forall_congr fun B => by
    rw [reindexUnivPartsEquiv_card]

end Finpartition
