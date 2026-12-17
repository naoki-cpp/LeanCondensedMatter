import Mathlib.Order.Partition.Finpartition

set_option linter.style.header false

/-!
# Reindexing finite set partitions

Partitions transported along embeddings of finite supports, with a specialization to partitions
of a finite type and its equivalent finite subset. Supportwise extensionality and dependent-family
transport are also recorded here independently of graphs.
-/

namespace Finpartition

open Classical in
/-- Partition a finite domain by equality of its images. -/
noncomputable def fibers {ι α : Type*} [Fintype ι] [DecidableEq ι] (f : ι → α) :
    Finpartition (Finset.univ : Finset ι) :=
  ofSetoid (Setoid.ker f)

theorem mem_fibers_part {ι α : Type*} [Fintype ι] [DecidableEq ι] (f : ι → α) (a b : ι) :
    b ∈ (fibers f).part a ↔ f a = f b := by
  classical
  exact mem_part_ofSetoid_iff_rel

/-- A finite set partition has one block exactly when its block family is the singleton support. -/
theorem parts_card_eq_one_iff_parts_eq_singleton {α : Type*} [DecidableEq α]
    {s : Finset α} (π : Finpartition s) : π.parts.card = 1 ↔ π.parts = {s} := by
  constructor
  · intro h
    obtain ⟨B, hB⟩ := Finset.card_eq_one.mp h
    have hBs : B = s := by simpa [hB] using π.sup_parts
    simpa [hBs] using hB
  · intro h
    simp [h]

/-- A finite partition is determined by the part containing each element of its support. -/
theorem eq_of_part_eq_on {α : Type*} [DecidableEq α] {s : Finset α}
    (π σ : Finpartition s) (h : ∀ x ∈ s, π.part x = σ.part x) : π = σ := by
  have image (P : Finpartition s) : P.part '' (s : Set α) = P.parts :=
    P.part_surjOn.image_eq_of_mapsTo fun _ hx => P.part_mem.mpr hx
  exact Finpartition.ext (Finset.coe_injective <|
    (image π).symm.trans ((Set.EqOn.image_eq (fun {x} hx => h x hx)).trans (image σ)))

/-- Partition-indexed families agree as dependent pairs when their partitions
and values at every common part agree. -/
theorem partFamily_sigma_eq_of_eq {α : Type*} [DecidableEq α] {s : Finset α}
    {T : Finset α → Type*} (π σ : Finpartition s) (h : π = σ)
    (F : ∀ B : π.parts, T B.1) (G : ∀ B : σ.parts, T B.1)
    (hFG : ∀ B hB hB', F ⟨B, hB⟩ = G ⟨B, hB'⟩) :
    (⟨π, F⟩ : Σ τ : Finpartition s, ∀ B : τ.parts, T B.1) = ⟨σ, G⟩ := by
  subst σ
  exact congrArg (Sigma.mk π) (funext fun B => hFG B.1 B.2 B.2)


variable {α β : Type*} [DecidableEq α] [DecidableEq β]

/-- An embedding of ambient types transports partitions of any finite support onto partitions
of its image. No finiteness assumption on either ambient type is needed. -/
noncomputable def reindexEmbeddingEquiv
    (s : Finset α) (t : Finset β) (emb : α ↪ β) (ht : s.map emb = t) :
    Finpartition s ≃ Finpartition t := by
  classical
  let part := (Finset.mapEmbedding emb).toEmbedding
  let g : Finset β → Finset α := fun T => s.filter (fun i => emb i ∈ T)
  have hgf (B : Finset α) (hB : B ⊆ s) : g (part B) = B := by
    ext i
    change i ∈ s.filter (fun j => emb j ∈ B.map emb) ↔ i ∈ B
    rw [Finset.mem_filter, Finset.mem_map']
    exact ⟨And.right, fun hi => ⟨hB hi, hi⟩⟩
  have hfg (T : Finset β) (hT : T ⊆ t) : part (g T) = T := by
    ext x
    constructor
    · intro hx
      obtain ⟨i, hi, rfl⟩ := Finset.mem_map.mp hx
      exact (Finset.mem_filter.mp hi).2
    · intro hx
      have hxt := hT hx
      rw [← ht] at hxt
      obtain ⟨i, hi, rfl⟩ := Finset.mem_map.mp hxt
      exact Finset.mem_map.mpr ⟨i, Finset.mem_filter.mpr ⟨hi, hx⟩, rfl⟩
  let forward (π : Finpartition s) : Finpartition t :=
    { parts := π.parts.map part
      supIndep := by
        rw [Finset.supIndep_iff_pairwiseDisjoint]
        intro A hA B hB hne
        obtain ⟨C, hC, rfl⟩ := Finset.mem_map.mp hA
        obtain ⟨D, hD, rfl⟩ := Finset.mem_map.mp hB
        exact (Finset.disjoint_map emb).2 (π.disjoint hC hD (ne_of_apply_ne part hne))
      sup_parts := by
        rw [Finset.sup_map, ← ht]
        exact π.sup_parts_apply (f := fun B => B.map emb)
          (fun A B => Finset.map_union A B) (Finset.map_empty emb)
      bot_notMem := by
        intro h
        obtain ⟨B, hB, he⟩ := Finset.mem_map.mp h
        exact π.ne_empty hB (Finset.map_eq_empty.mp he) }
  let backward (σ : Finpartition t) : Finpartition s :=
    { parts := σ.parts.image g
      supIndep := by
        rw [Finset.supIndep_iff_pairwiseDisjoint]
        intro A hA B hB hne
        obtain ⟨C, hC, rfl⟩ := Finset.mem_image.mp hA
        obtain ⟨D, hD, rfl⟩ := Finset.mem_image.mp hB
        exact Finset.disjoint_left.mpr fun i hi hj =>
          Finset.disjoint_left.mp (σ.disjoint hC hD (ne_of_apply_ne g hne))
            (Finset.mem_filter.mp hi).2 (Finset.mem_filter.mp hj).2
      sup_parts := by
        rw [Finset.sup_image]
        calc
          _ = g t := σ.sup_parts_apply (f := g) (fun A B => by
            change g (A ∪ B) = g A ∪ g B
            ext i
            simp [g, and_or_left]) (by simp [g])
          _ = s := by
            rw [← ht]
            exact hgf s (by rfl)
      bot_notMem := by
        intro h
        obtain ⟨B, hB, he⟩ := Finset.mem_image.mp h
        apply σ.ne_empty hB
        rw [← hfg B (σ.le hB), he]
        rfl }
  refine ⟨forward, backward, ?_, ?_⟩
  · intro π
    apply Finpartition.ext
    change (π.parts.map part).image g = π.parts
    rw [Finset.map_eq_image, Finset.image_image]
    exact (Finset.image_congr (g := id) (fun B hB => hgf B (π.le hB))).trans Finset.image_id
  · intro σ
    apply Finpartition.ext
    change (σ.parts.image g).map part = σ.parts
    rw [Finset.map_eq_image, Finset.image_image]
    exact (Finset.image_congr (g := id) (fun T hT => hfg T (σ.le hT))).trans Finset.image_id

variable [Fintype α]

/-- Transport partitions of a finite type to partitions of an equivalent finite subset. -/
noncomputable def reindexUnivEquiv
    (S : Finset β) (e : α ≃ ↥S) :
    Finpartition (Finset.univ : Finset α) ≃ Finpartition S := by
  let emb : α ↪ β :=
    ⟨fun i => (e i).1, fun i j hij => e.injective (Subtype.ext hij)⟩
  refine reindexEmbeddingEquiv Finset.univ S emb ?_
  ext x
  constructor
  · intro hx
    obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp hx
    exact (e i).2
  · intro hx
    refine Finset.mem_map.mpr ⟨e.symm ⟨x, hx⟩, Finset.mem_univ _, ?_⟩
    exact congrArg Subtype.val (e.apply_symm_apply ⟨x, hx⟩)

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
