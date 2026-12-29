import Mathlib.Data.Finset.Sum
import Mathlib.Data.Fintype.Sum
import Mathlib.Order.Partition.Finpartition

set_option linter.style.header false

/-!
# Reindexing finite set partitions

Partitions transported along bijections of finite supports, with a specialization to partitions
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

section Fibers

variable {ι α β : Type*} [Fintype ι] [DecidableEq ι] (f : ι → α)

/-- Two maps induce the same partition exactly when they identify the same pairs. -/
theorem fibers_eq_iff (g : ι → β) :
    fibers f = fibers g ↔ ∀ a b, f a = f b ↔ g a = g b := by
  constructor
  · intro h a b
    rw [← mem_fibers_part f, h, mem_fibers_part]
  · intro h
    exact eq_of_part_eq_on _ _ fun a _ => Finset.ext fun b =>
      (mem_fibers_part f a b).trans ((h a b).trans (mem_fibers_part g a b).symm)

theorem subsingleton_range_iff_fibers_eq_top :
    (Set.range f).Subsingleton ↔ fibers f = ⊤ := by
  have htop (a : ι) :
      (⊤ : Finpartition (Finset.univ : Finset ι)).part a = Finset.univ :=
    Finset.mem_singleton.mp (Finpartition.parts_top_subset _
      (Finpartition.part_mem _ |>.2 (Finset.mem_univ a)))
  constructor
  · intro h
    refine Finpartition.eq_of_part_eq_on _ _ fun a _ => ?_
    rw [htop, Finset.eq_univ_iff_forall]
    exact fun b => (mem_fibers_part f a b).2 (h ⟨a, rfl⟩ ⟨b, rfl⟩)
  · rintro h _ ⟨a, rfl⟩ _ ⟨b, rfl⟩
    rw [← mem_fibers_part f, h, htop]
    exact Finset.mem_univ _

theorem subsingleton_range_iff_fibers_parts_card_eq_one [Nonempty ι] :
    (Set.range f).Subsingleton ↔ (fibers f).parts.card = 1 := by
  rw [subsingleton_range_iff_fibers_eq_top,
    (fibers f).parts_card_eq_one_iff_parts_eq_singleton,
    Finpartition.ext_iff,
    (Finpartition.parts_nonempty _ Finset.univ_nonempty.ne_empty).subset_singleton_iff.mp
      (Finpartition.parts_top_subset _)]

variable [Fintype α] [DecidableEq α]

/-- Taking preimages identifies the two families of fibers when the composite
has the same range as the original map. The reverse inclusion is automatic. -/
noncomputable def fiberPartsEquivAlong (q : α → β) (f : ι → α)
    (h : Set.range q ⊆ Set.range (q ∘ f)) :
    (fibers q).parts ≃ (fibers (q ∘ f)).parts := by
  classical
  let pre (B : Finset α) := Finset.univ.filter fun i => f i ∈ B
  have hit (B : (fibers q).parts) : ∃ i, f i ∈ B.val := by
    obtain ⟨v, -, hv⟩ := (fibers q).part_surjOn B.2
    obtain ⟨i, hi⟩ := h ⟨v, rfl⟩
    exact ⟨i, hv ▸ (mem_fibers_part q v (f i)).2 hi.symm⟩
  have part (i : ι) : pre ((fibers q).part (f i)) = (fibers (q ∘ f)).part i := by
    ext j
    simp [pre, mem_fibers_part]
  refine Equiv.ofBijective (fun B => ⟨pre B.1, ?_⟩) ⟨?_, ?_⟩
  · obtain ⟨i, hi⟩ := hit B
    rw [← ((fibers q).part_eq_iff_mem B.2).2 hi, part]
    exact Finpartition.part_mem _ |>.2 (Finset.mem_univ i)
  · intro B C he
    obtain ⟨i, hi⟩ := hit B
    refine Subtype.ext ((fibers q).eq_of_mem_parts B.2 C.2 hi ?_)
    have hpre : pre B.1 = pre C.1 := congrArg Subtype.val he
    simpa [pre] using (show i ∈ pre C.1 by rw [← hpre]; simp [pre, hi])
  · intro P
    obtain ⟨i, -, hi⟩ := (fibers (q ∘ f)).part_surjOn P.2
    exact ⟨⟨_, (fibers q).part_mem.2 (Finset.mem_univ (f i))⟩, Subtype.ext ((part i).trans hi)⟩

@[simp]
theorem mem_fiberPartsEquivAlong (q : α → β) (f : ι → α)
    (h : Set.range q ⊆ Set.range (q ∘ f))
    (B : (fibers q).parts) (i : ι) :
    i ∈ (fiberPartsEquivAlong q f h B).val ↔ f i ∈ B.val := by
  change i ∈ (Finset.univ.filter fun j => f j ∈ B.val) ↔ _
  simp

/-- Pullback along the left injection selects the left summand of each block. -/
@[simp]
theorem fiberPartsEquivAlong_inl {E I : Type*} [Fintype E] [Fintype I]
    [DecidableEq E] [DecidableEq I] (q : E ⊕ I → β)
    (h : Set.range q ⊆ Set.range (q ∘ Sum.inl))
    (B : (fibers q).parts) :
    (fiberPartsEquivAlong q Sum.inl h B).val = B.val.toLeft := by
  ext i
  rw [mem_fiberPartsEquivAlong, Finset.mem_toLeft]

end Fibers

section Sum

variable {α β γ : Type*} [Fintype α] [DecidableEq α]
  (π : Finpartition (Finset.univ : Finset α)) (owner : β → π.parts)

/-- Extend the block projection on the left summand by any labelling of the right. -/
noncomputable def extendPart : α ⊕ β → π.parts :=
  Sum.elim (fun e => ⟨π.part e, π.part_mem.2 (Finset.mem_univ e)⟩) owner

variable [Fintype β] [DecidableEq β]

/-- A block of the extended partition is determined by its left projection. -/
theorem mem_iff_extendPart (P : Finpartition (Finset.univ : Finset (α ⊕ β)))
    (hpart : P = fibers (π.extendPart owner))
    (C : P.parts) (B : π.parts) (hB : C.1.toLeft = B.1)
    (v : α ⊕ β) :
    v ∈ C.1 ↔ π.extendPart owner v = B := by
  obtain ⟨e, he⟩ := π.nonempty_of_mem_parts B.2
  have hCe : Sum.inl e ∈ C.1 := Finset.mem_toLeft.mp (hB.symm ▸ he)
  have howner : π.extendPart owner (.inl e) = B :=
    Subtype.ext ((π.part_eq_iff_mem B.2).2 he)
  rw [← P.part_eq_of_mem C.2 hCe, hpart, mem_fibers_part,
    howner, eq_comm]

/-- A fiber partition extends the prescribed labels exactly when its restriction
to the left is the given partition and every right point meets its assigned block. -/
theorem fibers_eq_extendPart_iff (q : α ⊕ β → γ) :
    fibers q = fibers (π.extendPart owner) ↔
      fibers (q ∘ Sum.inl) = π ∧
      ∀ v, ((fibers q).part (.inr v)).toLeft = (owner v).1 := by
  have left (e : α) : (fibers (q ∘ Sum.inl)).part e =
      ((fibers q).part (.inl e)).toLeft := by
    ext b
    simp only [Finset.mem_toLeft, mem_fibers_part, Function.comp_apply]
  constructor
  · intro h
    have proj (v : α ⊕ β) :
        ((fibers q).part v).toLeft = (π.extendPart owner v).1 := by
      ext e
      rw [Finset.mem_toLeft, h, mem_fibers_part,
        eq_comm, Subtype.ext_iff]
      exact π.part_eq_iff_mem (π.extendPart owner v).2
    refine ⟨Finpartition.eq_of_part_eq_on _ _ fun e _ => ?_, fun v => proj (.inr v)⟩
    rw [left, proj]
    rfl
  · rintro ⟨hext, hint⟩
    have proj (v : α ⊕ β) :
        ((fibers q).part v).toLeft = (π.extendPart owner v).1 := by
      cases v with
      | inl e => rw [← left, hext]; rfl
      | inr i => exact hint i
    refine Finpartition.eq_of_part_eq_on _ _ fun v _ => ?_
    ext w
    rw [mem_fibers_part (π.extendPart owner), Subtype.ext_iff, ← proj v, ← proj w]
    rw [← (fibers q).part_eq_iff_mem ((fibers q).part_mem.2 (Finset.mem_univ v)), eq_comm]
    refine ⟨congrArg Finset.toLeft, fun h => ?_⟩
    have hn := π.nonempty_of_mem_parts (π.extendPart owner v).2
    rw [← proj v] at hn
    obtain ⟨e, he⟩ := hn
    exact (fibers q).eq_of_mem_parts ((fibers q).part_mem.2 (Finset.mem_univ v))
      ((fibers q).part_mem.2 (Finset.mem_univ w)) (Finset.mem_toLeft.mp he)
      (Finset.mem_toLeft.mp (h ▸ he))

end Sum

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

variable [Fintype α]

/-- Transport a partition to an equivalent finite support. The inverse groups
indices by the block of their image. -/
noncomputable def reindexUnivEquiv
    (S : Finset β) (e : α ≃ ↥S) :
    Finpartition (Finset.univ : Finset α) ≃ Finpartition S := by
  classical
  let emb : α ↪ β :=
    ⟨fun i => (e i).1, fun i j hij => e.injective (Subtype.ext hij)⟩
  let part := (Finset.mapEmbedding emb).toEmbedding
  let forward (π : Finpartition (Finset.univ : Finset α)) : Finpartition S := by
    refine ofExistsUnique (π.parts.map part) ?_ ?_ ?_
    · intro B hB x hx
      obtain ⟨A, _, rfl⟩ := Finset.mem_map.mp hB
      obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp hx
      exact (e i).2
    · intro x hx
      obtain ⟨i, hi⟩ := e.surjective ⟨x, hx⟩
      rw [← show emb i = x from congrArg Subtype.val hi]
      obtain ⟨A, ⟨hA, hiA⟩, hu⟩ := π.existsUnique_mem (Finset.mem_univ i)
      refine ⟨part A, ⟨Finset.mem_map.mpr ⟨A, hA, rfl⟩, Finset.mem_map.mpr ⟨i, hiA, rfl⟩⟩, ?_⟩
      rintro B ⟨hB, hxB⟩
      obtain ⟨C, hC, rfl⟩ := Finset.mem_map.mp hB
      exact congrArg part (hu C ⟨hC, (Finset.mem_map' emb).mp hxB⟩)
    · intro h
      obtain ⟨B, hB, he⟩ := Finset.mem_map.mp h
      exact π.ne_empty hB (Finset.map_eq_empty.mp he)
  let backward (σ : Finpartition S) := fibers (fun i => σ.part (emb i))
  have hf (π : Finpartition (Finset.univ : Finset α)) (i : α) :
      (forward π).part (emb i) = (π.part i).map emb :=
    (forward π).part_eq_of_mem
      (Finset.mem_map.mpr ⟨π.part i, π.part_mem.mpr (Finset.mem_univ i), rfl⟩)
      (Finset.mem_map.mpr ⟨i, π.mem_part (Finset.mem_univ i), rfl⟩)
  refine ⟨forward, backward, ?_, ?_⟩
  · intro π
    refine eq_of_part_eq_on _ _ fun i hi => ?_
    ext j
    unfold backward
    rw [mem_fibers_part, hf, hf, (Finset.map_injective emb).eq_iff,
      π.mem_part_iff_part_eq_part (Finset.mem_univ j) hi, eq_comm]
  · intro σ
    refine eq_of_part_eq_on _ _ fun x hx => ?_
    obtain ⟨i, hi⟩ := e.surjective ⟨x, hx⟩
    rw [← show emb i = x from congrArg Subtype.val hi, hf]
    have hmem (a : α) : emb a ∈ S := (e a).2
    have hb (j : α) : j ∈ (backward σ).part i ↔ emb j ∈ σ.part (emb i) := by
      unfold backward
      rw [mem_fibers_part, σ.mem_part_iff_part_eq_part (hmem j) (hmem i), eq_comm]
    ext y
    simp only [Finset.mem_map, hb]
    constructor
    · rintro ⟨j, hj, rfl⟩
      exact hj
    · intro hy
      obtain ⟨j, hj⟩ := e.surjective ⟨y, σ.le (σ.part_mem.mpr (hmem i)) hy⟩
      have hjy : emb j = y := congrArg Subtype.val hj
      exact ⟨j, hjy.symm ▸ hy, hjy⟩

/-- A bijection of supports transports partitions without an ambient embedding. -/
noncomputable def reindexSupportEquiv {s : Finset α} {t : Finset β} (e : ↥s ≃ ↥t) :
    Finpartition s ≃ Finpartition t :=
  (reindexUnivEquiv s (Equiv.refl ↥s)).symm.trans (reindexUnivEquiv t e)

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
