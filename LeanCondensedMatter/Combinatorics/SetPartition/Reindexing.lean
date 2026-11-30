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
  let part : Finset α → Finset β :=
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
    exact hCT.symm.trans (congrArg part (π.eq_of_mem_parts hC hB hiC hiB))
  · intro hEmpty
    obtain ⟨B, hB, hBEmpty⟩ := Finset.mem_image.mp hEmpty
    obtain ⟨i, hiB⟩ := π.nonempty_of_mem_parts hB
    have hi : (e i).1 ∈ part B := Finset.mem_map.mpr ⟨i, hiB, rfl⟩
    rw [hBEmpty] at hi
    simpa using hi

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
    constructor
    · intro hi
      obtain ⟨j, hj, hji⟩ := Finset.mem_map.mp (Finset.mem_filter.mp hi).2
      have h : j = i := emb.injective hji
      simpa [h] using hj
    · intro hi
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, Finset.mem_map.mpr ⟨i, hi, rfl⟩⟩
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
    change (π.parts.image f).image g = π.parts
    rw [Finset.image_image]
    exact (Finset.image_congr (g := id) (fun B _ => hgf B)).trans Finset.image_id
  · intro σ
    apply Finpartition.ext
    change (σ.parts.image g).image f = σ.parts
    rw [Finset.image_image]
    exact (Finset.image_congr (g := id) (fun T hT => hfg T (σ.le hT))).trans Finset.image_id

/-- The induced equivalence between the individual block families. -/
noncomputable def reindexUnivPartsEquiv
    (S : Finset β) (e : α ≃ ↥S)
    (π : Finpartition (Finset.univ : Finset α)) :
    π.parts ≃ (reindexUnivEquiv S e π).parts := by
  classical
  let emb : α ↪ β :=
    ⟨fun i => (e i).1, fun i j hij => e.injective (Subtype.ext hij)⟩
  let σ := reindexUnivEquiv S e π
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

end Finpartition
