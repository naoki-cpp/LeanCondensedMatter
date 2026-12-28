import LeanCondensedMatter.Math.Combinatorics.Cumulant.Product
import LeanCondensedMatter.Math.Combinatorics.SetPartition.GraphComponents

set_option linter.style.header false

/-!
# Connectivity after grouping source vertices

A finite marked-component partition is joined with the source grouping;
internal vertices and all paths through them remain in the graph.
-/

namespace Finpartition

private theorem le_iff_mem_part_imp {α : Type*} [DecidableEq α] [Fintype α]
    (P Q : Finpartition (Finset.univ : Finset α)) :
    P ≤ Q ↔ ∀ a b, b ∈ P.part a → b ∈ Q.part a := by
  constructor
  · intro h a b hb
    obtain ⟨B, hB, hle⟩ := h (P.part_mem.mpr (Finset.mem_univ a))
    rw [Q.part_eq_of_mem hB (hle (P.mem_part (Finset.mem_univ a)))]
    exact hle hb
  · intro h B hB
    obtain ⟨a, ha⟩ := P.nonempty_of_mem_parts hB
    exact ⟨Q.part a, Q.part_mem.mpr (Finset.mem_univ a), fun b hb =>
      h a b ((P.part_eq_of_mem hB ha).symm ▸ hb)⟩

end Finpartition

namespace SimpleGraph

open scoped Finpartition

private theorem reachable_map_of_reachable {V W : Type*} {G : SimpleGraph V}
    (f : V → W) {a b : V} (hab : G.Reachable a b) :
    (G.map f).Reachable (f a) (f b) := by
  classical
  obtain ⟨p⟩ := hab
  induction p with
  | nil => rfl
  | @cons x y _ h _ ih =>
    by_cases hxy : f x = f y
    · simpa only [hxy] using ih
    · exact (map_adj_apply' h hxy).reachable.trans ih

private theorem eq_of_reachable_of_adj {V W : Type*} {G : SimpleGraph V} (f : V → W)
    (h : ∀ a b, G.Adj a b → f a = f b) {x y : V} (hxy : G.Reachable x y) :
    f x = f y := by
  obtain ⟨p⟩ := hxy
  induction p with
  | nil => rfl
  | cons he _ ih => exact (h _ _ he).trans ih

/-- Group the marked vertices, leaving other vertices untouched. When every original
component meets a mark and every group is represented, the quotient graph is
preconnected precisely when the original marked-component partition and the
grouping have no proper common coarsening. -/
theorem map_inl_preconnected_iff_connectedOver {E I B : Type*} [Fintype E] [DecidableEq E]
    (G : SimpleGraph (E ⊕ I)) (group : E → B) (hs : Function.Surjective group)
    (hv : Function.Surjective (G.connectedComponentMk ∘ Sum.inl)) :
    (G.map (Sum.map group id)).Preconnected ↔
      G.componentPartitionAlong Sum.inl ⊔ Finpartition.fibers group = ⊤ := by
  classical
  let f : E ⊕ I → B ⊕ I := Sum.map group id
  let H := G.map f
  let mark : E → B ⊕ I := fun e => .inl (group e)
  have cover := (G.surjective_componentMk_comp_iff Sum.inl).mp hv
  have image (x : B ⊕ I) : ∃ a, H.Reachable (mark a) x := by
    cases x with
    | inl b =>
      obtain ⟨a, rfl⟩ := hs b
      exact ⟨a, .refl _⟩
    | inr i =>
      obtain ⟨a, h⟩ := cover (.inr i)
      exact ⟨a, reachable_map_of_reachable f h⟩
  constructor
  · intro h
    let σ := G.componentPartitionAlong Sum.inl ⊔ Finpartition.fibers group
    have hπ : G.componentPartitionAlong Sum.inl ≤ σ := le_sup_left
    have hρ : Finpartition.fibers group ≤ σ := le_sup_right
    change σ = ⊤
    choose anchor ha using cover
    have same {a b : E} (p : G.Reachable (.inl a) (.inl b)) : σ.part a = σ.part b :=
      ((σ.mem_part_iff_part_eq_part (Finset.mem_univ _) (Finset.mem_univ _)).mp
        ((Finpartition.le_iff_mem_part_imp _ _).mp hπ a b
          ((G.mem_componentPartitionAlong_part Sum.inl a b).mpr p))).symm
    have fiber {a b : E} (p : group a = group b) : σ.part a = σ.part b :=
      ((σ.mem_part_iff_part_eq_part (Finset.mem_univ _) (Finset.mem_univ _)).mp
        ((Finpartition.le_iff_mem_part_imp _ _).mp hρ a b
          ((Finpartition.mem_fibers_part group a b).mpr p))).symm
    let c : B ⊕ I → Finset E := Sum.elim (fun b => σ.part ((hs b).choose))
      (fun i => σ.part (anchor (.inr i)))
    have pull (v : E ⊕ I) : c (f v) = σ.part (anchor v) := by
      cases v with
      | inl a =>
        exact (fiber (hs (group a)).choose_spec).trans (same (ha (.inl a)).symm)
      | inr i => rfl
    have hedge (x y) (p : H.Adj x y) : c x = c y := by
      obtain ⟨_, u, v, huv, rfl, rfl⟩ := p
      rw [pull, pull]
      exact same ((ha u).trans (huv.reachable.trans (ha v).symm))
    apply top_unique
    apply (Finpartition.le_iff_mem_part_imp _ _).mpr
    intro a b _
    apply (σ.mem_part_iff_part_eq_part (Finset.mem_univ _) (Finset.mem_univ _)).mpr
    have hc := eq_of_reachable_of_adj c hedge (h (mark b) (mark a))
    exact (fiber (hs (group b)).choose_spec).symm.trans
      (hc.trans (fiber (hs (group a)).choose_spec))
  · intro h
    let τ := H.componentPartitionAlong mark
    have hτ : τ = ⊤ := by
      apply top_unique
      rw [← h]
      apply sup_le
      · apply (Finpartition.le_iff_mem_part_imp _ _).mpr
        intro a b p
        exact (H.mem_componentPartitionAlong_part mark a b).mpr
          (reachable_map_of_reachable f ((G.mem_componentPartitionAlong_part Sum.inl a b).mp p))
      · apply (Finpartition.le_iff_mem_part_imp _ _).mpr
        intro a b p
        apply (H.mem_componentPartitionAlong_part mark a b).mpr
        have hg := (Finpartition.mem_fibers_part group a b).mp p
        simp only [mark, hg, Reachable.refl]
    have hm := (Finpartition.subsingleton_range_iff_fibers_eq_top (H.connectedComponentMk ∘ mark)).mpr hτ
    intro x y
    obtain ⟨a, ha⟩ := image x
    obtain ⟨b, hb⟩ := image y
    exact ha.symm.trans (((H.subsingleton_range_componentMk_iff mark).mp hm a b).trans hb)
end SimpleGraph
