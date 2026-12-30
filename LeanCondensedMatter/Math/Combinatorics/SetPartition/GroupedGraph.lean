import LeanCondensedMatter.Math.Combinatorics.SetPartition.Coarsening
import Mathlib.Logic.Function.Basic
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

/-- A fiber partition refines a partition exactly when its part map factors through
the function defining the fibers. -/
theorem fibers_le_iff_factorsThrough {E T : Type*} [Fintype E] [DecidableEq E]
    (q : E → T) (P : Finpartition (Finset.univ : Finset E)) :
    fibers q ≤ P ↔ Function.FactorsThrough P.part q := by
  rw [le_iff_mem_part_imp]
  simp only [mem_fibers_part, P.mem_part_iff_part_eq_part (Finset.mem_univ _) (Finset.mem_univ _)]
  exact ⟨fun h _ _ e => (h _ _ e).symm, fun h _ _ e => (h e).symm⟩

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

/-- Identifying marked vertices joins their component partition with the grouping.
The pullback to the marks ignores unused groups and components without marks. -/
theorem componentPartitionAlong_map_inl {E I B : Type*} [Fintype E] [DecidableEq E]
    (G : SimpleGraph (E ⊕ I)) (group : E → B) :
    (G.map (Sum.map group id)).componentPartitionAlong (Sum.inl ∘ group) =
      G.componentPartitionAlong Sum.inl ⊔ Finpartition.fibers group := by
  classical
  let f : E ⊕ I → B ⊕ I := Sum.map group id
  let H := G.map f
  let mark : E → B ⊕ I := Sum.inl ∘ group
  let σ := G.componentPartitionAlong Sum.inl ⊔ Finpartition.fibers group
  apply le_antisymm
  · obtain ⟨onComp, hc⟩ := (Function.factorsThrough_iff σ.part).mp
      ((Finpartition.fibers_le_iff_factorsThrough (G.connectedComponentMk ∘ Sum.inl) σ).mp le_sup_left)
    obtain ⟨onGroup, hg⟩ := (Function.factorsThrough_iff σ.part).mp
      ((Finpartition.fibers_le_iff_factorsThrough group σ).mp le_sup_right)
    let c : B ⊕ I → Finset E := Sum.elim onGroup (fun i => onComp (G.connectedComponentMk (.inr i)))
    have pull (v : E ⊕ I) : c (f v) = onComp (G.connectedComponentMk v) := by
      cases v with
      | inl a => exact (congrFun hg a).symm.trans (congrFun hc a)
      | inr i => rfl
    have hedge (x y) (h : H.Adj x y) : c x = c y := by
      obtain ⟨_, u, v, huv, rfl, rfl⟩ := h
      rw [pull, pull, ConnectedComponent.eq.mpr huv.reachable]
    apply (Finpartition.fibers_le_iff_factorsThrough (H.connectedComponentMk ∘ mark) σ).mpr
    intro a b h
    exact (congrFun hg a).trans ((eq_of_reachable_of_adj c hedge
      (show H.Reachable (mark a) (mark b) from ConnectedComponent.eq.mp h)).trans (congrFun hg b).symm)
  · apply sup_le
    · apply (Finpartition.le_iff_mem_part_imp _ _).mpr
      intro a b p
      exact (H.mem_componentPartitionAlong_part mark a b).mpr
        (reachable_map_of_reachable f ((G.mem_componentPartitionAlong_part Sum.inl a b).mp p))
    · apply (Finpartition.le_iff_mem_part_imp _ _).mpr
      intro a b p
      apply (H.mem_componentPartitionAlong_part mark a b).mpr
      have hg := (Finpartition.mem_fibers_part group a b).mp p
      simp only [mark, Function.comp_apply, hg, Reachable.refl]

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
  rw [← G.componentPartitionAlong_map_inl group]
  change H.Preconnected ↔ Finpartition.fibers (H.connectedComponentMk ∘ mark) = ⊤
  rw [← Finpartition.subsingleton_range_iff_fibers_eq_top, H.subsingleton_range_componentMk_iff mark]
  refine ⟨fun h _ _ => h _ _, fun h x y => ?_⟩
  obtain ⟨a, ha⟩ := image x
  obtain ⟨b, hb⟩ := image y
  exact ha.symm.trans ((h a b).trans hb)

end SimpleGraph
