import LeanCondensedMatter.Math.Combinatorics.SetPartition.GraphComponents
import Mathlib.Order.Setoid.Basic

/-!
# Reachability along a family of vertices

The vertices in the family are marked, not induced: paths may pass through unmarked vertices.
No injectivity or surjectivity of the marking is needed.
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

end Finpartition

namespace SimpleGraph

variable {V ι : Type*} (G : SimpleGraph V) (f : ι → V)

/-- All marked vertices are mutually reachable in the ambient graph. -/
def PairwiseReachable : Prop := ∀ a b, G.Reachable (f a) (f b)

theorem pairwiseReachable_iff_anchor (a : ι) :
    G.PairwiseReachable f ↔ ∀ b, G.Reachable (f a) (f b) :=
  ⟨fun h => h a, fun h u v => (h u).symm.trans (h v)⟩

/-- The marked vertices hit every connected component precisely when every vertex is reachable
from some marked vertex. -/
theorem surjective_componentMk_comp_iff :
    Function.Surjective (G.connectedComponentMk ∘ f) ↔ ∀ v, ∃ a, G.Reachable (f a) v := by
  unfold Function.Surjective
  rw [ConnectedComponent.forall]
  simp only [Function.comp_apply, ConnectedComponent.eq]

theorem preconnected_iff_surjective_and_pairwiseReachable [Nonempty ι] :
    G.Preconnected ↔ Function.Surjective (G.connectedComponentMk ∘ f) ∧ G.PairwiseReachable f := by
  rw [surjective_componentMk_comp_iff]
  constructor
  · exact fun h => ⟨fun _ => ⟨Classical.choice ‹Nonempty ι›, h _ _⟩, fun _ _ => h _ _⟩
  · rintro ⟨h, h'⟩ x y
    obtain ⟨a, ha⟩ := h x
    obtain ⟨b, hb⟩ := h y
    exact ha.symm.trans ((h' a b).trans hb)

section Partition

variable [Fintype ι] [DecidableEq ι]

open Classical in
/-- The pullback of the ambient reachability relation along the marking. -/
noncomputable def componentPartitionAlong : Finpartition (Finset.univ : Finset ι) :=
  Finpartition.ofSetoid (G.reachableSetoid.comap f)

theorem mem_componentPartitionAlong_part (a b : ι) :
    b ∈ (G.componentPartitionAlong f).part a ↔ G.Reachable (f a) (f b) := by
  classical
  exact Finpartition.mem_part_ofSetoid_iff_rel

/-- Transport the partition through a graph isomorphism commuting with the marking. -/
theorem Iso.componentPartitionAlong_eq {W : Type*} {H : SimpleGraph W}
    {G : SimpleGraph V} {f : ι → V} {g : ι → W} (φ : G ≃g H)
    (h : ∀ a, φ (f a) = g a) : H.componentPartitionAlong g = G.componentPartitionAlong f := by
  refine Finpartition.eq_of_part_eq_on _ _ fun a _ => ?_
  ext b
  rw [mem_componentPartitionAlong_part, mem_componentPartitionAlong_part]
  simpa only [h] using (Iso.reachable_iff (φ := φ) (u := f a) (v := f b))

theorem pairwiseReachable_iff_componentPartitionAlong_eq_top :
    G.PairwiseReachable f ↔ G.componentPartitionAlong f = ⊤ := by
  have htop (a : ι) :
      (⊤ : Finpartition (Finset.univ : Finset ι)).part a = Finset.univ :=
    Finset.mem_singleton.mp (Finpartition.parts_top_subset _
      (Finpartition.part_mem _ |>.2 (Finset.mem_univ a)))
  constructor
  · intro h
    refine Finpartition.eq_of_part_eq_on _ _ fun a _ => ?_
    rw [htop, Finset.eq_univ_iff_forall]
    exact fun b => (mem_componentPartitionAlong_part G f a b).2 (h a b)
  · intro h a b
    rw [← mem_componentPartitionAlong_part, h, htop]
    exact Finset.mem_univ _


theorem pairwiseReachable_iff_parts_card_eq_one [Nonempty ι] :
    G.PairwiseReachable f ↔ (G.componentPartitionAlong f).parts.card = 1 := by
  rw [pairwiseReachable_iff_componentPartitionAlong_eq_top,
    (G.componentPartitionAlong f).parts_card_eq_one_iff_parts_eq_singleton,
    Finpartition.ext_iff,
    (Finpartition.parts_nonempty _ Finset.univ_nonempty.ne_empty).subset_singleton_iff.mp
      (Finpartition.parts_top_subset _)]

end Partition

/-- Compare a component partition with any assignment of vertices to fibers. -/
theorem componentPartition_eq_fibers_iff {α : Type*} [Fintype V] [DecidableEq V] (owner : V → α) :
    G.componentPartition = Finpartition.fibers owner ↔
      ∀ a b, G.Reachable a b ↔ owner a = owner b := by
  have memPart (a b) : b ∈ G.componentPartition.part a ↔ G.Reachable a b :=
    (G.mem_componentBlock a b).trans G.reachable_comm
  constructor
  · intro h a b
    rw [← memPart, h, Finpartition.mem_fibers_part]
  · intro h
    exact Finpartition.eq_of_part_eq_on _ _ fun a _ => Finset.ext fun b =>
      (memPart a b).trans ((h a b).trans (Finpartition.mem_fibers_part owner a b).symm)

section SupportedParts

variable [Fintype V] [DecidableEq V] [Fintype ι]

/-- The part containing a given vertex, as an index of the component partition. -/
noncomputable def componentPart (v : V) : G.componentPartition.parts :=
  ⟨G.componentBlock v, G.componentBlock_mem_componentPartition v⟩

open Classical in
/-- Components hit by the family of marked vertices. -/
noncomputable def markedComponentParts : Finset G.componentPartition.parts :=
  Finset.univ.image fun a => G.componentPart (f a)

theorem mem_markedComponentParts (B : G.componentPartition.parts) :
    B ∈ G.markedComponentParts f ↔ ∃ a, f a ∈ B.val := by
  classical
  simp only [markedComponentParts, Finset.mem_image, Finset.mem_univ, true_and,
    Subtype.ext_iff, componentPart, G.componentBlock_eq_iff_mem B.2]

theorem pairwiseReachable_iff_markedComponentParts_eq_singleton (a : ι) :
    G.PairwiseReachable f ↔ G.markedComponentParts f = {G.componentPart (f a)} := by
  classical
  rw [pairwiseReachable_iff_anchor G f a, markedComponentParts, Finset.eq_singleton_iff_unique_mem]
  refine ⟨fun h => ⟨Finset.mem_image_of_mem _ (Finset.mem_univ a), ?_⟩, ?_⟩
  · intro B hB
    obtain ⟨e, -, rfl⟩ := Finset.mem_image.mp hB
    exact Subtype.ext (G.componentBlock_eq_of_reachable (h e).symm)
  · intro h e
    exact (G.componentBlock_eq_iff_reachable _ _).1
      (congrArg Subtype.val (h.2 _ (Finset.mem_image_of_mem _ (Finset.mem_univ e)))).symm

end SupportedParts

end SimpleGraph
