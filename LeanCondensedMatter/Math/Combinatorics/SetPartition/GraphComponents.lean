import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import LeanCondensedMatter.Math.Combinatorics.SetPartition.Reindexing
import Mathlib.Combinatorics.SimpleGraph.Sum
import Mathlib.Combinatorics.SimpleGraph.Operations
import Mathlib.Data.Finset.Sum

set_option linter.style.header false

/-!
# Connected-component partitions of finite simple graphs

This module exposes the finite partition determined by graph reachability. It provides both the
ordinary partition of a finite vertex type and an ambient-finset view for graphs whose vertex type
is a subtype `↥s`. Marked families instead pull back reachability in the ambient graph,
retaining paths through unmarked vertices. The module also provides graph-sum reachability lemmas.
-/

namespace SimpleGraph

variable {V : Type*}

/-- Adding an edge between already reachable vertices does not alter graph reachability.
-/
theorem reachable_sup_edge_of_reachable
    (G : SimpleGraph V) (a b : V)
    (hab : G.Reachable a b) {u v : V}
    (h : (G ⊔ SimpleGraph.edge a b).Reachable u v) :
    G.Reachable u v := by
  obtain ⟨p⟩ := h
  induction p with
  | nil => rfl
  | @cons x y _ hxy _ ih =>
    refine Reachable.trans ?_ ih
    rcases (SimpleGraph.sup_adj G (SimpleGraph.edge a b) x y).1 hxy with hG | hEdge
    · exact hG.reachable
    · rcases ((SimpleGraph.edge_adj a b x y).1 hEdge).1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hab
      · exact hab.symm

/-- A path in a subgraph can avoid an edge when both endpoints of the path
are disconnected from one endpoint of that edge after its deletion in the
ambient graph. -/
theorem reachable_inf_deleteEdge_of_not_reachable
    (G H : SimpleGraph V) (hle : H ≤ G) (a b u v : V)
    (h : H.Reachable u v)
    (hu : ¬ (G.deleteEdges {s(a, b)}).Reachable u b)
    (hv : ¬ (G.deleteEdges {s(a, b)}).Reachable v b) :
    (H ⊓ G.deleteEdges {s(a, b)}).Reachable u v := by
  classical
  have hdrop : H.deleteEdges {s(a, b)} ≤ G.deleteEdges {s(a, b)} :=
    SimpleGraph.deleteEdges_mono hle
  obtain ⟨p, hp⟩ := h.exists_isPath
  have hnot : s(a, b) ∉ p.edges :=
    hp.isTrail.notMem_edges_of_not_reachable
      (fun hr => hu (SimpleGraph.Reachable.mono hdrop hr))
      (fun hr => hv (SimpleGraph.Reachable.mono hdrop hr))
  have hr : (H.deleteEdges {s(a, b)}).Reachable u v :=
    (SimpleGraph.reachable_deleteEdges_iff_exists_walk).2 ⟨p, hnot⟩
  exact hr.mono (le_inf (SimpleGraph.deleteEdges_le _) hdrop)

/-- If edges preserve the index of a dependent fiber decomposition and each fiber is
internally reachable, reachability is exactly equality of fiber indices. -/
theorem reachable_iff_same_fiber
    {ι : Type*} {W : ι → Type*} (G : SimpleGraph V)
    (e : V ≃ (Σ i, W i))
    (hAdj : ∀ a b, G.Adj a b → (e a).1 = (e b).1)
    (hwithin : ∀ i (u v : W i), G.Reachable (e.symm ⟨i, u⟩) (e.symm ⟨i, v⟩))
    (a b : V) :
    G.Reachable a b ↔ (e a).1 = (e b).1 := by
  constructor
  · rintro ⟨p⟩
    induction p with
    | nil => rfl
    | cons h _ ih => exact (hAdj _ _ h).trans ih
  · intro h
    obtain ⟨⟨i, u⟩, rfl⟩ := e.symm.surjective a
    obtain ⟨⟨j, v⟩, rfl⟩ := e.symm.surjective b
    simp only [Equiv.apply_symm_apply] at h
    subst j
    exact hwithin i u v

/-- Reachability in the image of an injective, adjacency-reflecting map lifts to the
domain graph when the image is closed under taking adjacent vertices. -/
theorem reachable_of_closed_image
    {W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (f : V → W) (hf : Function.Injective f)
    (hreflect : ∀ a b, H.Adj (f a) (f b) → G.Adj a b)
    (hclosed : ∀ a z, H.Adj (f a) z → ∃ b, z = f b)
    {u v : V} (h : H.Reachable (f u) (f v)) : G.Reachable u v := by
  obtain ⟨p⟩ := h
  generalize hx : f u = x, hy : f v = y at p
  induction p generalizing u v with
  | nil => rw [hf (hx.trans hy.symm)]
  | @cons _ z _ haz _ ih =>
    subst_vars
    obtain ⟨w, rfl⟩ := hclosed u z haz
    exact (hreflect u w haz).reachable.trans (ih rfl rfl)

/-- Reachability between right-side vertices of a graph sum is exactly reachability
inside the right summand. -/
theorem reachable_sum_inr_iff
    {W : Type*} (G : SimpleGraph V) (H : SimpleGraph W) (x y : W) :
    (G ⊕g H).Reachable (Sum.inr x) (Sum.inr y) ↔ H.Reachable x y := by
  refine ⟨reachable_of_closed_image (G := H) (H := G ⊕g H)
    Sum.inr (fun _ _ he => Sum.inr.inj he) (fun _ _ ha => SimpleGraph.sum_adj_inr.1 ha) ?_,
    fun hr => hr.map SimpleGraph.Embedding.sumInr.toHom⟩
  rintro a (b | b) ha
  · exact False.elim (SimpleGraph.not_adj_sum_inl_inr b a ha.symm)
  · exact ⟨b, rfl⟩

/-- Reachability between left-side vertices of a graph sum is exactly reachability
inside the left summand. -/
theorem reachable_sum_inl_iff
    {W : Type*} (G : SimpleGraph V) (H : SimpleGraph W) (x y : V) :
    (G ⊕g H).Reachable (Sum.inl x) (Sum.inl y) ↔ G.Reachable x y := by
  simpa [SimpleGraph.Iso.sumComm] using
    ((SimpleGraph.Iso.reachable_iff
      (φ := SimpleGraph.Iso.sumComm (G := G) (H := H))
      (u := Sum.inl x) (v := Sum.inl y)).symm.trans
        (SimpleGraph.reachable_sum_inr_iff H G x y))

section Pullback

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

open Classical in
/-- The pullback of the ambient reachability relation along the marking. -/
noncomputable def componentPartitionAlong (G : SimpleGraph V) (f : ι → V) : Finpartition (Finset.univ : Finset ι) :=
  Finpartition.ofSetoid (G.reachableSetoid.comap f)

theorem mem_componentPartitionAlong_part (G : SimpleGraph V) (f : ι → V) (a b : ι) :
    b ∈ (G.componentPartitionAlong f).part a ↔ G.Reachable (f a) (f b) := by
  classical
  exact Finpartition.mem_part_ofSetoid_iff_rel

end Pullback

section FiniteComponents

variable [DecidableEq V]

/-- The partition of a finite graph's vertex type into connected components. -/
noncomputable def componentPartition [Fintype V] (G : SimpleGraph V) :
    Finpartition (Finset.univ : Finset V) :=
  G.componentPartitionAlong id

open Classical in
/-- The connected-component block containing `v`. -/
noncomputable def componentBlock [Fintype V] (G : SimpleGraph V) (v : V) : Finset V :=
  G.componentPartition.part v

/-- Membership in a connected-component block is graph reachability. -/
theorem mem_componentBlock [Fintype V] (G : SimpleGraph V) (v w : V) :
    w ∈ G.componentBlock v ↔ G.Reachable w v :=
  (G.mem_componentPartitionAlong_part id v w).trans G.reachable_comm

@[simp]
theorem self_mem_componentBlock [Fintype V] (G : SimpleGraph V) (v : V) :
    v ∈ G.componentBlock v :=
  (G.mem_componentBlock v v).2 (Reachable.refl _)

/-- Every connected-component block occurs as a part of the component partition. -/
theorem componentBlock_mem_componentPartition [Fintype V] (G : SimpleGraph V) (v : V) :
    G.componentBlock v ∈ G.componentPartition.parts := by
  change G.componentPartition.part v ∈ G.componentPartition.parts
  exact G.componentPartition.part_mem.2 (Finset.mem_univ v)

/-- Two component blocks are equal exactly when their base vertices are reachable. -/
theorem componentBlock_eq_iff_reachable [Fintype V] (G : SimpleGraph V) (v w : V) :
    G.componentBlock v = G.componentBlock w ↔ G.Reachable v w := by
  rw [← G.mem_componentBlock w v]
  exact (G.componentPartition.mem_part_iff_part_eq_part
    (Finset.mem_univ v) (Finset.mem_univ w)).symm

/-- Reachable vertices determine the same connected-component block. -/
theorem componentBlock_eq_of_reachable [Fintype V] (G : SimpleGraph V) {v w : V}
    (h : G.Reachable v w) : G.componentBlock v = G.componentBlock w :=
  (G.componentBlock_eq_iff_reachable v w).2 h

/-- The graph induced on a finite connected-component block is connected. -/
theorem connected_induce_componentBlock [Fintype V] (G : SimpleGraph V) (u : V) :
    (SimpleGraph.induce (↑(G.componentBlock u) : Set V) G).Connected := by
  have hC : (↑(G.componentBlock u) : Set V) = (G.connectedComponentMk u).supp := by
    ext v
    exact (G.mem_componentBlock u v).trans SimpleGraph.ConnectedComponent.eq.symm
  rw [hC]
  exact (G.connectedComponentMk u).connected_toSimpleGraph

/-- A vertex belongs to a component part exactly when its component block is that part. -/
theorem componentBlock_eq_iff_mem [Fintype V] (G : SimpleGraph V) {B : Finset V}
    (hB : B ∈ G.componentPartition.parts) (v : V) :
    G.componentBlock v = B ↔ v ∈ B := by
  change G.componentPartition.part v = B ↔ v ∈ B
  exact G.componentPartition.part_eq_iff_mem hB

/-- Reachable vertices have identical membership in every connected-component block. -/
theorem mem_componentBlock_iff_of_reachable [Fintype V]
    (G : SimpleGraph V) (root : V) {u v : V} (h : G.Reachable u v) :
    u ∈ G.componentBlock root ↔ v ∈ G.componentBlock root := by
  rw [G.mem_componentBlock, G.mem_componentBlock]
  exact ⟨fun hu => h.symm.trans hu, fun hv => h.trans hv⟩

end FiniteComponents

section AmbientFinset

variable {α : Type*} [DecidableEq α] {s : Finset α}

/-- The connected-component partition of a graph on `↥s`, transported to the ambient
finset `s` by the canonical subtype embedding. -/
noncomputable def componentPartitionOn (G : SimpleGraph ↥s) : Finpartition s :=
  Finpartition.reindexUnivEquiv s (Equiv.refl ↥s) G.componentPartition

open Classical in
/-- The connected-component block containing `v`, viewed as a finite subset of the ambient type. -/
noncomputable def componentBlockOn (G : SimpleGraph ↥s) (v : ↥s) : Finset α :=
  G.componentPartitionOn.part (v : α)

/-- Ambient membership in a component block is reachability from a vertex of `s`. -/
theorem mem_componentBlockOn (G : SimpleGraph ↥s) (v : ↥s) {x : α} :
    x ∈ G.componentBlockOn v ↔ ∃ hx : x ∈ s, G.Reachable ⟨x, hx⟩ v := by
  classical
  let emb : ↥s ↪ α := ⟨Subtype.val, Subtype.val_injective⟩
  have hB : (G.componentBlock v).map emb ∈ G.componentPartitionOn.parts :=
    Finset.mem_map.mpr ⟨_, G.componentBlock_mem_componentPartition v, rfl⟩
  have hv : (v : α) ∈ (G.componentBlock v).map emb :=
    Finset.mem_map.mpr ⟨v, G.self_mem_componentBlock v, rfl⟩
  rw [componentBlockOn, G.componentPartitionOn.part_eq_of_mem hB hv, Finset.mem_map]
  constructor
  · rintro ⟨w, hw, rfl⟩
    exact ⟨w.2, (G.mem_componentBlock v w).1 hw⟩
  · rintro ⟨hx, hr⟩
    exact ⟨⟨x, hx⟩, (G.mem_componentBlock v _).2 hr, rfl⟩

/-- The induced graph on an ambient connected-component block is connected. -/
theorem connected_induce_componentBlockOn (G : SimpleGraph ↥s) (v : ↥s) :
    (G.induce {u : ↥s | u.1 ∈ G.componentBlockOn v}).Connected := by
  have hs : {u : ↥s | u.1 ∈ G.componentBlockOn v} = (↑(G.componentBlock v) : Set ↥s) := by
    ext u
    change u.1 ∈ G.componentBlockOn v ↔ u ∈ G.componentBlock v
    rw [G.mem_componentBlockOn, G.mem_componentBlock]
    exact ⟨fun ⟨_, hr⟩ => hr, fun hr => ⟨u.2, hr⟩⟩
  rw [hs]
  exact G.connected_induce_componentBlock v

/-- Reachable subtype vertices determine the same ambient component block. -/
theorem componentBlockOn_eq_of_reachable (G : SimpleGraph ↥s) {v w : ↥s}
    (h : G.Reachable v w) : G.componentBlockOn v = G.componentBlockOn w := by
  change G.componentPartitionOn.part (v : α) = G.componentPartitionOn.part (w : α)
  exact (G.componentPartitionOn.mem_part_iff_part_eq_part v.2 w.2).1
    ((G.mem_componentBlockOn w).2 ⟨v.2, h⟩)

/-- A graph has the given component partition if reachability is exactly
membership in the same part. -/
theorem componentPartitionOn_eq_of_reachable_iff_same_part
    (G : SimpleGraph ↥s) (π : Finpartition s)
    (hreach : ∀ u v : ↥s, G.Reachable u v ↔
      (π.equivSigmaParts u).1 = (π.equivSigmaParts v).1) :
    G.componentPartitionOn = π := by
  apply Finpartition.eq_of_part_eq_on
  intro v hv
  change G.componentBlockOn ⟨v, hv⟩ = π.part v
  ext x
  rw [G.mem_componentBlockOn]
  constructor
  · rintro ⟨hx, hr⟩
    exact (π.mem_part_iff_part_eq_part hx hv).2
      (congrArg Subtype.val ((hreach ⟨x, hx⟩ ⟨v, hv⟩).1 hr))
  · intro hx
    have hxS := π.le (π.part_mem.2 hv) hx
    exact ⟨hxS, (hreach ⟨x, hxS⟩ ⟨v, hv⟩).2
      (Subtype.ext ((π.mem_part_iff_part_eq_part hxS hv).1 hx))⟩

end AmbientFinset

section MarkedVertices

variable {V ι : Type*} (G : SimpleGraph V) (f : ι → V)

open Classical in
/-- Retain the indices whose image under `g` lies in a component meeting the marked family `f`. -/
noncomputable def reachableSupport {α : Type*} {s : Finset α} (g : ↥s → V) : Finset α :=
  s.filter fun v => ∃ hv : v ∈ s, ∃ a, G.Reachable (f a) (g ⟨v, hv⟩)

theorem reachableSupport_subset {α : Type*} {s : Finset α} (g : ↥s → V) :
    G.reachableSupport f g ⊆ s := by
  classical
  exact Finset.filter_subset _ _

@[simp]
theorem mem_reachableSupport {α : Type*} {s : Finset α} (g : ↥s → V) (v : ↥s) :
    v.1 ∈ G.reachableSupport f g ↔ ∃ a, G.Reachable (f a) (g v) := by
  classical
  rw [reachableSupport, Finset.mem_filter]
  exact ⟨fun ⟨_, _, h⟩ => h, fun h => ⟨v.2, v.2, h⟩⟩

/-- All marked vertices are mutually reachable in the ambient graph. -/
def PairwiseReachable : Prop := ∀ a b, G.Reachable (f a) (f b)

theorem pairwiseReachable_iff_anchor (a : ι) :
    G.PairwiseReachable f ↔ ∀ b, G.Reachable (f a) (f b) :=
  ⟨fun h => h a, fun h u v => (h u).symm.trans (h v)⟩

/-- If every component of a graph with two distinguished left vertices meets the left sector
in an even number of vertices, the marked vertices are mutually reachable. -/
theorem pairwiseReachable_finTwo_of_even_left_components
    {Internal : Type*} [Fintype Internal] [DecidableEq Internal]
    (G : SimpleGraph (Fin 2 ⊕ Internal))
    (hEven : ∀ B : G.componentPartition.parts,
      Even (Finset.toLeft (B : Finset (Fin 2 ⊕ Internal))).card) :
    G.PairwiseReachable Sum.inl := by
  classical
  apply (G.pairwiseReachable_iff_anchor Sum.inl (0 : Fin 2)).2
  intro e
  fin_cases e
  · exact Reachable.refl _
  · by_contra hDisconnected
    let B : G.componentPartition.parts :=
      ⟨G.componentBlock (Sum.inl (0 : Fin 2)),
        G.componentBlock_mem_componentPartition (Sum.inl (0 : Fin 2))⟩
    have hExternalSector :
        Finset.toLeft (B : Finset (Fin 2 ⊕ Internal)) = {(0 : Fin 2)} := by
      ext e
      fin_cases e
      · simp [B, Finset.mem_toLeft, G.self_mem_componentBlock]
      · simpa [B, G.mem_componentBlock, G.reachable_comm] using hDisconnected
    simpa [hExternalSector] using hEven B

/-- The marked vertices hit every connected component precisely when every vertex is reachable
from some marked vertex. -/
theorem surjective_componentMk_comp_iff :
    Function.Surjective (G.connectedComponentMk ∘ f) ↔ ∀ v, ∃ a, G.Reachable (f a) v := by
  unfold Function.Surjective
  rw [ConnectedComponent.forall]
  simp only [Function.comp_apply, ConnectedComponent.eq]

/-- A graph isomorphism commuting with the marking preserves coverage of components. -/
theorem Iso.surjective_componentMk_comp_iff {W : Type*} {H : SimpleGraph W}
    {G : SimpleGraph V} {f : ι → V} {g : ι → W} (φ : G ≃g H)
    (h : ∀ a, φ (f a) = g a) :
    Function.Surjective (G.connectedComponentMk ∘ f) ↔
      Function.Surjective (H.connectedComponentMk ∘ g) := by
  simpa only [Function.comp_def, connectedComponentEquiv, Equiv.coe_fn_mk,
    ConnectedComponent.map_mk, RelEmbedding.coe_toRelHom, RelIso.coe_toRelEmbedding, h] using
    (φ.connectedComponentEquiv.comp_surjective (G.connectedComponentMk ∘ f)).symm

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

/-- If the marked family meets every component, taking preimages gives a
bijection of component blocks. Repeated marks and empty graphs are allowed. -/
noncomputable def componentPartsEquivAlong [DecidableEq ι]
    (h : Function.Surjective (G.connectedComponentMk ∘ f)) :
    G.componentPartition.parts ≃ (G.componentPartitionAlong f).parts := by
  classical
  let pre (B : Finset V) := Finset.univ.filter fun i => f i ∈ B
  have hit (B : G.componentPartition.parts) : ∃ i, f i ∈ B.val := by
    obtain ⟨v, -, hv⟩ := G.componentPartition.part_surjOn B.2
    obtain ⟨i, hi⟩ := (G.surjective_componentMk_comp_iff f).mp h v
    exact ⟨i, hv ▸ (G.mem_componentBlock v (f i)).2 hi⟩
  have part (i : ι) : pre (G.componentBlock (f i)) = (G.componentPartitionAlong f).part i := by
    ext j
    simp only [pre, Finset.mem_filter, Finset.mem_univ, true_and, G.mem_componentBlock,
      G.mem_componentPartitionAlong_part]
    exact G.reachable_comm
  refine Equiv.ofBijective (fun B => ⟨pre B.1, ?_⟩) ⟨?_, ?_⟩
  · obtain ⟨i, hi⟩ := hit B
    rw [← (G.componentBlock_eq_iff_mem B.2 _).2 hi, part]
    exact Finpartition.part_mem _ |>.2 (Finset.mem_univ i)
  · intro B C he
    obtain ⟨i, hi⟩ := hit B
    have hpre : pre B.1 = pre C.1 := congrArg Subtype.val he
    have hm : i ∈ pre C.1 := hpre ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩
    exact Subtype.ext (G.componentPartition.eq_of_mem_parts B.2 C.2 hi (Finset.mem_filter.mp hm).2)
  · intro P
    obtain ⟨i, -, hi⟩ := (G.componentPartitionAlong f).part_surjOn P.2
    exact ⟨G.componentPart (f i), Subtype.ext ((part i).trans hi)⟩

@[simp]
theorem mem_componentPartsEquivAlong [DecidableEq ι]
    (h : Function.Surjective (G.connectedComponentMk ∘ f))
    (B : G.componentPartition.parts) (i : ι) :
    i ∈ (G.componentPartsEquivAlong f h B).val ↔ f i ∈ B.val := by
  change i ∈ (Finset.univ.filter fun j => f j ∈ B.val) ↔ _
  simp

end SupportedParts

end MarkedVertices

end SimpleGraph

namespace Combinatorics

section ExternalComponents

variable {External Internal : Type*}

/-- It suffices to test the internal vertices: each external vertex reaches itself. -/
theorem surjective_componentMk_inl_iff (G : SimpleGraph (External ⊕ Internal)) :
    Function.Surjective (G.connectedComponentMk ∘ Sum.inl) ↔
      ∀ i : Internal, ∃ e : External, G.Reachable (.inl e) (.inr i) := by
  rw [G.surjective_componentMk_comp_iff]
  exact ⟨fun h i => h (.inr i), fun h => Sum.rec (fun e => ⟨e, .refl _⟩) h⟩

section Finite

variable [Fintype External] [Fintype Internal]
  [DecidableEq External] [DecidableEq Internal]

/-- The external block of a vertex is the left sector of its full graph component. -/
theorem componentPartitionAlong_inl_part
    (G : SimpleGraph (External ⊕ Internal)) (e : External) :
    (G.componentPartitionAlong Sum.inl).part e =
      Finset.toLeft (G.componentBlock (Sum.inl e)) := by
  classical
  ext b
  rw [SimpleGraph.mem_componentPartitionAlong_part, Finset.mem_toLeft, G.mem_componentBlock]
  exact G.reachable_comm

/-- Pullback along the left injection selects the left summand of each block. -/
@[simp]
theorem componentPartsEquivAlong_inl (G : SimpleGraph (External ⊕ Internal))
    (h : Function.Surjective (G.connectedComponentMk ∘ Sum.inl))
    (B : G.componentPartition.parts) :
    (G.componentPartsEquivAlong Sum.inl h B).val = B.val.toLeft := by
  ext i
  rw [G.mem_componentPartsEquivAlong, Finset.mem_toLeft]

end Finite

end ExternalComponents

section Assignment

variable {External Internal : Type*} [Fintype External] [Fintype Internal]
  [DecidableEq External] [DecidableEq Internal]

variable (π : Finpartition (Finset.univ : Finset External)) (owner : Internal → π.parts)

/-- Extend each external vertex's block label by the assigned internal labels. -/
noncomputable def externalBlockOwner : External ⊕ Internal → π.parts :=
  Sum.elim (fun e => ⟨π.part e, π.part_mem.2 (Finset.mem_univ e)⟩) owner

/-- If the full component partition is an external-block assignment, membership
in a component is exactly membership in the corresponding owner's fiber. -/
theorem mem_component_iff_externalBlockOwner
    (G : SimpleGraph (External ⊕ Internal))
    (hpart : G.componentPartition = Finpartition.fibers (externalBlockOwner π owner))
    (C : G.componentPartition.parts) (B : π.parts) (hB : C.1.toLeft = B.1)
    (v : External ⊕ Internal) :
    v ∈ C.1 ↔ externalBlockOwner π owner v = B := by
  obtain ⟨e, he⟩ := Finset.nonempty_iff_ne_empty.mpr (π.ne_bot B.2)
  have hCe : Sum.inl e ∈ C.1 := Finset.mem_toLeft.mp (hB.symm ▸ he)
  have howner : externalBlockOwner π owner (.inl e) = B :=
    Subtype.ext ((π.part_eq_iff_mem B.2).2 he)
  rw [← G.componentPartition.part_eq_of_mem C.2 hCe, hpart, Finpartition.mem_fibers_part,
    howner, eq_comm]

/-- An assignment recovers the full component partition exactly when it matches the
external partition and the external support of each internal vertex. In particular,
each assigned block is nonempty, so no vacuum component can be hidden by projection. -/
theorem componentPartition_eq_externalBlockOwner_fibers_iff (G : SimpleGraph (External ⊕ Internal)) :
    G.componentPartition = Finpartition.fibers (externalBlockOwner π owner) ↔
      G.componentPartitionAlong Sum.inl = π ∧
      ∀ v, (G.componentBlock (.inr v)).toLeft = (owner v).1 := by
  constructor
  · intro h
    have proj (v : External ⊕ Internal) :
        (G.componentBlock v).toLeft = (externalBlockOwner π owner v).1 := by
      ext e
      rw [Finset.mem_toLeft, SimpleGraph.componentBlock, h, Finpartition.mem_fibers_part,
        eq_comm, Subtype.ext_iff]
      exact π.part_eq_iff_mem (externalBlockOwner π owner v).2
    refine ⟨Finpartition.eq_of_part_eq_on _ _ fun e _ => ?_, fun v => proj (.inr v)⟩
    rw [componentPartitionAlong_inl_part, proj]
    rfl
  · rintro ⟨hext, hint⟩
    have proj (v : External ⊕ Internal) :
        (G.componentBlock v).toLeft = (externalBlockOwner π owner v).1 := by
      cases v with
      | inl e => rw [← componentPartitionAlong_inl_part, hext]; rfl
      | inr i => exact hint i
    refine Finpartition.eq_of_part_eq_on _ _ fun v _ => ?_
    ext w
    rw [Finpartition.mem_fibers_part, Subtype.ext_iff, ← proj v, ← proj w]
    change w ∈ G.componentBlock v ↔ _
    rw [← G.componentBlock_eq_iff_mem (G.componentBlock_mem_componentPartition v), eq_comm]
    refine ⟨congrArg Finset.toLeft, fun h => ?_⟩
    have hn := π.ne_bot (externalBlockOwner π owner v).2
    rw [← proj v] at hn
    obtain ⟨e, he⟩ := Finset.nonempty_iff_ne_empty.mpr hn
    exact G.componentPartition.eq_of_mem_parts (G.componentBlock_mem_componentPartition v)
      (G.componentBlock_mem_componentPartition w) (Finset.mem_toLeft.mp he)
      (Finset.mem_toLeft.mp (h ▸ he))

/-- A component assignment cannot leave any internal vertex in a vacuum component. -/
theorem surjective_componentMk_inl_of_externalBlockOwner_fibers
    (G : SimpleGraph (External ⊕ Internal)) (h : G.componentPartition = Finpartition.fibers (externalBlockOwner π owner)) :
    Function.Surjective (G.connectedComponentMk ∘ Sum.inl) := by
  apply (surjective_componentMk_inl_iff G).2
  intro v
  obtain ⟨e, he⟩ := Finset.nonempty_iff_ne_empty.mpr (π.ne_bot (owner v).2)
  refine ⟨e, (G.mem_componentBlock _ _).1 (Finset.mem_toLeft.mp ?_)⟩
  rw [((componentPartition_eq_externalBlockOwner_fibers_iff π owner G).mp h).2]
  exact he

end Assignment

end Combinatorics
