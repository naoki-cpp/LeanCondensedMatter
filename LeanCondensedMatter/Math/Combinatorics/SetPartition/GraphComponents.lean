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


/-- If a walk cannot be reproduced after dropping one edge, it visits both endpoints.
Before crossing the edge it reaches one of them in the smaller graph. -/
private theorem reach_or_meet_edge {G H : SimpleGraph V} {a b u v : V}
    (hle : G ≤ H ⊔ edge a b) (h : G.Reachable u v) :
    H.Reachable u v ∨ ((H.Reachable u a ∨ H.Reachable u b) ∧
      G.Reachable u a ∧ G.Reachable u b) := by
  obtain ⟨p⟩ := h
  induction p with
  | nil => exact .inl (.refl _)
  | @cons x y z hxy p ih =>
    rcases (sup_adj H (edge a b) x y).mp (hle hxy) with hH | he
    · rcases ih with h | ⟨ha, hu, hv⟩
      · exact .inl (hH.reachable.trans h)
      · exact .inr ⟨ha.imp (hH.reachable.trans ·) (hH.reachable.trans ·),
          hxy.reachable.trans hu, hxy.reachable.trans hv⟩
    · rcases ((edge_adj a b x y).mp he).1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact .inr ⟨.inl (.refl _), .refl _, hxy.reachable⟩
      · exact .inr ⟨.inr (.refl _), hxy.reachable, .refl _⟩

/-- A single edge separating two terminals in a preconnected graph leaves exactly
their two reachability classes. -/
theorem reachable_or_reachable_of_sup_edge {H : SimpleGraph V} {a b s t : V}
    (hc : (H ⊔ edge a b).Preconnected) (hst : ¬ H.Reachable s t) (v : V) :
    H.Reachable s v ∨ H.Reachable t v := by
  have ends (u w : V) (h : ¬ H.Reachable u w) : H.Reachable u a ∨ H.Reachable u b :=
    ((reach_or_meet_edge le_rfl (hc u w)).resolve_left h).1
  by_cases hv : H.Reachable s v
  · exact .inl hv
  right
  have hs := ends s t hst
  have ht := ends t s (fun h => hst h.symm)
  have hw := ends v s (fun h => hv h.symm)
  rcases hs with hs | hs
  · exact (ht.resolve_left (fun h => hst (hs.trans h.symm))).trans
      (hw.resolve_left (fun h => hv (hs.trans h.symm))).symm
  · exact (ht.resolve_right (fun h => hst (hs.trans h.symm))).trans
      (hw.resolve_right (fun h => hv (hs.trans h.symm))).symm

/-- Source sides of two single-edge cuts separating the same terminals are nested.
Compare Cairo et al., arXiv:2006.15024, Lemma 1 and the ensuing bridge components. -/
theorem separating_edge_sides_nested {G H K : SimpleGraph V} {a b c d s t : V}
    (hc : G.Preconnected) (hH : G = H ⊔ edge a b) (hK : G = K ⊔ edge c d)
    (hs : ¬ H.Reachable s t) (ht : ¬ K.Reachable s t) :
    {v | H.Reachable s v} ⊆ {v | K.Reachable s v} ∨
      {v | K.Reachable s v} ⊆ {v | H.Reachable s v} := by
  have hle : H ≤ K ⊔ edge c d := by rw [← hK, hH]; exact le_sup_left
  by_cases h : ∀ v, H.Reachable s v → K.Reachable s v
  · exact .inl (fun _ => h _)
  obtain ⟨x, hx⟩ := not_forall.mp h
  obtain ⟨hx, hx'⟩ := Classical.not_imp.mp hx
  have hsc := ((reach_or_meet_edge hle hx).resolve_left hx').2.1
  right
  intro y hy
  refine (reachable_or_reachable_of_sup_edge (a := a) (b := b) (hH ▸ hc) hs y).resolve_right fun hty => ?_
  rcases reach_or_meet_edge hle hty with hky | htc
  · exact ht ((show K.Reachable s y from hy).trans hky.symm)
  · exact hs (hsc.trans htc.2.1.symm)

/-- On either side of a bridge, connectivity surviving a second cut can be
witnessed without crossing the first bridge. -/
theorem reachable_inf_of_sup_edge {G H K : SimpleGraph V} {a b u v : V}
    (h : G = H ⊔ edge a b) (hle : K ≤ G) (hab : ¬ H.Reachable a b)
    (huv : H.Reachable u v) (hkv : K.Reachable u v) : (H ⊓ K).Reachable u v := by
  have hsub : K ≤ (H ⊓ K) ⊔ edge a b := by
    intro x y hxy
    rw [sup_adj]
    rw [h] at hle
    exact ((sup_adj _ _ _ _).mp (hle hxy)).imp_left fun hx => ⟨hx, hxy⟩
  by_contra hn
  have hu := ((reach_or_meet_edge hsub hkv).resolve_left hn).1
  have hv := ((reach_or_meet_edge hsub hkv.symm).resolve_left (fun q => hn q.symm)).1
  rcases hu with hu | hu <;> rcases hv with hv | hv
  · exact hn (hu.trans hv.symm)
  · exact hab ((hu.mono inf_le_left).symm.trans (huv.trans (hv.mono inf_le_left)))
  · exact hab ((hv.mono inf_le_left).symm.trans (huv.symm.trans (hu.mono inf_le_left)))
  · exact hn (hu.trans hv.symm)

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

/-- Fibers of the component quotient restricted along the marking. -/
noncomputable def componentPartitionAlong (G : SimpleGraph V) (f : ι → V) : Finpartition (Finset.univ : Finset ι) :=
  Finpartition.fibers (G.connectedComponentMk ∘ f)

theorem mem_componentPartitionAlong_part (G : SimpleGraph V) (f : ι → V) (a b : ι) :
    b ∈ (G.componentPartitionAlong f).part a ↔ G.Reachable (f a) (f b) :=
  (Finpartition.mem_fibers_part (G.connectedComponentMk ∘ f) a b).trans ConnectedComponent.eq

end Pullback

section FiniteComponents

variable [DecidableEq V]

/-- The partition of a finite graph's vertex type into connected components. -/
noncomputable def componentPartition [Fintype V] (G : SimpleGraph V) :
    Finpartition (Finset.univ : Finset V) :=
  Finpartition.fibers G.connectedComponentMk

/-- Membership in a connected-component block is graph reachability. -/
theorem mem_componentPartition_part [Fintype V] (G : SimpleGraph V) (v w : V) :
    w ∈ G.componentPartition.part v ↔ G.Reachable w v :=
  (G.mem_componentPartitionAlong_part id v w).trans G.reachable_comm

/-- Two component blocks are equal exactly when their base vertices are reachable. -/
theorem componentPartition_part_eq_iff_reachable [Fintype V] (G : SimpleGraph V) (v w : V) :
    G.componentPartition.part v = G.componentPartition.part w ↔ G.Reachable v w := by
  rw [← G.mem_componentPartition_part w v]
  exact (G.componentPartition.mem_part_iff_part_eq_part
    (Finset.mem_univ v) (Finset.mem_univ w)).symm

/-- The graph induced on a finite connected-component block is connected. -/
theorem connected_induce_componentPartition_part [Fintype V] (G : SimpleGraph V) (u : V) :
    (SimpleGraph.induce (↑(G.componentPartition.part u) : Set V) G).Connected := by
  have hC : (↑(G.componentPartition.part u) : Set V) = (G.connectedComponentMk u).supp := by
    ext v
    exact (G.mem_componentPartition_part u v).trans SimpleGraph.ConnectedComponent.eq.symm
  rw [hC]
  exact (G.connectedComponentMk u).connected_toSimpleGraph

/-- Reachable vertices have identical membership in every connected-component block. -/
theorem mem_componentPartition_part_iff_of_reachable [Fintype V]
    (G : SimpleGraph V) (root : V) {u v : V} (h : G.Reachable u v) :
    u ∈ G.componentPartition.part root ↔ v ∈ G.componentPartition.part root := by
  rw [G.mem_componentPartition_part, G.mem_componentPartition_part]
  exact ⟨fun hu => h.symm.trans hu, fun hv => h.trans hv⟩

end FiniteComponents

section AmbientFinset

variable {α : Type*} [DecidableEq α] {s : Finset α}

/-- The connected-component partition of a graph on `↥s`, transported to the ambient
finset `s` by the canonical subtype embedding. -/
noncomputable def componentPartitionOn (G : SimpleGraph ↥s) : Finpartition s :=
  Finpartition.reindexUnivEquiv s (Equiv.refl ↥s) G.componentPartition

/-- Transporting the component partition to the ambient finset maps each block
along the subtype inclusion. -/
theorem componentPartitionOn_part (G : SimpleGraph ↥s) (v : ↥s) :
    G.componentPartitionOn.part v.1 =
      (G.componentPartition.part v).map ⟨Subtype.val, Subtype.val_injective⟩ := by
  apply G.componentPartitionOn.part_eq_of_mem
  · exact Finset.mem_map.mpr ⟨_, G.componentPartition.part_mem.2 (Finset.mem_univ v), rfl⟩
  · exact Finset.mem_map.mpr ⟨v, G.componentPartition.mem_part (Finset.mem_univ v), rfl⟩

/-- A graph has the given component partition if reachability is exactly
membership in the same part. -/
theorem componentPartitionOn_eq_of_reachable_iff_same_part
    (G : SimpleGraph ↥s) (π : Finpartition s)
    (hreach : ∀ u v : ↥s, G.Reachable u v ↔
      (π.equivSigmaParts u).1 = (π.equivSigmaParts v).1) :
    G.componentPartitionOn = π := by
  apply Finpartition.eq_of_part_eq_on
  intro v hv
  rw [G.componentPartitionOn_part ⟨v, hv⟩]
  ext x
  rw [Finset.mem_map]
  constructor
  · rintro ⟨⟨x, hx⟩, hm, rfl⟩
    have hr := (G.mem_componentPartition_part ⟨v, hv⟩ ⟨x, hx⟩).1 hm
    exact (π.mem_part_iff_part_eq_part hx hv).2
      (congrArg Subtype.val ((hreach ⟨x, hx⟩ ⟨v, hv⟩).1 hr))
  · intro hx
    have hxS := π.le (π.part_mem.2 hv) hx
    refine ⟨⟨x, hxS⟩, (G.mem_componentPartition_part _ _).2 ?_, rfl⟩
    exact (hreach ⟨x, hxS⟩ ⟨v, hv⟩).2
      (Subtype.ext ((π.mem_part_iff_part_eq_part hxS hv).1 hx))

end AmbientFinset

section MarkedVertices

variable {V ι : Type*} (G : SimpleGraph V) (f : ι → V)

open Classical in
/-- Pull the marked quotient image back to the indices of `g`.
Paths may pass through vertices outside both families. -/
noncomputable def reachableSupport {α : Type*} {s : Finset α} (g : ↥s → V) : Finset α :=
  s.filter fun v => ∃ hv : v ∈ s,
    (⟨v, hv⟩ : ↥s) ∈ (G.connectedComponentMk ∘ g) ⁻¹' Set.range (G.connectedComponentMk ∘ f)

theorem reachableSupport_subset {α : Type*} {s : Finset α} (g : ↥s → V) :
    G.reachableSupport f g ⊆ s := by
  classical
  exact Finset.filter_subset _ _

@[simp]
theorem mem_reachableSupport {α : Type*} {s : Finset α} (g : ↥s → V) (v : ↥s) :
    v.1 ∈ G.reachableSupport f g ↔ ∃ a, G.Reachable (f a) (g v) := by
  classical
  simp only [reachableSupport, Finset.mem_filter, Set.mem_preimage, Set.mem_range,
    Function.comp_apply, ConnectedComponent.eq]
  exact ⟨fun ⟨_, _, h⟩ => h, fun h => ⟨v.2, v.2, h⟩⟩

/-- The quotient image has at most one point exactly when all marks are mutually
reachable, including when the family is empty. -/
theorem subsingleton_range_componentMk_iff :
    (Set.range (G.connectedComponentMk ∘ f)).Subsingleton ↔
      ∀ a b, G.Reachable (f a) (f b) := by
  constructor
  · exact fun h a b => ConnectedComponent.eq.mp (h ⟨a, rfl⟩ ⟨b, rfl⟩)
  · rintro h _ ⟨a, rfl⟩ _ ⟨b, rfl⟩
    exact ConnectedComponent.eq.mpr (h a b)

/-- If every component of a graph with two distinguished left vertices meets the left sector
in an even number of vertices, the marked vertices are mutually reachable. -/
theorem subsingleton_range_componentMk_finTwo_of_even_left_components
    {Internal : Type*} [Fintype Internal] [DecidableEq Internal]
    (G : SimpleGraph (Fin 2 ⊕ Internal))
    (hEven : ∀ B : G.componentPartition.parts,
      Even (Finset.toLeft (B : Finset (Fin 2 ⊕ Internal))).card) :
    (Set.range (G.connectedComponentMk ∘ Sum.inl)).Subsingleton := by
  classical
  rw [G.subsingleton_range_componentMk_iff]
  suffices h : ∀ e, G.Reachable (.inl 0) (.inl e) from fun u v => (h u).symm.trans (h v)
  intro e
  fin_cases e
  · exact Reachable.refl _
  · by_contra hDisconnected
    let B : G.componentPartition.parts :=
      ⟨G.componentPartition.part (Sum.inl (0 : Fin 2)),
        G.componentPartition.part_mem.2 (Finset.mem_univ _)⟩
    have hExternalSector :
        Finset.toLeft (B : Finset (Fin 2 ⊕ Internal)) = {(0 : Fin 2)} := by
      ext e
      fin_cases e
      · exact iff_of_true (Finset.mem_toLeft.mpr (G.componentPartition.mem_part (Finset.mem_univ _)))
          (Finset.mem_singleton_self _)
      · simpa [B, G.mem_componentPartition_part, G.reachable_comm] using hDisconnected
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

theorem preconnected_iff_surjective_and_subsingleton_range [Nonempty ι] :
    G.Preconnected ↔ Function.Surjective (G.connectedComponentMk ∘ f) ∧
      (Set.range (G.connectedComponentMk ∘ f)).Subsingleton := by
  rw [surjective_componentMk_comp_iff, subsingleton_range_componentMk_iff]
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
  simp only [componentPartitionAlong, Finpartition.fibers_eq_iff]
  intro a b
  simpa only [Function.comp_apply, ConnectedComponent.eq, h] using
    (Iso.reachable_iff (φ := φ) (u := f a) (v := f b))

end Partition

end MarkedVertices

/-- View a connected component as a block of the finite vertex partition.
Reachability makes the choice of representative immaterial. -/
noncomputable def ConnectedComponent.toPart [Fintype V] [DecidableEq V] {G : SimpleGraph V} :
    G.ConnectedComponent → G.componentPartition.parts :=
  Quot.lift (fun v => ⟨G.componentPartition.part v,
    G.componentPartition.part_mem.2 (Finset.mem_univ v)⟩)
    (fun _ _ h => Subtype.ext ((G.componentPartition_part_eq_iff_reachable _ _).2 h))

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

variable [Fintype External] [Fintype Internal]
  [DecidableEq External] [DecidableEq Internal]
  (π : Finpartition (Finset.univ : Finset External)) (owner : Internal → π.parts)

/-- A component assignment cannot leave any internal vertex in a vacuum component. -/
theorem surjective_componentMk_inl_of_extendPart
    (G : SimpleGraph (External ⊕ Internal)) (h : G.componentPartition = Finpartition.fibers (π.extendPart owner)) :
    Function.Surjective (G.connectedComponentMk ∘ Sum.inl) := by
  apply (surjective_componentMk_inl_iff G).2
  intro v
  obtain ⟨e, he⟩ := π.nonempty_of_mem_parts (owner v).2
  refine ⟨e, (G.mem_componentPartition_part _ _).1 (Finset.mem_toLeft.mp ?_)⟩
  rw [SimpleGraph.componentPartition, ((π.fibers_eq_extendPart_iff owner G.connectedComponentMk).mp h).2]
  exact he

end ExternalComponents

end Combinatorics
