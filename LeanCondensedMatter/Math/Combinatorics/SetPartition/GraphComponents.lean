import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Order.Partition.Finpartition
import Mathlib.Combinatorics.SimpleGraph.Sum
import Mathlib.Combinatorics.SimpleGraph.Operations
import Mathlib.Data.Finset.Sum

set_option linter.style.header false

/-!
# Connected-component partitions of finite simple graphs

This module exposes a supportwise extensionality criterion for finite partitions and the finite
partition determined by graph reachability. It provides both the
ordinary partition of a finite vertex type and an ambient-finset view for graphs whose vertex type
is a subtype `↥s`. It also provides graph-sum reachability lemmas.
-/

namespace Finpartition

/-- A finite partition is determined by the part containing each element of its support. -/
theorem eq_of_part_eq_on {α : Type*} [DecidableEq α] {s : Finset α}
    (π σ : Finpartition s) (h : ∀ x ∈ s, π.part x = σ.part x) : π = σ := by
  classical
  apply Finpartition.ext
  apply Finset.Subset.antisymm
  · intro B hB
    obtain ⟨x, hx, he⟩ := π.part_surjOn hB
    rw [← he, h x hx]
    exact σ.part_mem.2 hx
  · intro B hB
    obtain ⟨x, hx, he⟩ := σ.part_surjOn hB
    rw [← he, ← h x hx]
    exact π.part_mem.2 hx

/-- Families indexed by the parts of equal partitions agree heterogeneously
when their values agree at every common part. -/
theorem partFamily_heq_of_eq {α : Type*} [DecidableEq α] {s : Finset α}
    {T : Finset α → Type*} (π σ : Finpartition s) (h : π = σ)
    (F : ∀ B : π.parts, T B.1) (G : ∀ B : σ.parts, T B.1)
    (hFG : ∀ B hB hB', F ⟨B, hB⟩ = G ⟨B, hB'⟩) : HEq F G := by
  subst σ
  exact heq_of_eq (funext fun B => hFG B.1 B.2 B.2)

end Finpartition

namespace SimpleGraph

variable {V : Type*} [DecidableEq V]

open Classical in
/-- The partition of a finite graph's vertex type into connected components. -/
noncomputable def componentPartition [Fintype V] (G : SimpleGraph V) :
    Finpartition (Finset.univ : Finset V) :=
  Finpartition.ofSetoid G.reachableSetoid

open Classical in
/-- The connected-component block containing `v`. -/
noncomputable def componentBlock [Fintype V] (G : SimpleGraph V) (v : V) : Finset V :=
  G.componentPartition.part v

/-- Membership in a connected-component block is graph reachability. -/
theorem mem_componentBlock [Fintype V] (G : SimpleGraph V) (v w : V) :
    w ∈ G.componentBlock v ↔ G.Reachable w v := by
  classical
  change w ∈ (Finpartition.ofSetoid G.reachableSetoid).part v ↔ _
  rw [Finpartition.mem_part_ofSetoid_iff_rel]
  exact G.reachable_comm

@[simp]
theorem self_mem_componentBlock [Fintype V] (G : SimpleGraph V) (v : V) :
    v ∈ G.componentBlock v :=
  (G.mem_componentBlock v v).2 (Reachable.refl _)

/-- Every connected-component block occurs as a part of the component partition. -/
theorem componentBlock_mem_componentPartition [Fintype V] (G : SimpleGraph V) (v : V) :
    G.componentBlock v ∈ G.componentPartition.parts := by
  change G.componentPartition.part v ∈ G.componentPartition.parts
  exact G.componentPartition.part_mem.2 (Finset.mem_univ v)

/-- Reachable vertices determine the same connected-component block. -/
theorem componentBlock_eq_of_reachable [Fintype V] (G : SimpleGraph V) {v w : V}
    (h : G.Reachable v w) : G.componentBlock v = G.componentBlock w := by
  change G.componentPartition.part v = G.componentPartition.part w
  exact (G.componentPartition.mem_part_iff_part_eq_part
    (Finset.mem_univ v) (Finset.mem_univ w)).1 ((G.mem_componentBlock w v).2 h)

/-- Two component blocks are equal exactly when their base vertices are reachable. -/
theorem componentBlock_eq_iff_reachable [Fintype V] (G : SimpleGraph V) (v w : V) :
    G.componentBlock v = G.componentBlock w ↔ G.Reachable v w := by
  constructor
  · intro h
    apply (G.mem_componentBlock w v).1
    rw [← h]
    exact G.self_mem_componentBlock v
  · exact G.componentBlock_eq_of_reachable

/-- The graph induced on a finite connected-component block is connected. -/
theorem connected_induce_componentBlock [Fintype V] (G : SimpleGraph V) (u : V) :
    (SimpleGraph.induce (↑(G.componentBlock u) : Set V) G).Connected := by
  let C := G.connectedComponentMk u
  have hC : C.supp = (↑(G.componentBlock u) : Set V) := by
    ext v
    change G.connectedComponentMk v = G.connectedComponentMk u ↔ v ∈ G.componentBlock u
    rw [SimpleGraph.ConnectedComponent.eq]
    exact (G.mem_componentBlock u v).symm
  have hc : (SimpleGraph.induce C.supp G).Connected := C.connected_toSimpleGraph
  rw [hC] at hc
  exact hc

/-- A vertex belongs to a component part exactly when its component block is that part. -/
theorem componentBlock_eq_iff_mem [Fintype V] (G : SimpleGraph V) {B : Finset V}
    (hB : B ∈ G.componentPartition.parts) (v : V) :
    G.componentBlock v = B ↔ v ∈ B := by
  change G.componentPartition.part v = B ↔ v ∈ B
  exact G.componentPartition.part_eq_iff_mem hB

omit [DecidableEq V] in
/-- Adding an edge between already reachable vertices does not alter graph reachability.
-/
theorem reachable_sup_edge_of_reachable
    (G : SimpleGraph V) (a b : V)
    (hab : G.Reachable a b) {u v : V}
    (h : (G ⊔ SimpleGraph.edge a b).Reachable u v) :
    G.Reachable u v := by
  refine h.elim ?_
  intro p
  induction p with
  | nil =>
      exact SimpleGraph.Reachable.refl _
  | @cons x y z hxy p ih =>
      have hxy' : G.Reachable x y := by
        rcases (SimpleGraph.sup_adj G (SimpleGraph.edge a b) x y).1 hxy with hG | hEdge
        · exact SimpleGraph.Adj.reachable hG
        · rcases ((SimpleGraph.edge_adj a b x y).1 hEdge).1 with
            ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact hab
          · exact hab.symm
      exact hxy'.trans (ih p.reachable)

omit [DecidableEq V] in
/-- If a walk from `x` to `a` uses edges of a graph together with the one
edge `a-b`, then `x` was already connected to `a` or `b` in the original graph. -/
theorem reachable_one_endpoint_of_reachable_sup_edge
    (G : SimpleGraph V) (a b x : V)
    (h : (G ⊔ SimpleGraph.edge a b).Reachable x a) :
    G.Reachable x a ∨ G.Reachable x b := by
  have transport {u v : V}
      (p : (G ⊔ SimpleGraph.edge a b).Walk u v)
      (hv : G.Reachable v a ∨ G.Reachable v b) :
      G.Reachable u a ∨ G.Reachable u b := by
    induction p with
    | nil =>
        exact hv
    | @cons u v w huv p ih =>
        have htail : G.Reachable v a ∨ G.Reachable v b := ih hv
        rcases (SimpleGraph.sup_adj G (SimpleGraph.edge a b) u v).1 huv with hG | hedge
        · rcases htail with ha | hb
          · exact Or.inl ((SimpleGraph.Adj.reachable hG).trans ha)
          · exact Or.inr ((SimpleGraph.Adj.reachable hG).trans hb)
        · rcases ((SimpleGraph.edge_adj a b u v).1 hedge).1 with
            ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact Or.inl (SimpleGraph.Reachable.refl _)
          · exact Or.inr (SimpleGraph.Reachable.refl _)
  exact h.elim fun p => transport p (Or.inl (SimpleGraph.Reachable.refl a))

omit [DecidableEq V] in
/-- When adding one edge makes a graph preconnected, two vertices still disconnected in
the original graph belong to opposite endpoint components. -/
theorem endpoints_opposite_sides_of_sup_edge_preconnected
    (G : SimpleGraph V) (a b s t : V)
    (hpre : (G ⊔ SimpleGraph.edge a b).Preconnected)
    (hsep : ¬ G.Reachable s t) :
    (G.Reachable s a ∧ G.Reachable t b) ∨
      (G.Reachable s b ∧ G.Reachable t a) := by
  rcases G.reachable_one_endpoint_of_reachable_sup_edge a b s (hpre s a) with hsa | hsb
  · rcases G.reachable_one_endpoint_of_reachable_sup_edge a b t (hpre t a) with hta | htb
    · exact False.elim (hsep (hsa.trans hta.symm))
    · exact Or.inl ⟨hsa, htb⟩
  · rcases G.reachable_one_endpoint_of_reachable_sup_edge a b t (hpre t a) with hta | htb
    · exact Or.inr ⟨hsb, hta⟩
    · exact False.elim (hsep (hsb.trans htb.symm))

omit [DecidableEq V] in
/-- If adjoining one edge gives a preconnected graph but two vertices remain
disconnected without it, every vertex lies in one of their two components. -/
theorem reachable_side_of_sup_edge_preconnected
    (G : SimpleGraph V) (a b s t : V)
    (hpre : (G ⊔ SimpleGraph.edge a b).Preconnected)
    (hsep : ¬ G.Reachable s t) (v : V) :
    G.Reachable s v ∨ G.Reachable t v := by
  rcases G.endpoints_opposite_sides_of_sup_edge_preconnected a b s t hpre hsep with
    ⟨hsa, htb⟩ | ⟨hsb, hta⟩
  · rcases G.reachable_one_endpoint_of_reachable_sup_edge a b v (hpre v a) with hva | hvb
    · exact Or.inl (hsa.trans hva.symm)
    · exact Or.inr (htb.trans hvb.symm)
  · rcases G.reachable_one_endpoint_of_reachable_sup_edge a b v (hpre v a) with hva | hvb
    · exact Or.inr (hta.trans hva.symm)
    · exact Or.inl (hsb.trans hvb.symm)

omit [DecidableEq V] in
/-- A walk reachable from a root cannot use an edge whose two endpoints
are outside the root's connected component. -/
theorem reachable_deleteEdges_of_endpoints_outside
    (G : SimpleGraph V) (removed : Sym2 V)
    (root a b target : V)
    (ha : ¬ (G.deleteEdges {removed}).Reachable root a)
    (hb : ¬ (G.deleteEdges {removed}).Reachable root b)
    (h : (G.deleteEdges {removed}).Reachable root target) :
    (G.deleteEdges {s(a, b)}).Reachable root target := by
  let H := G.deleteEdges {removed}
  have transport {u v : V} (p : H.Walk u v)
      (hu : H.Reachable root u) :
      (G.deleteEdges {s(a, b)}).Reachable u v := by
    induction p with
    | nil =>
        exact SimpleGraph.Reachable.refl _
    | @cons u v w hadj p ih =>
        have hv : H.Reachable root v :=
          hu.trans (SimpleGraph.Adj.reachable hadj)
        have hadj' : (G.deleteEdges {s(a, b)}).Adj u v := by
          have hG : G.Adj u v := (SimpleGraph.deleteEdges_adj).1 hadj |>.1
          apply (SimpleGraph.deleteEdges_adj).2
          refine ⟨hG, ?_⟩
          intro hbad
          have heq : s(u, v) = s(a, b) := Set.mem_singleton_iff.mp hbad
          rcases (Sym2.eq_iff).1 heq with ⟨hua, _⟩ | ⟨hub, _⟩
          · exact ha (hua ▸ hu)
          · exact hb (hub ▸ hu)
        exact (SimpleGraph.Adj.reachable hadj').trans (ih hv)
  exact h.elim fun p => transport p (SimpleGraph.Reachable.refl root)

omit [DecidableEq V] in
/-- Restoring a deleted edge recovers the original graph when that edge is present. -/
private theorem deleteEdges_singleton_sup_edge_restore
    (G : SimpleGraph V) (a b : V) (hab : G.Adj a b) :
    G.deleteEdges {s(a, b)} ⊔ SimpleGraph.edge a b = G := by
  apply SimpleGraph.ext
  funext u v
  apply propext
  simp only [SimpleGraph.sup_adj, SimpleGraph.deleteEdges_adj]
  constructor
  · rintro (⟨h, _⟩ | h)
    · exact h
    · rcases ((SimpleGraph.edge_adj a b u v).1 h).1 with
        ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hab
      · exact hab.symm
  · intro h
    by_cases he : s(u, v) ∈ ({s(a, b)} : Set (Sym2 V))
    · right
      exact (SimpleGraph.edge_adj a b u v).2
        ⟨(Sym2.eq_iff).1 (Set.mem_singleton_iff.mp he), h.ne⟩
    · exact Or.inl ⟨h, he⟩

/-- The source-side components obtained by deleting two edges that separate the
same pair of vertices in a finite preconnected graph are nested. -/
theorem componentBlocks_deleteEdges_comparable [Fintype V]
    (G : SimpleGraph V) (source target a₁ b₁ a₂ b₂ : V)
    (hpre : G.Preconnected) (hadj₁ : G.Adj a₁ b₁) (hadj₂ : G.Adj a₂ b₂)
    (hsep₁ : ¬ (G.deleteEdges {s(a₁, b₁)}).Reachable source target)
    (hsep₂ : ¬ (G.deleteEdges {s(a₂, b₂)}).Reachable source target) :
    (G.deleteEdges {s(a₁, b₁)}).componentBlock source ⊆
      (G.deleteEdges {s(a₂, b₂)}).componentBlock source ∨
    (G.deleteEdges {s(a₂, b₂)}).componentBlock source ⊆
      (G.deleteEdges {s(a₁, b₁)}).componentBlock source := by
  classical
  let H₁ := G.deleteEdges {s(a₁, b₁)}
  let H₂ := G.deleteEdges {s(a₂, b₂)}
  have hside (v : V) : H₁.Reachable source v ∨ H₁.Reachable target v := by
    apply H₁.reachable_side_of_sup_edge_preconnected a₁ b₁ source target ?_ hsep₁ v
    change (G.deleteEdges {s(a₁, b₁)} ⊔ SimpleGraph.edge a₁ b₁).Preconnected
    rw [G.deleteEdges_singleton_sup_edge_restore a₁ b₁ hadj₁]
    exact hpre
  have transport (root v : V)
      (ha : ¬ H₁.Reachable root a₂) (hb : ¬ H₁.Reachable root b₂)
      (hv : H₁.Reachable root v) : H₂.Reachable root v :=
    G.reachable_deleteEdges_of_endpoints_outside s(a₁, b₁) root a₂ b₂ v ha hb hv
  by_cases heq : s(a₁, b₁) = s(a₂, b₂)
  · left
    rw [heq]
  · have hab : H₁.Adj a₂ b₂ :=
      (SimpleGraph.deleteEdges_adj).2
        ⟨hadj₂, fun h => heq (Set.mem_singleton_iff.mp h).symm⟩
    rcases hside a₂ with h₀a | h₁a
    · have h₀b : H₁.Reachable source b₂ := h₀a.trans hab.reachable
      right
      intro v hv
      have hv₂ : H₂.Reachable source v := ((H₂.mem_componentBlock source v).1 hv).symm
      rcases hside v with hv₀ | hv₁
      · exact (H₁.mem_componentBlock source v).2 hv₀.symm
      · have hna : ¬ H₁.Reachable target a₂ :=
          fun h => hsep₁ (h₀a.trans h.symm)
        have hnb : ¬ H₁.Reachable target b₂ :=
          fun h => hsep₁ (h₀b.trans h.symm)
        exact False.elim (hsep₂ (hv₂.trans (transport target v hna hnb hv₁).symm))
    · have h₁b : H₁.Reachable target b₂ := h₁a.trans hab.reachable
      left
      intro v hv
      have hv₁ : H₁.Reachable source v := ((H₁.mem_componentBlock source v).1 hv).symm
      have hna : ¬ H₁.Reachable source a₂ :=
        fun h => hsep₁ (h.trans h₁a.symm)
      have hnb : ¬ H₁.Reachable source b₂ :=
        fun h => hsep₁ (h.trans h₁b.symm)
      exact (H₂.mem_componentBlock source v).2 (transport source v hna hnb hv₁).symm

/-- If the second edge separates the source and target, deleting any other edge
cannot produce the same source-side component block. -/
theorem componentBlocks_deleteEdges_eq_iff [Fintype V]
    (G : SimpleGraph V) (source target a₁ b₁ a₂ b₂ : V)
    (hpre : G.Preconnected) (hadj₂ : G.Adj a₂ b₂)
    (hsep₂ : ¬ (G.deleteEdges {s(a₂, b₂)}).Reachable source target) :
    (G.deleteEdges {s(a₁, b₁)}).componentBlock source =
      (G.deleteEdges {s(a₂, b₂)}).componentBlock source ↔
      s(a₁, b₁) = s(a₂, b₂) := by
  classical
  let H₁ := G.deleteEdges {s(a₁, b₁)}
  let H₂ := G.deleteEdges {s(a₂, b₂)}
  constructor
  · intro heq
    by_contra hne
    have hab : H₁.Adj a₂ b₂ :=
      (SimpleGraph.deleteEdges_adj).2
        ⟨hadj₂, fun h => hne (Set.mem_singleton_iff.mp h).symm⟩
    have hreach (v : V) : H₁.Reachable source v ↔ H₂.Reachable source v := by
      constructor
      · intro hv
        have hm : v ∈ H₁.componentBlock source :=
          (H₁.mem_componentBlock source v).2 hv.symm
        change v ∈ (G.deleteEdges {s(a₁, b₁)}).componentBlock source at hm
        rw [heq] at hm
        exact ((H₂.mem_componentBlock source v).1 hm).symm
      · intro hv
        have hm : v ∈ H₂.componentBlock source :=
          (H₂.mem_componentBlock source v).2 hv.symm
        change v ∈ (G.deleteEdges {s(a₂, b₂)}).componentBlock source at hm
        rw [← heq] at hm
        exact ((H₁.mem_componentBlock source v).1 hm).symm
    have hpre₂ : (H₂ ⊔ SimpleGraph.edge a₂ b₂).Preconnected := by
      change (G.deleteEdges {s(a₂, b₂)} ⊔ SimpleGraph.edge a₂ b₂).Preconnected
      rw [G.deleteEdges_singleton_sup_edge_restore a₂ b₂ hadj₂]
      exact hpre
    rcases H₂.endpoints_opposite_sides_of_sup_edge_preconnected
        a₂ b₂ source target hpre₂ hsep₂ with ⟨ha, hb⟩ | ⟨hb, ha⟩
    · have hsb : H₂.Reachable source b₂ :=
        (hreach b₂).1 (((hreach a₂).2 ha).trans hab.reachable)
      exact hsep₂ (hsb.trans hb.symm)
    · have hsa : H₂.Reachable source a₂ :=
        (hreach a₂).1 (((hreach b₂).2 hb).trans hab.symm.reachable)
      exact hsep₂ (hsa.trans ha.symm)
  · intro heq
    rw [heq]

/-- Distinct edges separating the same vertices give strictly nested
source-side blocks, independently of the choice of a source-to-target path. -/
theorem componentBlocks_deleteEdges_strict_comparable [Fintype V]
    (G : SimpleGraph V) (source target a₁ b₁ a₂ b₂ : V)
    (hpre : G.Preconnected) (hadj₁ : G.Adj a₁ b₁) (hadj₂ : G.Adj a₂ b₂)
    (hsep₁ : ¬ (G.deleteEdges {s(a₁, b₁)}).Reachable source target)
    (hsep₂ : ¬ (G.deleteEdges {s(a₂, b₂)}).Reachable source target)
    (hne : s(a₁, b₁) ≠ s(a₂, b₂)) :
    (G.deleteEdges {s(a₁, b₁)}).componentBlock source ⊂
      (G.deleteEdges {s(a₂, b₂)}).componentBlock source ∨
    (G.deleteEdges {s(a₂, b₂)}).componentBlock source ⊂
      (G.deleteEdges {s(a₁, b₁)}).componentBlock source := by
  have hinj := (G.componentBlocks_deleteEdges_eq_iff
    source target a₁ b₁ a₂ b₂ hpre hadj₂ hsep₂).1
  rcases G.componentBlocks_deleteEdges_comparable
      source target a₁ b₁ a₂ b₂ hpre hadj₁ hadj₂ hsep₁ hsep₂ with h | h
  · exact Or.inl (lt_of_le_of_ne h (fun heq => hne (hinj heq)))
  · exact Or.inr (lt_of_le_of_ne h (fun heq => hne (hinj heq.symm)))

/-- Reachable vertices have identical membership in every connected-component block. -/
theorem mem_componentBlock_iff_of_reachable [Fintype V]
    (G : SimpleGraph V) (root : V) {u v : V} (h : G.Reachable u v) :
    u ∈ G.componentBlock root ↔ v ∈ G.componentBlock root := by
  rw [G.mem_componentBlock, G.mem_componentBlock]
  exact ⟨fun hu => h.symm.trans hu, fun hv => h.trans hv⟩

omit [DecidableEq V] in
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
  apply SimpleGraph.Reachable.mono _ hr
  intro x y hadj
  have hh := SimpleGraph.deleteEdges_adj.mp hadj
  exact ⟨hh.1, SimpleGraph.deleteEdges_adj.mpr ⟨hle hh.1, hh.2⟩⟩

/-- If every component of a graph with two distinguished left vertices meets the left sector
in an even number of vertices, those two vertices must lie in the same component. -/
theorem reachable_finTwo_of_even_left_components
    {Internal : Type*} [Fintype Internal] [DecidableEq Internal]
    (G : SimpleGraph (Fin 2 ⊕ Internal))
    (hEven : ∀ B : G.componentPartition.parts,
      Even (Finset.toLeft (B : Finset (Fin 2 ⊕ Internal))).card) :
    G.Reachable (Sum.inl (0 : Fin 2)) (Sum.inl (1 : Fin 2)) := by
  classical
  by_contra hDisconnected
  let B : G.componentPartition.parts :=
    ⟨G.componentBlock (Sum.inl (0 : Fin 2)),
      G.componentBlock_mem_componentPartition (Sum.inl (0 : Fin 2))⟩
  have hExternalSector :
      Finset.toLeft (B : Finset (Fin 2 ⊕ Internal)) = {(0 : Fin 2)} := by
    ext e
    fin_cases e
    · simp [B, Finset.mem_toLeft, G.self_mem_componentBlock]
    · simp only [Finset.mem_toLeft, Finset.mem_singleton]
      constructor
      · intro hx
        apply False.elim
        apply hDisconnected
        exact ((G.mem_componentBlock
          (Sum.inl (0 : Fin 2)) (Sum.inl (1 : Fin 2))).1 hx).symm
      · intro hx
        exact False.elim (by simp at hx)
  have hParity := hEven B
  rw [hExternalSector] at hParity
  simp at hParity

omit [DecidableEq V] in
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
  · intro h
    simpa only [Relation.reflTransGen_eq_self] using
      (Relation.ReflTransGen.lift (p := Eq)
        (fun x => (e x).1) hAdj a b
        ((SimpleGraph.reachable_iff_reflTransGen _ _).mp h))
  · intro h
    obtain ⟨⟨i, u⟩, ha⟩ := e.symm.surjective a
    obtain ⟨⟨j, v⟩, hb⟩ := e.symm.surjective b
    rw [← ha, ← hb] at h ⊢
    simp only [Equiv.apply_symm_apply] at h
    subst j
    exact hwithin i u v

omit [DecidableEq V] in
/-- Reachability in the image of an injective, adjacency-reflecting map lifts to the
domain graph when the image is closed under taking adjacent vertices. -/
theorem reachable_of_closed_image
    {W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (f : V → W) (hf : Function.Injective f)
    (hreflect : ∀ a b, H.Adj (f a) (f b) → G.Adj a b)
    (hclosed : ∀ a z, H.Adj (f a) z → ∃ b, z = f b)
    {u v : V} (h : H.Reachable (f u) (f v)) : G.Reachable u v := by
  have lift : ∀ {z : W}, Relation.ReflTransGen H.Adj (f u) z →
      ∃ w, z = f w ∧ G.Reachable u w := by
    intro z hz
    induction hz with
    | refl => exact ⟨u, rfl, SimpleGraph.Reachable.refl u⟩
    | @tail a c _ hadj ih =>
        obtain ⟨w, rfl, hw⟩ := ih
        obtain ⟨w', rfl⟩ := hclosed w c hadj
        exact ⟨w', rfl, hw.trans (SimpleGraph.Adj.reachable (hreflect w w' hadj))⟩
  obtain ⟨w, he, hw⟩ := lift ((SimpleGraph.reachable_iff_reflTransGen _ _).mp h)
  exact (hf he).symm ▸ hw

omit [DecidableEq V] in
/-- Reachability between right-side vertices of a graph sum is exactly reachability
inside the right summand. -/
theorem reachable_sum_inr_iff
    {W : Type*} (G : SimpleGraph V) (H : SimpleGraph W) (x y : W) :
    (G ⊕g H).Reachable (Sum.inr x) (Sum.inr y) ↔ H.Reachable x y := by
  classical
  constructor
  · intro h
    refine reachable_of_closed_image (G := H) (H := G ⊕g H)
      Sum.inr (fun _ _ he => Sum.inr.inj he)
      (fun _ _ ha => SimpleGraph.sum_adj_inr.1 ha) ?_ h
    intro a z ha
    cases z with
    | inl b =>
        exact False.elim (SimpleGraph.not_adj_sum_inl_inr b a ((G ⊕g H).adj_symm ha))
    | inr b => exact ⟨b, rfl⟩
  · intro hreach
    exact hreach.map SimpleGraph.Embedding.sumInr.toHom

omit [DecidableEq V] in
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

section AmbientFinset

variable {α : Type*} [DecidableEq α] {s : Finset α}

/-- Classify an ambient vertex by the connected component of its subtype vertex when it lies in
`s`. Vertices outside `s` are kept distinct and do not occur in `componentPartitionOn`. -/
private noncomputable def componentClassOn (G : SimpleGraph ↥s) (x : α) :
    α ⊕ G.ConnectedComponent :=
  if hx : x ∈ s then
    Sum.inr (G.connectedComponentMk ⟨x, hx⟩)
  else
    Sum.inl x

/-- Ambient equivalence relation induced by graph connectedness inside `s`. -/
private noncomputable def componentSetoidOn (G : SimpleGraph ↥s) : Setoid α :=
  Setoid.ker G.componentClassOn

private theorem componentSetoidOn_rel_iff_reachable (G : SimpleGraph ↥s) (v w : ↥s) :
    G.componentSetoidOn (v : α) (w : α) ↔ G.Reachable v w := by
  rw [componentSetoidOn, Setoid.ker_def]
  simp only [componentClassOn, dite_eq_left v.2, dite_eq_left w.2, Sum.inr.injEq]
  exact ConnectedComponent.eq

open Classical in
/-- The connected-component partition of a graph on `↥s`, viewed as a partition of the ambient
finset `s`. -/
noncomputable def componentPartitionOn (G : SimpleGraph ↥s) : Finpartition s :=
  Finpartition.ofSetSetoid G.componentSetoidOn s

open Classical in
/-- The connected-component block containing `v`, viewed as a finite subset of the ambient type. -/
noncomputable def componentBlockOn (G : SimpleGraph ↥s) (v : ↥s) : Finset α :=
  G.componentPartitionOn.part (v : α)

/-- Ambient membership in a component block is reachability from a vertex of `s`. -/
theorem mem_componentBlockOn (G : SimpleGraph ↥s) (v : ↥s) {x : α} :
    x ∈ G.componentBlockOn v ↔ ∃ hx : x ∈ s, G.Reachable ⟨x, hx⟩ v := by
  classical
  rw [componentBlockOn, componentPartitionOn, Finpartition.mem_part_ofSetSetoid_iff_rel]
  constructor
  · rintro ⟨_, hx, hrel⟩
    refine ⟨hx, ?_⟩
    exact ((G.componentSetoidOn_rel_iff_reachable v ⟨x, hx⟩).1 hrel).symm
  · rintro ⟨hx, hreach⟩
    exact ⟨v.2, hx, (G.componentSetoidOn_rel_iff_reachable v ⟨x, hx⟩).2 hreach.symm⟩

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

end SimpleGraph
