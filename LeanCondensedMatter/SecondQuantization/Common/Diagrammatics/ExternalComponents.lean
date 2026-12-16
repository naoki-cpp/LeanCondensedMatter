import LeanCondensedMatter.Math.Combinatorics.SetPartition.GraphComponents
import Mathlib.Data.Finset.Sum

set_option linter.style.header false

/-!
# External-sector component semantics

For a finite graph on vertices of the form `External ⊕ Internal`, this module classifies connected
components by whether they meet the external summand. The definitions are independent of any
particular diagram family and are shared by two-point and general external-insertion diagrams.
-/

namespace SecondQuantization
namespace Common

variable {External Internal : Type*}

/-- A finite vertex set meets the external sector when it contains a left-summand vertex. -/
def ComponentMeetsExternal (B : Finset (External ⊕ Internal)) : Prop :=
  ∃ e : External, (Sum.inl e : External ⊕ Internal) ∈ B

/-- A finite vertex set is vacuum when it contains no external vertex. -/
def ComponentIsVacuum (B : Finset (External ⊕ Internal)) : Prop :=
  ¬ ComponentMeetsExternal B

/-- Every internal vertex belongs to a graph component meeting the external sector. -/
def HasNoVacuumComponent (G : SimpleGraph (External ⊕ Internal)) : Prop :=
  ∀ v : Internal, ∃ e : External,
    G.Reachable (Sum.inl e : External ⊕ Internal) (Sum.inr v)

/-- Every pair of external vertices belongs to the same connected component.

This property allows disconnected purely internal (vacuum) components. It is
therefore distinct from both vacuum-freeness and whole-graph
preconnectedness when more than two external legs are present. -/
def AllExternalVerticesConnected (G : SimpleGraph (External ⊕ Internal)) : Prop :=
  ∀ a b : External,
    G.Reachable (Sum.inl a : External ⊕ Internal) (Sum.inl b)

/-- Vacuum-freeness is invariant under a graph isomorphism preserving the external and
internal sectors up to relabeling. -/
theorem hasNoVacuumComponent_congr_iff
    {External' Internal' : Type*}
    {G : SimpleGraph (External ⊕ Internal)}
    {H : SimpleGraph (External' ⊕ Internal')}
    (φ : G ≃g H) (eExt : External ≃ External') (eInt : Internal ≃ Internal')
    (hext : ∀ x : External, φ (Sum.inl x) = Sum.inl (eExt x))
    (hint : ∀ x : Internal, φ (Sum.inr x) = Sum.inr (eInt x)) :
    HasNoVacuumComponent H ↔ HasNoVacuumComponent G := by
  unfold HasNoVacuumComponent
  symm
  refine eInt.forall_congr fun v => eExt.exists_congr fun e => ?_
  simpa only [hext, hint] using
    (SimpleGraph.Iso.reachable_iff (φ := φ) (u := Sum.inl e) (v := Sum.inr v)).symm

/-- A preconnected external/internal graph has no vacuum component when its external type is
nonempty. -/
theorem hasNoVacuumComponent_of_preconnected [Nonempty External]
    (G : SimpleGraph (External ⊕ Internal)) (h : G.Preconnected) :
    HasNoVacuumComponent G := by
  intro v
  let e : External := Classical.choice inferInstance
  exact ⟨e, h _ _⟩

private theorem HasNoVacuumComponent.exists_external_reachable
    {G : SimpleGraph (External ⊕ Internal)} (h : HasNoVacuumComponent G) :
    ∀ x : External ⊕ Internal, ∃ a : External, G.Reachable (Sum.inl a) x
  | .inl a => ⟨a, .refl _⟩
  | .inr v => h v

/-- Full connectivity factors into two logically independent conditions:
no vacuum component, and mutual connectivity of all external vertices.

The nonempty external sector supplies an external anchor for every internal
vertex. This holds independently of the graph's diagrammatic realization. -/
theorem preconnected_iff_hasNoVacuumComponent_and_allExternalVerticesConnected
    [Nonempty External] (G : SimpleGraph (External ⊕ Internal)) :
    G.Preconnected ↔
      HasNoVacuumComponent G ∧ AllExternalVerticesConnected G := by
  constructor
  · intro h
    exact ⟨hasNoVacuumComponent_of_preconnected G h, fun _ _ => h _ _⟩
  · rintro ⟨hVacuum, hExternal⟩
    intro x y
    obtain ⟨a, ha⟩ := hVacuum.exists_external_reachable x
    obtain ⟨b, hb⟩ := hVacuum.exists_external_reachable y
    exact ha.symm.trans ((hExternal a b).trans hb)

/-- External connectivity alone can be expressed using any distinguished
external vertex as an anchor, without reference to vacuum components. -/
theorem allExternalVerticesConnected_iff_reachable_anchor
    (G : SimpleGraph (External ⊕ Internal)) (anchor : External) :
    AllExternalVerticesConnected G ↔
      ∀ e : External,
        G.Reachable (Sum.inl anchor : External ⊕ Internal) (Sum.inl e) := by
  constructor
  · intro h e
    exact h anchor e
  · intro h a b
    exact (h a).symm.trans (h b)

section SupportedInteraction

variable {Vertex : Type*} [Fintype External] [DecidableEq External] [DecidableEq Vertex]

open Classical in
/-- The interaction vertices whose connected components meet at least one external insertion. -/
noncomputable def externallySupportedInteractionPart
    {S : Finset Vertex}
    (G : SimpleGraph (External ⊕ ↥S)) :
    Finset Vertex :=
  S.filter fun v =>
    ∃ hv : v ∈ S,
      ComponentMeetsExternal
        (G.componentBlock
          (Sum.inr (⟨v, hv⟩ : ↥S)))

/-- The externally supported interaction slots are ambient interaction slots. -/
theorem externallySupportedInteractionPart_subset
    {S : Finset Vertex}
    (G : SimpleGraph (External ⊕ ↥S)) :
    externallySupportedInteractionPart G ⊆ S := by
  classical
  exact Finset.filter_subset _ _

/-- An interaction vertex belongs to the canonical external-support slot set exactly when its
connected component meets the external sector. -/
@[simp]
theorem mem_externallySupportedInteractionPart
    {S : Finset Vertex}
    (G : SimpleGraph (External ⊕ ↥S))
    (v : ↥S) :
    v.1 ∈ externallySupportedInteractionPart G ↔
      ComponentMeetsExternal
        (G.componentBlock (Sum.inr v)) := by
  classical
  rw [externallySupportedInteractionPart, Finset.mem_filter]
  exact ⟨fun ⟨_, _, h⟩ => h, fun h => ⟨v.2, v.2, h⟩⟩

/-- Vacuum-freeness means precisely that every ambient interaction slot belongs to the canonical
externally supported slot set. -/
theorem hasNoVacuumComponent_iff_externallySupportedInteractionPart_eq
    {S : Finset Vertex}
    (G : SimpleGraph (External ⊕ ↥S)) :
    HasNoVacuumComponent G ↔
      externallySupportedInteractionPart G = S := by
  classical
  rw [externallySupportedInteractionPart, Finset.filter_eq_self]
  simp only [ComponentMeetsExternal, SimpleGraph.mem_componentBlock]
  refine ⟨fun h v hv => ⟨hv, h ⟨v, hv⟩⟩, ?_⟩
  intro h v
  obtain ⟨_, he⟩ := h v.1 v.2
  exact he

end SupportedInteraction

section ExternalPartition

variable [Fintype External] [DecidableEq External]

open Classical in
/-- The partition of external vertices according to reachability in the full
external/internal graph. Internal paths are retained when deciding whether two
external vertices belong to the same block. -/
noncomputable def externalComponentPartition
    (G : SimpleGraph (External ⊕ Internal)) :
    Finpartition (Finset.univ : Finset External) :=
  Finpartition.ofSetoid (G.reachableSetoid.comap Sum.inl)

/-- An external vertex lies in the block of another exactly when they are
connected through the full graph, including its internal vertices. -/
theorem mem_externalComponentPartition_part
    (G : SimpleGraph (External ⊕ Internal)) (a b : External) :
    b ∈ (externalComponentPartition G).part a ↔
      G.Reachable (Sum.inl a) (Sum.inl b) := by
  classical
  unfold externalComponentPartition
  rw [Finpartition.mem_part_ofSetoid_iff_rel]
  rfl

/-- A graph isomorphism fixing every external vertex preserves the
**entire physical external-component partition**, including its blocks,
not merely the number of externally supported components. Arbitrary
relabelings of the internal vertices cannot change the equivalence
relation between external insertion sites. -/
theorem externalComponentPartition_congr_of_external_fixed
    {Internal' : Type*}
    {G : SimpleGraph (External ⊕ Internal)}
    {H : SimpleGraph (External ⊕ Internal')}
    (φ : G ≃g H)
    (hext : ∀ x : External, φ (Sum.inl x) = Sum.inl x) :
    externalComponentPartition H = externalComponentPartition G := by
  classical
  have hpart (x : External) :
      (externalComponentPartition H).part x =
        (externalComponentPartition G).part x := by
    ext y
    rw [mem_externalComponentPartition_part, mem_externalComponentPartition_part]
    simpa only [hext] using
      (SimpleGraph.Iso.reachable_iff
        (φ := φ) (u := Sum.inl x) (v := Sum.inl y))
  exact Finpartition.eq_of_part_eq_on _ _ (fun x _ => hpart x)

/-- For a nonempty external sector, mutual external connectivity means that
the external-component partition consists of exactly the full external set.

Internal (vacuum) components do not appear in this partition. -/
theorem allExternalVerticesConnected_iff_externalComponentPartition_parts_eq_singleton
    [Nonempty External] (G : SimpleGraph (External ⊕ Internal)) :
    AllExternalVerticesConnected G ↔
      (externalComponentPartition G).parts =
        {(Finset.univ : Finset External)} := by
  classical
  let π := externalComponentPartition G
  constructor
  · intro h
    apply (π.parts_nonempty Finset.univ_nonempty.ne_empty).subset_singleton_iff.mp
    intro B hB
    obtain ⟨a, -, rfl⟩ := π.part_surjOn hB
    exact Finset.mem_singleton.mpr (Finset.eq_univ_iff_forall.mpr fun b =>
      (mem_externalComponentPartition_part G a b).2 (h a b))
  · intro h a b
    have ha := (externalComponentPartition G).part_mem.2 (Finset.mem_univ a)
    rw [h, Finset.mem_singleton] at ha
    exact (mem_externalComponentPartition_part G a b).1 (ha.symm ▸ Finset.mem_univ b)

/-- A nonempty external sector is mutually connected precisely when its
external-component partition has one block. This is the graph-level
single-block criterion used by finite-set cumulant extraction. -/
theorem allExternalVerticesConnected_iff_externalComponentPartition_parts_card_eq_one
    [Nonempty External] (G : SimpleGraph (External ⊕ Internal)) :
    AllExternalVerticesConnected G ↔
      (externalComponentPartition G).parts.card = 1 := by
  rw [allExternalVerticesConnected_iff_externalComponentPartition_parts_eq_singleton]
  exact (externalComponentPartition G).parts_card_eq_one_iff_parts_eq_singleton.symm

/-- For a nonempty external sector, mutual external connectivity is equivalent
to the indiscrete external-component partition, independently of vacuum components. -/
theorem allExternalVerticesConnected_iff_externalComponentPartition_eq_top
    (G : SimpleGraph (External ⊕ Internal)) (anchor : External) :
    AllExternalVerticesConnected G ↔ externalComponentPartition G = ⊤ := by
  classical
  let : Nonempty External := ⟨anchor⟩
  have htop : (⊤ : Finpartition (Finset.univ : Finset External)).parts =
      {(Finset.univ : Finset External)} :=
    (Finpartition.parts_nonempty _ Finset.univ_nonempty.ne_empty).subset_singleton_iff.mp
      (Finpartition.parts_top_subset _)
  rw [allExternalVerticesConnected_iff_externalComponentPartition_parts_eq_singleton,
    Finpartition.ext_iff, htop]

end ExternalPartition

section Finite

variable [Fintype External] [Fintype Internal]
  [DecidableEq External] [DecidableEq Internal]

/-- A connected component meets the external sector exactly when it is the component block of some
external vertex. -/
theorem componentMeetsExternal_iff_exists_eq_componentBlock
    (G : SimpleGraph (External ⊕ Internal))
    (B : G.componentPartition.parts) :
    ComponentMeetsExternal (B : Finset (External ⊕ Internal)) ↔
      ∃ e : External,
        (B : Finset (External ⊕ Internal)) = G.componentBlock (Sum.inl e) :=
  exists_congr fun e => (G.componentBlock_eq_iff_mem B.2 (Sum.inl e)).symm.trans eq_comm

/-- Vacuum-freeness is equivalent to every connected component meeting the external sector. -/
theorem hasNoVacuumComponent_iff_forall_component_meetsExternal
    (G : SimpleGraph (External ⊕ Internal)) :
    HasNoVacuumComponent G ↔
      ∀ B : G.componentPartition.parts,
        ComponentMeetsExternal (B : Finset (External ⊕ Internal)) := by
  constructor
  · intro h B
    obtain ⟨v, -, hv⟩ := G.componentPartition.part_surjOn B.2
    obtain ⟨e, he⟩ := h.exists_external_reachable v
    refine ⟨e, ?_⟩
    rw [← hv]
    exact (G.mem_componentBlock v (Sum.inl e)).2 he
  · intro h v
    obtain ⟨e, he⟩ := h ⟨_, G.componentBlock_mem_componentPartition (Sum.inr v)⟩
    exact ⟨e, (G.mem_componentBlock (Sum.inr v) (Sum.inl e)).1 he⟩

open Classical in
/-- The finite set of component parts meeting the external sector. -/
noncomputable def externallySupportedComponentParts
    (G : SimpleGraph (External ⊕ Internal)) :
    Finset G.componentPartition.parts :=
  Finset.univ.filter fun B =>
    ComponentMeetsExternal (B : Finset (External ⊕ Internal))

@[simp]
theorem mem_externallySupportedComponentParts
    (G : SimpleGraph (External ⊕ Internal))
    (B : G.componentPartition.parts) :
    B ∈ externallySupportedComponentParts G ↔
      ComponentMeetsExternal (B : Finset (External ⊕ Internal)) := by
  simp [externallySupportedComponentParts]

/-- The external block of a vertex is the left sector of its full graph component. -/
theorem externalComponentPartition_part_eq_toLeft_componentBlock
    (G : SimpleGraph (External ⊕ Internal)) (e : External) :
    (externalComponentPartition G).part e =
      Finset.toLeft (G.componentBlock (Sum.inl e)) := by
  classical
  ext b
  rw [mem_externalComponentPartition_part, Finset.mem_toLeft, G.mem_componentBlock]
  exact G.reachable_comm

/-- The full-graph connected components meeting external insertions correspond
bijectively to the blocks of the induced external partition.

The map forgets the internal vertices but loses no component information:
each supported component contains an external vertex, and each external block
comes from exactly one full-graph connected component. -/
noncomputable def supportedComponentsEquivExternalBlocks
    (G : SimpleGraph (External ⊕ Internal)) :
    {B : G.componentPartition.parts //
      B ∈ externallySupportedComponentParts G} ≃
      (externalComponentPartition G).parts := by
  classical
  let π := externalComponentPartition G
  let toBlock :
      {B : G.componentPartition.parts // B ∈ externallySupportedComponentParts G} →
        π.parts := fun B =>
    ⟨(B.1.1 : Finset (External ⊕ Internal)).toLeft,
      by
        obtain ⟨e, hEq⟩ :=
          (componentMeetsExternal_iff_exists_eq_componentBlock G B.1).mp
            ((mem_externallySupportedComponentParts G B.1).mp B.2)
        rw [hEq, ← externalComponentPartition_part_eq_toLeft_componentBlock G e]
        exact π.part_mem.2 (Finset.mem_univ e)⟩
  apply Equiv.ofBijective toBlock
  constructor
  · intro B C h
    have hLeft :
        (B.1.1 : Finset (External ⊕ Internal)).toLeft =
          (C.1.1 : Finset (External ⊕ Internal)).toLeft :=
      congrArg Subtype.val h
    obtain ⟨e, heB⟩ :=
      (mem_externallySupportedComponentParts G B.1).mp B.2
    apply Subtype.ext
    apply Subtype.ext
    apply G.componentPartition.eq_of_mem_parts B.1.2 C.1.2 heB
    exact Finset.mem_toLeft.mp (hLeft ▸ Finset.mem_toLeft.mpr heB)
  · intro P
    obtain ⟨e, -, he⟩ := π.part_surjOn P.2
    let B : G.componentPartition.parts :=
      ⟨G.componentBlock (Sum.inl e),
        G.componentBlock_mem_componentPartition (Sum.inl e)⟩
    have hB : B ∈ externallySupportedComponentParts G :=
      (mem_externallySupportedComponentParts G B).2
        ⟨e, G.self_mem_componentBlock (Sum.inl e)⟩
    refine ⟨⟨B, hB⟩, ?_⟩
    apply Subtype.ext
    change (G.componentBlock (Sum.inl e)).toLeft = (P : Finset External)
    rw [← externalComponentPartition_part_eq_toLeft_componentBlock G e]
    exact he

/-- The supported-component/external-block bijection sends a component to
precisely its external vertices. -/
@[simp]
theorem supportedComponentsEquivExternalBlocks_apply
    (G : SimpleGraph (External ⊕ Internal))
    (B : {B : G.componentPartition.parts //
      B ∈ externallySupportedComponentParts G}) :
    ((supportedComponentsEquivExternalBlocks G B : 
      (externalComponentPartition G).parts) : Finset External) =
      (B.1.1 : Finset (External ⊕ Internal)).toLeft := by
  rfl

/-- In a graph with no vacuum components, *all* graph components are
externally supported. Consequently, the full connected-component partition
is canonically equivalent to the partition of external insertions.

Unlike the unrestricted supported-component equivalence, this does not retain
any vacuum-only component: the equivalence is defined on every connected component. -/
noncomputable def vacuumFreeComponentsEquivExternalBlocks
    (G : SimpleGraph (External ⊕ Internal))
    (hVac : HasNoVacuumComponent G) :
    G.componentPartition.parts ≃
      (externalComponentPartition G).parts := by
  classical
  have hall :
      ∀ B : G.componentPartition.parts,
        B ∈ externallySupportedComponentParts G := by
    intro B
    exact (mem_externallySupportedComponentParts G B).2
      ((hasNoVacuumComponent_iff_forall_component_meetsExternal G).1 hVac B)
  exact (Equiv.subtypeUnivEquiv hall).symm.trans
    (supportedComponentsEquivExternalBlocks G)

/-- The external block of a vacuum-free graph component consists of precisely
the external vertices of that full component. -/
@[simp]
theorem vacuumFreeComponentsEquivExternalBlocks_apply
    (G : SimpleGraph (External ⊕ Internal))
    (hVac : HasNoVacuumComponent G)
    (B : G.componentPartition.parts) :
    (((vacuumFreeComponentsEquivExternalBlocks G hVac B :
      (externalComponentPartition G).parts) :
        Finset External)) =
      (B.1 : Finset (External ⊕ Internal)).toLeft := by
  rfl

/-- All external vertices are mutually reachable exactly when there is one
externally supported component, namely the component containing a chosen external anchor.

Pure-vacuum components are unrestricted. This characterizes the component
selection needed for external cumulants without conflating it with
whole-graph preconnectedness. -/
theorem allExternalVerticesConnected_iff_supportedComponentParts_eq_singleton
    (G : SimpleGraph (External ⊕ Internal)) (anchor : External) :
    AllExternalVerticesConnected G ↔
      externallySupportedComponentParts G =
        { (⟨G.componentBlock (Sum.inl anchor),
            G.componentBlock_mem_componentPartition (Sum.inl anchor)⟩ :
              G.componentPartition.parts) } := by
  classical
  let : Nonempty External := ⟨anchor⟩
  let A : G.componentPartition.parts :=
    ⟨_, G.componentBlock_mem_componentPartition (Sum.inl anchor)⟩
  have ha : A ∈ externallySupportedComponentParts G :=
    (mem_externallySupportedComponentParts G A).2
      ⟨anchor, G.self_mem_componentBlock (Sum.inl anchor)⟩
  have hcard : (externallySupportedComponentParts G).card =
      (externalComponentPartition G).parts.card := by
    simpa only [Fintype.card_coe] using
      Fintype.card_congr (supportedComponentsEquivExternalBlocks G)
  rw [allExternalVerticesConnected_iff_externalComponentPartition_parts_card_eq_one, ← hcard]
  constructor
  · intro h
    exact Finset.eq_of_superset_of_card_ge (Finset.singleton_subset_iff.mpr ha)
      (by rw [h, Finset.card_singleton])
  · intro h
    rw [h, Finset.card_singleton]

open Classical in
/-- The finite set of component parts containing no external vertex. -/
noncomputable def vacuumComponentParts
    (G : SimpleGraph (External ⊕ Internal)) :
    Finset G.componentPartition.parts :=
  Finset.univ.filter fun B =>
    ComponentIsVacuum (B : Finset (External ⊕ Internal))

@[simp]
theorem mem_vacuumComponentParts
    (G : SimpleGraph (External ⊕ Internal))
    (B : G.componentPartition.parts) :
    B ∈ vacuumComponentParts G ↔
      ComponentIsVacuum (B : Finset (External ⊕ Internal)) := by
  simp [vacuumComponentParts]

/-- Every connected component is either externally supported or vacuum. -/
theorem univ_componentParts_eq_supported_union_vacuum
    (G : SimpleGraph (External ⊕ Internal)) :
    (Finset.univ : Finset G.componentPartition.parts) =
      externallySupportedComponentParts G ∪ vacuumComponentParts G := by
  classical
  ext B
  by_cases h : ComponentMeetsExternal (B : Finset (External ⊕ Internal)) <;>
    simp [ComponentIsVacuum, h]

/-- Externally supported and vacuum components are disjoint. -/
theorem externallySupportedComponentParts_disjoint_vacuumComponentParts
    (G : SimpleGraph (External ⊕ Internal)) :
    Disjoint (externallySupportedComponentParts G) (vacuumComponentParts G) := by
  classical
  rw [Finset.disjoint_left]
  intro B hSupported hVacuum
  exact ((mem_vacuumComponentParts G B).1 hVacuum)
    ((mem_externallySupportedComponentParts G B).1 hSupported)

/-- A product of component weights splits into the products over externally supported
and purely internal components, with no assumption on the external partition. -/
theorem prod_componentParts_eq_prod_supported_mul_prod_vacuum
    {M : Type*} [CommMonoid M]
    (G : SimpleGraph (External ⊕ Internal))
    (f : G.componentPartition.parts → M) :
    (∏ B : G.componentPartition.parts, f B) =
      (externallySupportedComponentParts G).prod f *
        (vacuumComponentParts G).prod f := by
  classical
  rw [← Finset.prod_union (externallySupportedComponentParts_disjoint_vacuumComponentParts G),
    ← univ_componentParts_eq_supported_union_vacuum G]

/-- A graph has no vacuum component exactly when its finite set of vacuum component parts is empty. -/
theorem hasNoVacuumComponent_iff_vacuumComponentParts_eq_empty
    (G : SimpleGraph (External ⊕ Internal)) :
    HasNoVacuumComponent G ↔ vacuumComponentParts G = ∅ := by
  rw [hasNoVacuumComponent_iff_forall_component_meetsExternal]
  classical
  rw [vacuumComponentParts, Finset.filter_eq_empty_iff]
  simp [ComponentIsVacuum]

end Finite

end Common
end SecondQuantization
