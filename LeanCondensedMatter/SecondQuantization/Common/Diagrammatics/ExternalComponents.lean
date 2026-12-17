import LeanCondensedMatter.Math.Combinatorics.PerfectPairing.VertexDiagram
import LeanCondensedMatter.Math.Combinatorics.SetPartition.GraphComponents
import Mathlib.Data.Finset.Sum
import Mathlib.Order.Setoid.Basic

set_option linter.style.header false

/-!
# External-sector component semantics

An interaction vertex is supported if it is reachable from some external vertex.
This does not require enumerating components. In a finite graph, the external
vertices generate the supported component blocks; the remaining blocks are vacuum.
-/

namespace SecondQuantization
namespace Common

variable {External Internal : Type*}

/-- A proper diagram has an internal vertex and stays connected after each internal-line cut.
External propagators are never cut (Etingof, *Geometry and Quantum Field Theory*, §3.13). -/
def IsOneParticleIrreducible {Leg : Type*} (P : Combinatorics.PairingOn Leg)
    (vertexOf : Leg → External ⊕ Internal) : Prop :=
  Nonempty Internal ∧ P.IsBridgeFreeOn vertexOf (fun v => ∃ i : Internal, v = Sum.inr i)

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

Purely internal (vacuum) components are allowed. With a nonempty external
sector, whole-graph preconnectedness also requires vacuum-freeness. -/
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

variable {Vertex : Type*}

open Classical in
/-- The interaction vertices whose connected components meet at least one external insertion. -/
noncomputable def externallySupportedInteractionPart
    {S : Finset Vertex}
    (G : SimpleGraph (External ⊕ ↥S)) :
    Finset Vertex :=
  S.filter fun v => ∃ hv : v ∈ S, ∃ e : External, G.Reachable (.inl e) (.inr ⟨v, hv⟩)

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
      ∃ e : External, G.Reachable (.inl e) (.inr v) := by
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
  constructor
  · exact fun h => (externallySupportedInteractionPart_subset G).antisymm fun v hv =>
      (mem_externallySupportedInteractionPart G ⟨v, hv⟩).2 (h ⟨v, hv⟩)
  · exact fun h v => (mem_externallySupportedInteractionPart G v).1 (h.symm ▸ v.2)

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
  refine Finpartition.eq_of_part_eq_on _ _ fun x _ => ?_
  ext y
  rw [mem_externalComponentPartition_part, mem_externalComponentPartition_part]
  simpa only [hext] using
    (SimpleGraph.Iso.reachable_iff (φ := φ) (u := Sum.inl x) (v := Sum.inl y))

/-- Mutual external connectivity is equivalent to the top external partition.
For an empty external sector this holds vacuously and the top partition has no blocks.
Purely internal components are unrestricted. -/
theorem allExternalVerticesConnected_iff_externalComponentPartition_eq_top
    (G : SimpleGraph (External ⊕ Internal)) :
    AllExternalVerticesConnected G ↔ externalComponentPartition G = ⊤ := by
  have htop (a : External) :
      (⊤ : Finpartition (Finset.univ : Finset External)).part a = Finset.univ :=
    Finset.mem_singleton.mp (Finpartition.parts_top_subset _
      (Finpartition.part_mem _ |>.2 (Finset.mem_univ a)))
  constructor
  · intro h
    refine Finpartition.eq_of_part_eq_on _ _ fun a _ => ?_
    rw [htop, Finset.eq_univ_iff_forall]
    exact fun b => (mem_externalComponentPartition_part G a b).2 (h a b)
  · intro h a b
    rw [← mem_externalComponentPartition_part, h, htop]
    exact Finset.mem_univ _

/-- A nonempty external sector is mutually connected precisely when its
external-component partition has one block. This is the graph-level
single-block criterion used by finite-set cumulant extraction. -/
theorem allExternalVerticesConnected_iff_externalComponentPartition_parts_card_eq_one
    [Nonempty External] (G : SimpleGraph (External ⊕ Internal)) :
    AllExternalVerticesConnected G ↔
      (externalComponentPartition G).parts.card = 1 := by
  rw [allExternalVerticesConnected_iff_externalComponentPartition_eq_top,
    (externalComponentPartition G).parts_card_eq_one_iff_parts_eq_singleton,
    Finpartition.ext_iff,
    (Finpartition.parts_nonempty _ Finset.univ_nonempty.ne_empty).subset_singleton_iff.mp
      (Finpartition.parts_top_subset _)]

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

private noncomputable def externalComponentPart
    (G : SimpleGraph (External ⊕ Internal)) (e : External) : G.componentPartition.parts :=
  ⟨G.componentBlock (Sum.inl e), G.componentBlock_mem_componentPartition (Sum.inl e)⟩

open Classical in
/-- The full component blocks generated by the external vertices. Taking the image discards
duplicates when several external vertices are connected through internal paths. -/
noncomputable def externallySupportedComponentParts
    (G : SimpleGraph (External ⊕ Internal)) :
    Finset G.componentPartition.parts :=
  Finset.univ.image (externalComponentPart G)

@[simp]
theorem mem_externallySupportedComponentParts
    (G : SimpleGraph (External ⊕ Internal))
    (B : G.componentPartition.parts) :
    B ∈ externallySupportedComponentParts G ↔
      ComponentMeetsExternal (B : Finset (External ⊕ Internal)) := by
  classical
  rw [componentMeetsExternal_iff_exists_eq_componentBlock]
  simp only [externallySupportedComponentParts, Finset.mem_image, Finset.mem_univ, true_and,
    Subtype.ext_iff, externalComponentPart, eq_comm]

/-- The external block of a vertex is the left sector of its full graph component. -/
theorem externalComponentPartition_part_eq_toLeft_componentBlock
    (G : SimpleGraph (External ⊕ Internal)) (e : External) :
    (externalComponentPartition G).part e =
      Finset.toLeft (G.componentBlock (Sum.inl e)) := by
  classical
  ext b
  rw [mem_externalComponentPartition_part, Finset.mem_toLeft, G.mem_componentBlock]
  exact G.reachable_comm

section Assignment

variable (π : Finpartition (Finset.univ : Finset External)) (owner : Internal → π.parts)

/-- Extend each external vertex's block label by the assigned internal labels. -/
noncomputable def externalBlockOwner : External ⊕ Internal → π.parts :=
  Sum.elim (fun e => ⟨π.part e, π.part_mem.2 (Finset.mem_univ e)⟩) owner

open Classical in
/-- The vertex partition prescribed by an assignment to external blocks.
Neither block parity nor any enumeration of legs enters the assignment. -/
noncomputable def assignedVertexPartition :
    Finpartition (Finset.univ : Finset (External ⊕ Internal)) :=
  Finpartition.ofSetoid (Setoid.ker (externalBlockOwner π owner))

theorem mem_assignedVertexPartition_part (v w : External ⊕ Internal) :
    w ∈ (assignedVertexPartition π owner).part v ↔
      externalBlockOwner π owner v = externalBlockOwner π owner w := by
  classical
  unfold assignedVertexPartition
  rw [Finpartition.mem_part_ofSetoid_iff_rel, Setoid.ker_def]

/-- An assignment recovers the full component partition exactly when it matches the
external partition and the external support of each internal vertex. In particular,
each assigned block is nonempty, so no vacuum component can be hidden by projection. -/
theorem componentPartition_eq_assignedVertexPartition_iff (G : SimpleGraph (External ⊕ Internal)) :
    G.componentPartition = assignedVertexPartition π owner ↔
      externalComponentPartition G = π ∧
      ∀ v, (G.componentBlock (.inr v)).toLeft = (owner v).1 := by
  constructor
  · intro h
    have proj (v : External ⊕ Internal) :
        (G.componentBlock v).toLeft = (externalBlockOwner π owner v).1 := by
      ext e
      rw [Finset.mem_toLeft, SimpleGraph.componentBlock, h, mem_assignedVertexPartition_part,
        eq_comm, Subtype.ext_iff]
      exact π.part_eq_iff_mem (externalBlockOwner π owner v).2
    refine ⟨Finpartition.eq_of_part_eq_on _ _ fun e _ => ?_, fun v => proj (.inr v)⟩
    rw [externalComponentPartition_part_eq_toLeft_componentBlock, proj]
    rfl
  · rintro ⟨hext, hint⟩
    have proj (v : External ⊕ Internal) :
        (G.componentBlock v).toLeft = (externalBlockOwner π owner v).1 := by
      cases v with
      | inl e => rw [← externalComponentPartition_part_eq_toLeft_componentBlock, hext]; rfl
      | inr i => exact hint i
    refine Finpartition.eq_of_part_eq_on _ _ fun v _ => ?_
    ext w
    rw [mem_assignedVertexPartition_part, Subtype.ext_iff, ← proj v, ← proj w]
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
theorem hasNoVacuumComponent_of_assignedVertexPartition
    (G : SimpleGraph (External ⊕ Internal)) (h : G.componentPartition = assignedVertexPartition π owner) :
    HasNoVacuumComponent G := by
  intro v
  obtain ⟨e, he⟩ := Finset.nonempty_iff_ne_empty.mpr (π.ne_bot (owner v).2)
  refine ⟨e, (G.mem_componentBlock _ _).1 (Finset.mem_toLeft.mp ?_)⟩
  rw [((componentPartition_eq_assignedVertexPartition_iff π owner G).mp h).2]
  exact he

end Assignment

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
  refine Equiv.ofBijective (fun B => ⟨B.1.1.toLeft, ?_⟩) ⟨?_, ?_⟩
  · obtain ⟨e, -, he⟩ := Finset.mem_image.mp B.2
    rw [← he]
    change (G.componentBlock (Sum.inl e)).toLeft ∈ π.parts
    rw [← externalComponentPartition_part_eq_toLeft_componentBlock]
    exact π.part_mem.2 (Finset.mem_univ e)
  · intro B C h
    have hLeft : B.1.1.toLeft = C.1.1.toLeft := congrArg Subtype.val h
    obtain ⟨e, he⟩ := (mem_externallySupportedComponentParts G B.1).1 B.2
    exact Subtype.ext (Subtype.ext (G.componentPartition.eq_of_mem_parts B.1.2 C.1.2 he
      (Finset.mem_toLeft.mp (hLeft ▸ Finset.mem_toLeft.mpr he))))
  · intro P
    obtain ⟨e, -, he⟩ := π.part_surjOn P.2
    exact ⟨⟨externalComponentPart G e, Finset.mem_image_of_mem _ (Finset.mem_univ e)⟩,
      Subtype.ext ((externalComponentPartition_part_eq_toLeft_componentBlock G e).symm.trans he)⟩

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
  rw [allExternalVerticesConnected_iff_reachable_anchor G anchor,
    externallySupportedComponentParts, Finset.eq_singleton_iff_unique_mem]
  refine ⟨fun h => ⟨Finset.mem_image_of_mem _ (Finset.mem_univ anchor), ?_⟩, ?_⟩
  · intro B hB
    obtain ⟨e, -, rfl⟩ := Finset.mem_image.mp hB
    exact Subtype.ext (G.componentBlock_eq_of_reachable (h e).symm)
  · intro h e
    exact (G.componentBlock_eq_iff_reachable _ _).1
      (congrArg Subtype.val (h.2 _ (Finset.mem_image_of_mem _ (Finset.mem_univ e)))).symm

/-- Vacuum components are exactly the complement of the externally supported components
in the full component partition. -/
noncomputable def vacuumComponentParts
    (G : SimpleGraph (External ⊕ Internal)) :
    Finset G.componentPartition.parts :=
  (externallySupportedComponentParts G)ᶜ

@[simp]
theorem mem_vacuumComponentParts
    (G : SimpleGraph (External ⊕ Internal))
    (B : G.componentPartition.parts) :
    B ∈ vacuumComponentParts G ↔
      ComponentIsVacuum (B : Finset (External ⊕ Internal)) := by
  simp [vacuumComponentParts, ComponentIsVacuum]

/-- A graph has no vacuum component exactly when its finite set of vacuum component parts is empty. -/
theorem hasNoVacuumComponent_iff_vacuumComponentParts_eq_empty
    (G : SimpleGraph (External ⊕ Internal)) :
    HasNoVacuumComponent G ↔ vacuumComponentParts G = ∅ := by
  simp only [hasNoVacuumComponent_iff_forall_component_meetsExternal, vacuumComponentParts,
    Finset.compl_eq_empty_iff, Finset.eq_univ_iff_forall, mem_externallySupportedComponentParts]

end Finite

end Common
end SecondQuantization

namespace Combinatorics.VertexDiagram.EvenBlocks

open SecondQuantization.Common

variable {ExternalLabel InternalLabel : Type*} {r E N M : ℕ}
    {T : Finset (Fin N)} {U : Finset (Fin M)}

/-- Restrict interaction-slot relabeling to diagrams without purely vacuum components. -/
noncomputable def vacuumFreeSlotCongrEquiv
    (e : ↥T ≃ ↥U) :
    {d : EvenBlocks r ExternalLabel InternalLabel E N T //
      HasNoVacuumComponent d.vertexGraph} ≃
    {d : EvenBlocks r ExternalLabel InternalLabel E M U //
      HasNoVacuumComponent d.vertexGraph} :=
  Equiv.subtypeEquiv (slotCongrEquiv (E := E) e)
    (fun d => (hasNoVacuumComponent_congr_iff
      (d.slotCongrVertexGraphIso (M := M) e) (Equiv.refl (Fin (2 * E))) e
      (fun _ => rfl) (fun _ => rfl)).symm)

/-- Slot relabeling preserves the vacuum-free fiber over a fixed external partition. -/
noncomputable def fixedPartitionVacuumFreeSlotCongrEquiv
    (e : ↥T ≃ ↥U)
    (π : Finpartition (Finset.univ : Finset (Fin (2 * E)))) :
    {d : {d : EvenBlocks r ExternalLabel InternalLabel E N T //
        HasNoVacuumComponent d.vertexGraph} //
      externalComponentPartition d.1.vertexGraph = π} ≃
    {d : {d : EvenBlocks r ExternalLabel InternalLabel E M U //
        HasNoVacuumComponent d.vertexGraph} //
      externalComponentPartition d.1.vertexGraph = π} :=
  Equiv.subtypeEquiv (vacuumFreeSlotCongrEquiv
    (E := E) e) (fun d => by
    change externalComponentPartition d.1.vertexGraph = π ↔
      externalComponentPartition (d.1.slotCongr (M := M) e).vertexGraph = π
    rw [externalComponentPartition_congr_of_external_fixed
      (d.1.slotCongrVertexGraphIso (M := M) e) (fun _ => rfl)])

end Combinatorics.VertexDiagram.EvenBlocks
