import LeanCondensedMatter.Math.Combinatorics.SetPartition.FinpartitionProduct
import LeanCondensedMatter.Math.Combinatorics.SetPartition.GraphComponents
import LeanCondensedMatter.Math.Combinatorics.PerfectPairing.VertexDiagram
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Finset.Sum

set_option linter.style.header false

/-!
# Interaction sectors of external-plus-interaction vertex sets

A diagram component is represented as a finite subset of a sum whose right summand is the subtype of
ambient interaction vertices. This module extracts those interaction vertices back into the ambient
finite vertex type.

Each interaction vertex has one component, but a component consisting only of external
vertices has empty interaction sector. Factoring commutative vertex weights does not require
a connected graph or a nonempty interaction sector in every component.
When external vertices hit every component, projecting each part to its external vertices
gives a bijection with the blocks of the pulled-back partition.
-/

namespace SecondQuantization
namespace Common

variable {External Vertex : Type*}

open Classical in
/-- Ambient interaction vertices represented in the right summand of `B`.

Use Mathlib's `Finset.toRight` to identify right-summand membership while retaining
the ambient `S.filter` normal form. This avoids unfolding an injective `Finset.map`
when downstream diagram equivalences are checked by definitional equality. -/
noncomputable def interactionSector {S : Finset Vertex}
    (B : Finset (External ⊕ ↥S)) : Finset Vertex :=
  S.filter fun v => ∃ hv : v ∈ S, (⟨v, hv⟩ : ↥S) ∈ B.toRight

/-- Membership in the interaction sector is membership of the corresponding right-summand vertex. -/
theorem mem_interactionSector {S : Finset Vertex}
    (B : Finset (External ⊕ ↥S)) (v : Vertex) :
    v ∈ interactionSector B ↔
      ∃ hv : v ∈ S, (Sum.inr ⟨v, hv⟩ : External ⊕ ↥S) ∈ B := by
  classical
  simp only [interactionSector, Finset.mem_filter, Finset.mem_toRight]
  exact ⟨And.right, fun h => ⟨h.choose, h⟩⟩

/-- Membership form for a vertex already carrying its ambient-membership proof. -/
@[simp]
theorem mem_interactionSector_subtype {S : Finset Vertex}
    (B : Finset (External ⊕ ↥S)) (v : ↥S) :
    (v : Vertex) ∈ interactionSector B ↔
      (Sum.inr v : External ⊕ ↥S) ∈ B := by
  rw [mem_interactionSector]
  exact ⟨fun ⟨_, h⟩ => h, fun h => ⟨v.2, h⟩⟩

/-- The interaction sector is contained in the ambient interaction-vertex set. -/
theorem interactionSector_subset {S : Finset Vertex}
    (B : Finset (External ⊕ ↥S)) :
    interactionSector B ⊆ S := by
  intro v hv
  exact (mem_interactionSector B v).1 hv |>.choose


/-- A component's interaction sector is the ambient vertex set filtered by any
predicate equivalent to membership of its right-summand vertices. -/
theorem interactionSector_eq_filter {S : Finset Vertex}
    (B : Finset (External ⊕ ↥S)) (p : Vertex → Prop) [DecidablePred p]
    (h : ∀ v : ↥S, (Sum.inr v : External ⊕ ↥S) ∈ B ↔ p v.1) :
    interactionSector B = S.filter p := by
  ext v
  rw [mem_interactionSector, Finset.mem_filter]
  exact ⟨fun ⟨hv, hm⟩ => ⟨hv, (h ⟨v, hv⟩).1 hm⟩,
    fun ⟨hv, hp⟩ => ⟨hv, (h ⟨v, hv⟩).2 hp⟩⟩

/-- The ambient interaction vertices are the dependent disjoint union of the interaction sectors of
the connected components of an external-plus-interaction graph. -/
noncomputable def interactionSectorComponentEquiv
    [DecidableEq External] [Fintype External] [DecidableEq Vertex]
    {S : Finset Vertex} (G : SimpleGraph (External ⊕ ↥S)) :
    ↥S ≃ Σ B : G.componentPartition.parts,
      ↥(interactionSector (B : Finset (External ⊕ ↥S))) :=
  G.componentPartition.equivSigmaSubfinsets S
    (fun v => (Sum.inr v : External ⊕ ↥S))
    (fun _ => Finset.mem_univ _)
    (fun B => interactionSector (B : Finset (External ⊕ ↥S)))
    (fun B => interactionSector_subset (B : Finset (External ⊕ ↥S)))
    (fun B v => mem_interactionSector_subtype
      (B : Finset (External ⊕ ↥S)) v)

/-- The inverse component decomposition preserves the underlying ambient interaction vertex. -/
@[simp]
theorem interactionSectorComponentEquiv_symm_val
    [DecidableEq External] [Fintype External] [DecidableEq Vertex]
    {S : Finset Vertex} (G : SimpleGraph (External ⊕ ↥S))
    (x : Σ B : G.componentPartition.parts,
      ↥(interactionSector (B : Finset (External ⊕ ↥S)))) :
    ((interactionSectorComponentEquiv G).symm x : ↥S).1 = x.2.1 :=
  rfl

/-- The sector label is the component containing the interaction vertex. -/
theorem interactionSectorComponentEquiv_fst
    [DecidableEq External] [Fintype External] [DecidableEq Vertex]
    {S : Finset Vertex} (G : SimpleGraph (External ⊕ ↥S))
    (v : ↥S) :
    ((interactionSectorComponentEquiv G v).1 :
      G.componentPartition.parts).1 = G.componentBlock (Sum.inr v) :=
  rfl

/-- The component interaction sectors exhaust the ambient interaction vertices. -/
theorem sum_interactionSector_card_eq
    [DecidableEq External] [Fintype External] [DecidableEq Vertex]
    {S : Finset Vertex} (G : SimpleGraph (External ⊕ ↥S)) :
    (∑ B : G.componentPartition.parts,
      (interactionSector (B : Finset (External ⊕ ↥S))).card) = S.card := by
  have hcard := Fintype.card_congr (interactionSectorComponentEquiv G)
  simpa [Fintype.card_sigma] using hcard.symm

/-- A commutative product over ambient interaction vertices factors over the interaction sectors of
the connected components. -/
theorem prod_eq_prod_interactionSectors
    [DecidableEq External] [Fintype External] [DecidableEq Vertex]
    {M : Type*} [CommMonoid M] {S : Finset Vertex}
    (G : SimpleGraph (External ⊕ ↥S)) (f : ↥S → M) :
    (∏ v : ↥S, f v) =
      ∏ B : G.componentPartition.parts,
        ∏ v : ↥(interactionSector (B : Finset (External ⊕ ↥S))),
          f ⟨v.1, interactionSector_subset
            (B : Finset (External ⊕ ↥S)) v.2⟩ := by
  let e := interactionSectorComponentEquiv G
  simpa only [Fintype.prod_sigma] using! (Equiv.prod_comp e.symm f).symm

/-- A fixed interaction vertex belongs to the interaction sector of at most one connected
component. -/
theorem interactionSector_component_unique
    [DecidableEq External] [Fintype External] [DecidableEq Vertex]
    {S : Finset Vertex} (G : SimpleGraph (External ⊕ ↥S))
    (v : ↥S) (B C : G.componentPartition.parts)
    (hvB : (v : Vertex) ∈ interactionSector
      (B : Finset (External ⊕ ↥S)))
    (hvC : (v : Vertex) ∈ interactionSector
      (C : Finset (External ⊕ ↥S))) :
    B = C :=
  Subtype.ext (G.componentPartition.eq_of_mem_parts B.2 C.2
    ((mem_interactionSector_subtype B.1 v).1 hvB)
    ((mem_interactionSector_subtype C.1 v).1 hvC))

variable {Internal : Type*}

/-- A proper diagram has an internal vertex and stays connected after each internal-line cut.
External propagators are never cut (Etingof, *Geometry and Quantum Field Theory*, §3.13). -/
def IsOneParticleIrreducible {Leg : Type*} (P : Combinatorics.PairingOn Leg)
    (vertexOf : Leg → External ⊕ Internal) : Prop :=
  Nonempty Internal ∧ P.IsBridgeFreeOn vertexOf (fun v => ∃ i : Internal, v = Sum.inr i)

/-- With exactly one internal vertex, all eligible internal lines are loops.
Thus a single-vertex diagram is 1PI precisely when it is connected
(Etingof, *Geometry and Quantum Field Theory*, §3.13, Def. 3.19 and Fig. 8). -/
theorem isOneParticleIrreducible_iff_preconnected_of_unique_internal
    [Nonempty Internal] [Subsingleton Internal] {Leg : Type*} (P : Combinatorics.PairingOn Leg)
    (vertex : Leg → External ⊕ Internal) :
    IsOneParticleIrreducible P vertex ↔ (P.vertexGraph vertex).Preconnected := by
  refine ⟨fun h => h.2.1, fun h => ⟨inferInstance, h, ?_⟩⟩
  rintro cut ⟨⟨i, hi⟩, ⟨j, hj⟩⟩
  apply (P.preconnected_withoutPair_iff_reachable_endpoints vertex h cut).2
  rw [hi, hj, Subsingleton.elim i j]

/-- Every component of the full diagram contains an external vertex. -/
def HasNoVacuumComponent (G : SimpleGraph (External ⊕ Internal)) : Prop :=
  Function.Surjective (G.connectedComponentMk ∘ Sum.inl)

/-- It suffices to test the internal vertices: each external vertex reaches itself. -/
theorem hasNoVacuumComponent_iff_reachable_internal (G : SimpleGraph (External ⊕ Internal)) :
    HasNoVacuumComponent G ↔ ∀ i : Internal, ∃ e : External, G.Reachable (.inl e) (.inr i) := by
  rw [HasNoVacuumComponent, G.surjective_componentMk_comp_iff]
  exact ⟨fun h i => h (.inr i), fun h => Sum.rec (fun e => ⟨e, .refl _⟩) h⟩

section Finite

variable [Fintype External] [Fintype Internal]
  [DecidableEq External] [DecidableEq Internal]

private theorem HasNoVacuumComponent.exists_mem_part
    {G : SimpleGraph (External ⊕ Internal)} (h : HasNoVacuumComponent G)
    (B : G.componentPartition.parts) : ∃ e : External, Sum.inl e ∈ B.val := by
  obtain ⟨v, -, hv⟩ := G.componentPartition.part_surjOn B.2
  obtain ⟨e, he⟩ := (G.surjective_componentMk_comp_iff Sum.inl).1 h v
  exact ⟨e, hv ▸ (G.mem_componentBlock v (Sum.inl e)).2 he⟩

/-- The external block of a vertex is the left sector of its full graph component. -/
theorem componentPartitionAlong_inl_part
    (G : SimpleGraph (External ⊕ Internal)) (e : External) :
    (G.componentPartitionAlong Sum.inl).part e =
      Finset.toLeft (G.componentBlock (Sum.inl e)) := by
  classical
  ext b
  rw [SimpleGraph.mem_componentPartitionAlong_part, Finset.mem_toLeft, G.mem_componentBlock]
  exact G.reachable_comm

/-- In a vacuum-free graph, projecting components onto external vertices is bijective. -/
noncomputable def vacuumFreeComponentsEquivExternalBlocks
    (G : SimpleGraph (External ⊕ Internal))
    (hVac : HasNoVacuumComponent G) :
    G.componentPartition.parts ≃
      (G.componentPartitionAlong Sum.inl).parts := by
  classical
  refine Equiv.ofBijective (fun B => ⟨B.1.toLeft, ?_⟩) ⟨?_, ?_⟩
  · obtain ⟨e, he⟩ := hVac.exists_mem_part B
    rw [← (G.componentBlock_eq_iff_mem B.2 _).2 he,
      ← componentPartitionAlong_inl_part]
    exact Finpartition.part_mem _ |>.2 (Finset.mem_univ e)
  · intro B C h
    have hLeft : B.1.toLeft = C.1.toLeft := congrArg Subtype.val h
    obtain ⟨e, he⟩ := hVac.exists_mem_part B
    exact Subtype.ext (G.componentPartition.eq_of_mem_parts B.2 C.2 he
      (Finset.mem_toLeft.mp (hLeft ▸ Finset.mem_toLeft.mpr he)))
  · intro P
    obtain ⟨e, -, he⟩ := (G.componentPartitionAlong Sum.inl).part_surjOn P.2
    exact ⟨G.componentPart (Sum.inl e),
      Subtype.ext ((componentPartitionAlong_inl_part G e).symm.trans he)⟩

/-- The external block of a vacuum-free graph component consists of precisely
the external vertices of that full component. -/
@[simp]
theorem vacuumFreeComponentsEquivExternalBlocks_apply
    (G : SimpleGraph (External ⊕ Internal))
    (hVac : HasNoVacuumComponent G)
    (B : G.componentPartition.parts) :
    (((vacuumFreeComponentsEquivExternalBlocks G hVac B :
      (G.componentPartitionAlong Sum.inl).parts) :
        Finset External)) =
      (B.1 : Finset (External ⊕ Internal)).toLeft := by
  rfl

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
    (fun d => by
      rw [hasNoVacuumComponent_iff_reachable_internal, hasNoVacuumComponent_iff_reachable_internal]
      let φ := d.slotCongrVertexGraphIso (M := M) e
      exact e.forall_congr fun v => exists_congr fun a =>
        (SimpleGraph.Iso.reachable_iff (φ := φ) (u := Sum.inl a) (v := Sum.inr v)).symm)

/-- Slot relabeling preserves the vacuum-free fiber over a fixed external partition. -/
noncomputable def fixedPartitionVacuumFreeSlotCongrEquiv
    (e : ↥T ≃ ↥U)
    (π : Finpartition (Finset.univ : Finset (Fin (2 * E)))) :
    {d : {d : EvenBlocks r ExternalLabel InternalLabel E N T //
        HasNoVacuumComponent d.vertexGraph} //
      d.1.vertexGraph.componentPartitionAlong Sum.inl = π} ≃
    {d : {d : EvenBlocks r ExternalLabel InternalLabel E M U //
        HasNoVacuumComponent d.vertexGraph} //
      d.1.vertexGraph.componentPartitionAlong Sum.inl = π} :=
  Equiv.subtypeEquiv (vacuumFreeSlotCongrEquiv
    (E := E) e) (fun d => by
    change d.1.vertexGraph.componentPartitionAlong Sum.inl = π ↔
      (d.1.slotCongr (M := M) e).vertexGraph.componentPartitionAlong Sum.inl = π
    rw [SimpleGraph.Iso.componentPartitionAlong_eq (f := Sum.inl) (g := Sum.inl)
      (d.1.slotCongrVertexGraphIso (M := M) e) (fun _ => rfl)])

end Combinatorics.VertexDiagram.EvenBlocks
