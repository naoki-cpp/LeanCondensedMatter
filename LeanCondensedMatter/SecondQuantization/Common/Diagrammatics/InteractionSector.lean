import LeanCondensedMatter.Math.Combinatorics.FintypeProduct
import LeanCondensedMatter.Math.Combinatorics.SetPartition.FinpartitionProduct
import LeanCondensedMatter.Math.Combinatorics.SetPartition.GraphComponents
import Mathlib.Data.Finset.Image
import Mathlib.Data.Finset.Sum

set_option linter.style.header false

/-!
# Interaction sectors of external-plus-interaction vertex sets

A diagram component is represented as a finite subset of a sum whose right summand is the subtype of
ambient interaction vertices. This module extracts those interaction vertices back into the ambient
finite vertex type.

This module owns the diagrammatic interpretation while keeping the filtered ambient-vertex normal
form used by the existing component APIs.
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
  unfold interactionSector
  rw [Finset.mem_filter]
  constructor
  · rintro ⟨_, hv, hw⟩
    exact ⟨hv, Finset.mem_toRight.1 hw⟩
  · rintro ⟨hv, hw⟩
    exact ⟨hv, hv, Finset.mem_toRight.2 hw⟩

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

/-- Projecting an interaction vertex into the component-indexed
interaction-sector decomposition recovers exactly its graph connected
component. The owner is the actual component, not a chosen abstract
family label. -/
theorem interactionSectorComponentEquiv_fst
    [DecidableEq External] [Fintype External] [DecidableEq Vertex]
    {S : Finset Vertex} (G : SimpleGraph (External ⊕ ↥S))
    (v : ↥S) :
    ((interactionSectorComponentEquiv G v).1 :
      G.componentPartition.parts).1 = G.componentBlock (Sum.inr v) := by
  let C := (interactionSectorComponentEquiv G v).1
  have hsector :
      v.1 ∈ interactionSector (C.1 : Finset (External ⊕ ↥S)) :=
    (interactionSectorComponentEquiv G v).2.2
  have hmem : (Sum.inr v : External ⊕ ↥S) ∈ C.1 :=
    (mem_interactionSector_subtype C.1 v).1 hsector
  change C.1 = G.componentBlock (Sum.inr v)
  exact ((G.componentBlock_eq_iff_mem C.2 (Sum.inr v)).2 hmem).symm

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
    B = C := by
  apply Subtype.ext
  rw [← (G.componentBlock_eq_iff_mem B.2 (Sum.inr v)).2
    ((mem_interactionSector_subtype B.1 v).1 hvB)]
  exact (G.componentBlock_eq_iff_mem C.2 (Sum.inr v)).2
    ((mem_interactionSector_subtype C.1 v).1 hvC)

end Common
end SecondQuantization
