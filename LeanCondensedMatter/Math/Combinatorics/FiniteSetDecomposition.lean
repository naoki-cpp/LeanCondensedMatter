import Mathlib.Data.Finset.Basic
import Mathlib.Logic.Equiv.Set
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.EquivFin

set_option linter.style.header false

/-!
# Finite-set decompositions

Equivalences for finite sets decomposed into owner fibers or a subset and its relative complement,
and finite images and subtype reindexing induced by binary sum equivalences. These constructions
are independent of the partition lattice and of order-preserving shuffles.
-/

namespace Combinatorics

/-- A finite set is the dependent disjoint union of subfinsets classified by an owner map.
The fibers may be empty; each must contain exactly the elements with its specified owner. -/
noncomputable def equivSigmaSubfinsets {α ι : Type*}
    (t : Finset α) (owner : ↥t → ι) (fiber : ι → Finset α)
    (hfiber : ∀ i, fiber i ⊆ t)
    (hmem : ∀ (i : ι) (x : ↥t), (x : α) ∈ fiber i ↔ owner x = i) :
    ↥t ≃ Σ i, ↥(fiber i) :=
  (Equiv.sigmaFiberEquiv owner).symm.trans
    (Equiv.sigmaCongrRight fun i =>
      { toFun := fun x => ⟨x.1.1, (hmem i x.1).2 x.2⟩
        invFun := fun x => ⟨⟨x.1, hfiber i x.2⟩,
          (hmem i ⟨x.1, hfiber i x.2⟩).1 x.2⟩
        left_inv := fun _ => Subtype.ext rfl
        right_inv := fun _ => Subtype.ext rfl })

variable {α : Type*} [DecidableEq α]

/-- A finite set is its subset together with the relative complement. -/
def subsetSumSdiffEquiv {S T : Finset α} (h : T ⊆ S) : ↥T ⊕ ↥(S \ T) ≃ ↥S :=
  (Equiv.Finset.union T (S \ T)
    (disjoint_sdiff_self_right : Disjoint T (S \ T))).trans
    (Equiv.subtypeEquivProp (by
      simpa only [Finset.union_sdiff_of_subset h]))

@[simp]
theorem subsetSumSdiffEquiv_inl_apply {S T : Finset α} (h : T ⊆ S) (x : ↥T) :
    subsetSumSdiffEquiv h (Sum.inl x) = ⟨x.1, h x.2⟩ := by
  apply Subtype.ext
  rfl

@[simp]
theorem subsetSumSdiffEquiv_inr_apply {S T : Finset α} (h : T ⊆ S) (x : ↥(S \ T)) :
    subsetSumSdiffEquiv h (Sum.inr x) =
      ⟨x.1, (Finset.mem_sdiff.mp x.2).1⟩ := by
  apply Subtype.ext
  rfl

end Combinatorics

namespace Combinatorics
namespace SumEquiv

variable {α β γ : Type*}

/-- Target points occupied by the left summand of an equivalence. -/
def leftImage [Fintype α] [DecidableEq γ] (e : α ⊕ β ≃ γ) : Finset γ :=
  Finset.univ.image (fun a => e (Sum.inl a))

/-- Target points occupied by the right summand of an equivalence. -/
def rightImage [Fintype β] [DecidableEq γ] (e : α ⊕ β ≃ γ) : Finset γ :=
  leftImage ((Equiv.sumComm β α).trans e)

@[simp]
theorem card_leftImage [Fintype α] [DecidableEq γ] (e : α ⊕ β ≃ γ) :
    (leftImage e).card = Fintype.card α := by
  rw [leftImage, Finset.card_image_of_injective _
    (fun _ _ h => Sum.inl.inj (e.injective h))]
  simp

@[simp]
theorem card_rightImage [Fintype β] [DecidableEq γ] (e : α ⊕ β ≃ γ) :
    (rightImage e).card = Fintype.card β :=
  card_leftImage ((Equiv.sumComm β α).trans e)

@[simp]
theorem mem_leftImage_iff [Fintype α] [DecidableEq γ]
    (e : α ⊕ β ≃ γ) (x : γ) :
    x ∈ leftImage e ↔ ∃ a : α, e (Sum.inl a) = x := by
  simp [leftImage]

@[simp]
theorem mem_rightImage_iff [Fintype β] [DecidableEq γ]
    (e : α ⊕ β ≃ γ) (x : γ) :
    x ∈ rightImage e ↔ ∃ b : β, e (Sum.inr b) = x := by
  exact mem_leftImage_iff ((Equiv.sumComm β α).trans e) x

/-- The right image is exactly the complement of the left image. -/
theorem mem_rightImage_iff_not_mem_leftImage
    [Fintype α] [Fintype β] [DecidableEq γ]
    (e : α ⊕ β ≃ γ) (x : γ) :
    x ∈ rightImage e ↔ x ∉ leftImage e := by
  rw [mem_rightImage_iff e x, mem_leftImage_iff e x]
  change x ∈ Set.range (e ∘ Sum.inr) ↔
    x ∈ (Set.range (e ∘ Sum.inl))ᶜ
  rw [Set.range_comp, Set.range_comp, ← Set.compl_range_inl, e.image_compl]

/-- Finset form of the right-image/complement identity. -/
theorem rightImage_eq_sdiff_leftImage
    [Fintype α] [Fintype β] [Fintype γ] [DecidableEq γ]
    (e : α ⊕ β ≃ γ) :
    rightImage e = (Finset.univ : Finset γ) \ leftImage e := by
  ext x
  simp only [Finset.mem_sdiff, Finset.mem_univ, true_and]
  exact mem_rightImage_iff_not_mem_leftImage e x

/-- The left summand is equivalent to the subtype of target points in its image. -/
noncomputable def leftSubtypeEquiv [Fintype α] [DecidableEq γ]
    (e : α ⊕ β ≃ γ) : α ≃ ↥(leftImage e) :=
  (Equiv.ofInjective (fun a : α => e (Sum.inl a))
      (fun _ _ h => Sum.inl.inj (e.injective h))).trans
    (Equiv.subtypeEquivProp (by
      ext x
      simp [leftImage]))

/-- The right summand is equivalent to the subtype of target points in its image. -/
noncomputable def rightSubtypeEquiv [Fintype β] [DecidableEq γ]
    (e : α ⊕ β ≃ γ) : β ≃ ↥(rightImage e) :=
  leftSubtypeEquiv ((Equiv.sumComm β α).trans e)

@[simp]
theorem leftSubtypeEquiv_val [Fintype α] [DecidableEq γ]
    (e : α ⊕ β ≃ γ) (a : α) :
    ((leftSubtypeEquiv e a : ↥(leftImage e)) : γ) = e (Sum.inl a) := by
  rfl

@[simp]
theorem rightSubtypeEquiv_val [Fintype β] [DecidableEq γ]
    (e : α ⊕ β ≃ γ) (b : β) :
    ((rightSubtypeEquiv e b : ↥(rightImage e)) : γ) = e (Sum.inr b) := by
  rfl

end SumEquiv
end Combinatorics
