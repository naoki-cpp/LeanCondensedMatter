import Mathlib.Algebra.Group.Nat.Even
import Mathlib.Data.Finset.Sort
import Mathlib.Logic.Equiv.Set
import Mathlib.Logic.Equiv.Fin.Basic

set_option linter.style.header false

/-!
# Finite increasing enumerations

Uniqueness of increasing enumerations, and canonical order-preserving
standardization of finite subsets of `Fin`, and order transport for finite-sum ranks.
-/

/-- Half the cardinality of an even finite set, with exact divisibility supplied
by the parity proof. -/
abbrev Finset.halfCard {α : Type*} (S : Finset α) (h : Even S.card) : ℕ :=
  Nat.divExact S.card 2 (by
    obtain ⟨k, hk⟩ := h
    exact ⟨k, hk.trans (Nat.two_mul k).symm⟩)

theorem Finset.halfCard_congr {α : Type*} {S T : Finset α}
    (hS : Even S.card) (hT : Even T.card) (h : S = T) :
    S.halfCard hS = T.halfCard hT := by
  cases h
  rfl

/-- Increasing enumeration of an even finite subset by twice its pair count. -/
noncomputable def Finset.evenOrderIso {α : Type*} [LinearOrder α]
    (S : Finset α) (h : Even S.card) : Fin (2 * S.halfCard h) ≃o ↥S :=
  S.orderIsoOfFin (Nat.two_mul_div_two_of_even h).symm

/-- Restrict a family to an even finite subset in increasing order. -/
noncomputable def Finset.restrictEvenOrder {α Value : Type*} [LinearOrder α]
    (f : α → Value) (S : Finset α) (h : Even S.card) :
    Fin (2 * S.halfCard h) → Value :=
  fun i => f (S.evenOrderIso h i).1

/-- Increasing restriction agrees pointwise after identifying the finite index types. -/
theorem Finset.restrictEvenOrder_eq_of_eq {α Value : Type*} [LinearOrder α]
    (f : α → Value) {S T : Finset α}
    (hS : Even S.card) (hT : Even T.card) (h : S = T)
    (i : Fin (2 * T.halfCard hT)) :
    Finset.restrictEvenOrder f S hS
      ((finCongr (congrArg (2 * ·) (Finset.halfCard_congr hS hT h))).symm i) =
      Finset.restrictEvenOrder f T hT i := by
  cases h
  rfl

/-- Increasing maps from the same finite index type coincide if the second map's
range is contained in the first map's range. -/
theorem StrictMono.eq_of_fin_range_subset {α : Type*} [LinearOrder α]
    {n : ℕ} {f g : Fin n → α} (hf : StrictMono f) (hg : StrictMono g)
    (h : ∀ i, ∃ j, f j = g i) : f = g := by
  classical
  let s := Finset.univ.image f
  have hs : s.card = n := by
    dsimp [s]
    rw [Finset.card_image_of_injective _ hf.injective]
    simp
  exact (Finset.orderEmbOfFin_unique hs
    (fun i => Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩) hf).trans
    (Finset.orderEmbOfFin_unique hs (fun i => by
      obtain ⟨j, hj⟩ := h i
      exact Finset.mem_image.mpr ⟨j, Finset.mem_univ _, hj⟩) hg).symm

/-- An increasing map between finite ordinals of equal size preserves every index. -/
theorem StrictMono.fin_cast_apply {m n : ℕ} {f : Fin m → Fin n} (hf : StrictMono f)
    (h : n = m) (i : Fin m) : Fin.cast h (f i) = i := by
  subst n
  exact congrFun (strictMono_id.eq_of_fin_range_subset hf (fun j => ⟨f j, rfl⟩)).symm i

namespace Combinatorics

/-- The increasing enumeration of the full finite index set has the original index as its rank. -/
theorem univ_orderIsoOfFin_symm_val {n m : ℕ}
    (h : (Finset.univ : Finset (Fin n)).card = m)
    (v : ↥(Finset.univ : Finset (Fin n))) :
    (((Finset.univ : Finset (Fin n)).orderIsoOfFin h).symm v).val = v.val.val := by
  rw [Finset.orderIsoOfFin_symm_apply, Fin.sort_univ, List.idxOf_finRange]

/-- The increasing enumeration of a finite slot set, viewed as a relabeling onto a standard
full slot set whose size is identified by the supplied cardinality equality. -/
noncomputable def standardSlotEquiv {N : ℕ} (T : Finset (Fin N)) {m : ℕ}
    (h : T.card = m) :
    ↥T ≃ ↥(Finset.univ : Finset (Fin m)) :=
  (T.orderIsoOfFin h).toEquiv.symm.trans
    (Equiv.subtypeUnivEquiv (fun x : Fin m => Finset.mem_univ x)).symm

@[simp]
theorem standardSlotEquiv_symm_coe {N : ℕ} (T : Finset (Fin N)) {m : ℕ}
    (h : T.card = m) (v : ↥(Finset.univ : Finset (Fin m))) :
    (((standardSlotEquiv T h).symm v : ↥T) : Fin N) =
      T.orderEmbOfFin h (v : Fin m) := by
  simp [standardSlotEquiv, Finset.coe_orderIsoOfFin_apply]

/-- The rank order induced by `finSumFinEquiv` is preserved and reflected by componentwise
strictly monotone reindexings of a finite sum. -/
theorem finSumFinEquiv_map_val_le_iff
    {m₁ m₂ n₁ n₂ : ℕ}
    {f : Fin m₁ → Fin m₂} {g : Fin n₁ → Fin n₂}
    (hf : StrictMono f) (hg : StrictMono g)
    (a b : Fin m₁ ⊕ Fin n₁) :
    ((finSumFinEquiv (Sum.map f g a) : Fin (m₂ + n₂)).val ≤
      (finSumFinEquiv (Sum.map f g b) : Fin (m₂ + n₂)).val) ↔
    ((finSumFinEquiv a : Fin (m₁ + n₁)).val ≤
      (finSumFinEquiv b : Fin (m₁ + n₁)).val) := by
  cases a <;> cases b
  · simpa using hf.le_iff_le
  · simp; omega
  · simp; omega
  · simpa using hg.le_iff_le

end Combinatorics
