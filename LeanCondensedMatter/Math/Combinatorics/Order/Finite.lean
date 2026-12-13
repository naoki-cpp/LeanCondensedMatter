import Mathlib.Algebra.Group.Nat.Even
import Mathlib.Data.Finset.Sort
import Mathlib.Logic.Equiv.Set
import Mathlib.Logic.Equiv.Fin.Basic

set_option linter.style.header false

/-!
# Finite increasing enumerations

Uniqueness and composition of increasing enumerations, and canonical order-preserving
standardization of finite subsets of `Fin`, and order transport for finite-sum ranks.
-/

/-- Increasing enumeration of an even finite subset by twice its pair count. -/
noncomputable def Finset.evenOrderIso {α : Type*} [LinearOrder α]
    (S : Finset α) (h : Even S.card) : Fin (2 * (S.card / 2)) ≃o ↥S :=
  S.orderIsoOfFin (Nat.two_mul_div_two_of_even h).symm

/-- Restrict a family to an even finite subset in increasing order. -/
noncomputable def Finset.restrictEvenOrder {α Value : Type*} [LinearOrder α]
    (f : α → Value) (S : Finset α) (h : Even S.card) :
    Fin (2 * (S.card / 2)) → Value :=
  fun i => f (S.evenOrderIso h i).1

/-- Increasing restriction agrees pointwise after identifying the finite index types. -/
theorem Finset.restrictEvenOrder_eq_of_eq {α Value : Type*} [LinearOrder α]
    (f : α → Value) {S T : Finset α}
    (hS : Even S.card) (hT : Even T.card) (h : S = T)
    (i : Fin (2 * (T.card / 2))) :
    Finset.restrictEvenOrder f S hS
      ((finCongr (congrArg (fun t : Finset α => 2 * (t.card / 2)) h)).symm i) =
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

/-- Enumerating a finite subset of an increasing enumeration agrees with enumerating its image. -/
theorem Finset.orderEmbOfFin_comp_image
    {α : Type*} [LinearOrder α] {m k : ℕ} (S : Finset α) (hS : S.card = m)
    (B : Finset (Fin m)) (hB : B.card = k) (i : Fin k) :
    (S.orderEmbOfFin hS) (B.orderEmbOfFin hB i) =
      ((B.map (S.orderEmbOfFin hS).toEmbedding).orderEmbOfFin
        (by simp [hB])) i := by
  classical
  let e := S.orderEmbOfFin hS
  let T := B.map e.toEmbedding
  have hcard : T.card = k := by simp [T, hB]
  have hmem (j : Fin k) : e (B.orderEmbOfFin hB j) ∈ T := by
    exact Finset.mem_map.mpr
      ⟨B.orderEmbOfFin hB j, Finset.orderEmbOfFin_mem B hB j, rfl⟩
  have hmono : StrictMono (fun j : Fin k => e (B.orderEmbOfFin hB j)) :=
    e.strictMono.comp (B.orderEmbOfFin hB).strictMono
  have hu := Finset.orderEmbOfFin_unique hcard hmem hmono
  exact congrFun hu i

/-- Nested increasing enumerations agree with the increasing enumeration of the image block. -/
theorem Finset.evenOrderIso_comp_of_eq
    {α : Type*} [LinearOrder α] (S : Finset α) (heven : Even S.card)
    (B : Finset (Fin (2 * (S.card / 2)))) (hB : Even B.card)
    (T : Finset α) (hT : Even T.card)
    (hT_eq : T = B.map
      (S.orderEmbOfFin (Nat.two_mul_div_two_of_even heven).symm).toEmbedding)
    (i : Fin (2 * (B.card / 2))) :
    ((Finset.evenOrderIso S heven)
      ((Finset.evenOrderIso B hB i).1)).1 =
    ((Finset.evenOrderIso T hT)
      (Fin.cast (by simp [hT_eq]) i)).1 := by
  subst T
  classical
  let hcardS : S.card = 2 * (S.card / 2) :=
    (Nat.two_mul_div_two_of_even heven).symm
  let emb := (S.orderEmbOfFin hcardS).toEmbedding
  let T := B.map emb
  have hcardB : B.card = 2 * (B.card / 2) :=
    (Nat.two_mul_div_two_of_even hB).symm
  have hcardT : T.card = 2 * (B.card / 2) := by simpa [T] using hcardB
  have hsize : 2 * (B.card / 2) = 2 * (T.card / 2) := by simp [T]
  have hg := Finset.orderEmbOfFin_comp_image S hcardS B hcardB i
  have hcanon : T.orderIsoOfFin hcardT =
      (Fin.castOrderIso hsize).trans (Finset.evenOrderIso T hT) :=
    Subsingleton.elim _ _
  exact hg.trans (congrArg
    (fun iso : Fin (2 * (B.card / 2)) ≃o ↥T => (iso i).1) hcanon)

namespace Combinatorics

/-- The increasing enumeration of the full finite index set has the original index as its rank. -/
theorem univ_orderIsoOfFin_symm_val {n m : ℕ}
    (h : (Finset.univ : Finset (Fin n)).card = m)
    (v : ↥(Finset.univ : Finset (Fin n))) :
    (((Finset.univ : Finset (Fin n)).orderIsoOfFin h).symm v).val = v.val.val := by
  rw [Finset.orderIsoOfFin_symm_apply, Fin.sort_univ, List.idxOf_finRange]

/-- The canonical enumeration of all finite indices differs from the identity only by a cast. -/
theorem univ_orderIsoOfFin_apply {n : ℕ}
    (h : (Finset.univ : Finset (Fin n)).card = n)
    (v : Fin (Finset.univ : Finset (Fin n)).card) :
    ((Finset.univ : Finset (Fin n)).orderIsoOfFin rfl v).val = Fin.cast h v := by
  apply Fin.ext
  have hv := univ_orderIsoOfFin_symm_val rfl
    ((Finset.univ : Finset (Fin n)).orderIsoOfFin rfl v)
  simpa only [OrderIso.symm_apply_apply, Fin.val_cast] using hv.symm

/-- The increasing enumeration of the full finite index set in even-pair coordinates is a cast. -/
theorem evenOrderIso_univ_apply {n : ℕ}
    (h : Even (Finset.univ : Finset (Fin n)).card)
    (hc : 2 * ((Finset.univ : Finset (Fin n)).card / 2) = n)
    (i : Fin (2 * ((Finset.univ : Finset (Fin n)).card / 2))) :
    ((Finset.univ : Finset (Fin n)).evenOrderIso h i).1 = Fin.cast hc i := by
  apply Fin.ext
  let e := (Finset.univ : Finset (Fin n)).evenOrderIso h
  have hv := univ_orderIsoOfFin_symm_val (Nat.two_mul_div_two_of_even h).symm (e i)
  change (e.symm (e i)).val = (e i).1.val at hv
  simpa only [OrderIso.symm_apply_apply, Fin.val_cast] using hv.symm

/-- The increasing enumeration of a finite slot set, viewed as a relabeling onto a standard
full slot set whose size is identified by the supplied cardinality equality. -/
noncomputable def standardSlotEquivOfCardEq {N : ℕ} (T : Finset (Fin N)) {m : ℕ}
    (h : T.card = m) :
    ↥T ≃ ↥(Finset.univ : Finset (Fin m)) :=
  (T.orderIsoOfFin h).toEquiv.symm.trans
    (Equiv.subtypeUnivEquiv (fun x : Fin m => Finset.mem_univ x)).symm

@[simp]
theorem standardSlotEquivOfCardEq_symm_coe {N : ℕ} (T : Finset (Fin N)) {m : ℕ}
    (h : T.card = m) (v : ↥(Finset.univ : Finset (Fin m))) :
    (((standardSlotEquivOfCardEq T h).symm v : ↥T) : Fin N) =
      T.orderEmbOfFin h (v : Fin m) := by
  simp [standardSlotEquivOfCardEq, Finset.coe_orderIsoOfFin_apply]

/-- The increasing enumeration of a finite slot set, viewed as a relabeling onto the standard full
slot set of the same cardinality. -/
noncomputable def standardSlotEquiv {N : ℕ} (T : Finset (Fin N)) :
    ↥T ≃ ↥(Finset.univ : Finset (Fin T.card)) :=
  standardSlotEquivOfCardEq T rfl

/-- Increasing finite-slot standardization is natural under a strictly monotone equivalence
of the two finite subsets. Arbitrary permutations need not preserve this standardization. -/
theorem standardSlotEquivOfCardEq_comp_of_strictMono
    {N M k : ℕ} (T : Finset (Fin N)) (U : Finset (Fin M))
    (hT : T.card = k) (hU : U.card = k)
    (e : ↥T ≃ ↥U)
    (hmono : StrictMono (fun v : ↥T => (e v).1)) :
    e.trans (standardSlotEquivOfCardEq U hU) =
      standardSlotEquivOfCardEq T hT := by
  let q := T.orderIsoOfFin hT
  have horder :
      (fun j : Fin k => (e (q j)).1) = U.orderEmbOfFin hU := by
    apply Finset.orderEmbOfFin_unique hU
    · intro j
      exact (e (q j)).2
    · exact hmono.comp q.strictMono
  apply Equiv.ext
  intro v
  obtain ⟨j, rfl⟩ := q.surjective v
  have hval : e (q j) = (U.orderIsoOfFin hU) j := by
    apply Subtype.ext
    exact congrFun horder j
  apply Subtype.ext
  change ((U.orderIsoOfFin hU).symm (e (q j)) : Fin k) =
    ((T.orderIsoOfFin hT).symm (q j) : Fin k)
  rw [hval]
  simp [q]


private def finSumRank {m n : ℕ} (event : Fin m ⊕ Fin n) : ℕ :=
  (finSumFinEquiv event : Fin (m + n)).val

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
  change finSumRank (Sum.map f g a) ≤ finSumRank (Sum.map f g b) ↔
    finSumRank a ≤ finSumRank b
  cases a with
  | inl a =>
      cases b with
      | inl b =>
          simpa [finSumRank] using hf.le_iff_le
      | inr b =>
          have ha := a.isLt
          have hfa := (f a).isLt
          simp [finSumRank]
          omega
  | inr a =>
      cases b with
      | inl b =>
          have hb := b.isLt
          have hfb := (f b).isLt
          simp [finSumRank]
          omega
      | inr b =>
          have h : g a ≤ g b ↔ a ≤ b := hg.le_iff_le
          simp [finSumRank] at h ⊢
          omega

end Combinatorics
