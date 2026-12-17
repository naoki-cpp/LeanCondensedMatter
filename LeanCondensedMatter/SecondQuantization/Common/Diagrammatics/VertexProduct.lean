import LeanCondensedMatter.Math.Analysis.OrderedSimplex.Cut
import LeanCondensedMatter.Math.Combinatorics.Order.StableEvents
import LeanCondensedMatter.SecondQuantization.Common.ImaginaryTime.FieldProduct
import Mathlib.LinearAlgebra.Multilinear.Curry

set_option linter.style.header false

/-!
# Time-ordered vertex products

Independent sums at the interaction vertices are multilinear, without commutativity.
On a strict chamber two fixed times cut the ordered product into three segments.
-/

namespace SecondQuantization.Common

open Combinatorics

/-- On the strictly decreasing interaction-time chamber, the stable
two-insertion order consists of the three successive interaction segments
separated by the two external events. Equal-time interactions are placed
after the corresponding external event, and the first external event
precedes the second when their times coincide. -/
theorem stableEventOrder_two_eq_cut {n : ℕ}
    (c d : ℝ) (hcd : c ≤ d) (σ : Fin n → ℝ) (hσ : StrictAnti σ) :
    stableEventOrder (m := 2) (twoPointExternalTimes d c) σ =
      let l := List.ofFn (fun i : Fin n => (Sum.inr i : (Fin 2 ⊕ Fin n)))
      let k := intervalIntegral.orderedSimplexAboveCutCount d σ
      let m := intervalIntegral.orderedSimplexAboveCutCount c σ - k
      l.take k ++ Sum.inl 0 ::
        ((l.drop k).take m ++ Sum.inl 1 :: l.drop (k + m)) := by
  classical
  let l := List.ofFn (fun i : Fin n => (Sum.inr i : (Fin 2 ⊕ Fin n)))
  let k := intervalIntegral.orderedSimplexAboveCutCount d σ
  let m := intervalIntegral.orderedSimplexAboveCutCount c σ - k
  let a : (Fin 2 ⊕ Fin n) := Sum.inl 0
  let b : (Fin 2 ⊕ Fin n) := Sum.inl 1
  let R := eventPrecedes (m := 2) (twoPointExternalTimes d c) σ
  let count (e : Fin 2) := intervalIntegral.orderedSimplexAboveCutCount (twoPointExternalTimes d c e) σ
  have hsum : k + m = count 1 :=
    Nat.add_sub_of_le (intervalIntegral.orderedSimplexAboveCutCount_antitone hcd σ)
  -- An external event precedes exactly the suffix at or below its cut, including ties.
  have hcut (e : Fin 2) (i : Fin n) : R (Sum.inl e) (Sum.inr i) ↔ count e ≤ i.val := by
    exact (eventPrecedes_iff_of_rank (m := 2) (twoPointExternalTimes d c)
      σ (.inl e) (.inr i) (e.isLt.le.trans (Nat.le_add_right _ i.val))).trans
      ((not_congr (intervalIntegral.lt_orderedSimplexAboveCutCount_iff _ σ hσ i).symm).trans not_lt)
  have hsplit (e : Fin 2) :
      (∀ x ∈ l.take (count e), ¬ R (Sum.inl e) x) ∧
      (∀ x ∈ l.drop (count e), R (Sum.inl e) x) := by
    constructor
    · intro x hx
      obtain ⟨j, hj, rfl⟩ := List.mem_take_iff_getElem.mp hx
      simp only [l, List.getElem_ofFn, hcut]
      exact not_le_of_gt (lt_min_iff.mp hj).1
    · intro x hx
      obtain ⟨j, _, rfl⟩ := List.mem_drop_iff_getElem.mp hx
      simp only [l, List.getElem_ofFn, hcut]
      exact Nat.le_add_right _ _
  have hinsert (x : (Fin 2 ⊕ Fin n)) (u v : List ((Fin 2 ⊕ Fin n)))
      (hu : ∀ y ∈ u, ¬ R x y) (hv : ∀ y ∈ v, R x y) :
      List.orderedInsert R x (u ++ v) = u ++ x :: v := by
    have hpre : ∀ y ∈ u, decide (¬ R x y) := fun y hy => by simp [hu y hy]
    rw [List.orderedInsert_eq_take_drop, List.takeWhile_append_of_pos hpre,
      List.dropWhile_append_of_pos hpre]
    cases v with
    | nil => simp
    | cons y ys => simp [hv y (by simp)]
  have hab : R a b :=
    (eventPrecedes_iff_of_rank (m := 2) (twoPointExternalTimes d c)
      σ a b (Nat.zero_le _)).2 (not_lt.mpr hcd)
  -- Insert event 1 first. Event 0 still cuts at k, even when c = d.
  have hb := hinsert b _ _ (hsplit 1).1 (hsplit 1).2
  rw [List.take_append_drop, ← hsum, List.take_add, List.append_assoc] at hb
  rw [stableEventOrder_of_antitone _ σ hσ.antitone]
  change List.orderedInsert R a (List.orderedInsert R b l) = _
  rw [hb]
  apply hinsert a _ _ (hsplit 0).1
  rw [List.forall_mem_append, List.forall_mem_cons, ← List.drop_drop]
  exact ⟨fun x hx => (hsplit 0).2 x (List.mem_of_mem_take hx), hab,
    fun x hx => (hsplit 0).2 x (List.mem_of_mem_drop hx)⟩

/-- Multilinear product in stable event order. The external and interaction
operators need not commute. -/
noncomputable def timeOrderedVertexProduct
    (R A : Type*) [CommSemiring R] [Semiring A] [Algebra R A]
    {m n : ℕ} (times : Fin m → ℝ) (σ : Fin n → ℝ) :
    ((Fin m ⊕ Fin n) → A) →ₘₗ[R] A :=
  MultilinearMap.domDomCongr (stableEventEquiv times σ)
    (MultilinearMap.mkPiAlgebraFin R _ A)

/-- Evaluate the multilinear product by reading the sorted events from left to right. -/
theorem timeOrderedVertexProduct_apply
    (R : Type*) {A : Type*} [CommSemiring R] [Semiring A] [Algebra R A]
    {m n : ℕ} (times : Fin m → ℝ) (σ : Fin n → ℝ)
    (f : (Fin m ⊕ Fin n) → A) :
    timeOrderedVertexProduct R A times σ f =
      ((stableEventOrder times σ).map f).prod := by
  rw [← ofFn_stableEventEquiv, List.map_ofFn]
  rfl

/-- Expanding a finite weighted interaction at every vertex of a stable
mixed-event product gives a sum over independent vertex labels. The
external factors remain fixed; no commutation of the algebra elements
is required. -/
theorem stableEventOrder_prod_sum
    {R A Label : Type*} [CommSemiring R] [Semiring A] [Algebra R A] [Fintype Label]
    {m n : ℕ} (times : Fin m → ℝ) (σ : Fin n → ℝ)
    (ext : Fin m → A) (vertex : Fin n → Label → A) (g : Label → R) :
    ((stableEventOrder times σ).map
      (Sum.elim ext (fun i => ∑ q : Label, g q • vertex i q))).prod =
      ∑ q : Fin n → Label, (∏ i, g (q i)) •
        ((stableEventOrder times σ).map
          (Sum.elim ext (fun i => vertex i (q i)))).prod := by
  classical
  let Q := (timeOrderedVertexProduct R A times σ).currySum ext
  have hQ (F : Fin n → A) :
      Q F = ((stableEventOrder times σ).map (Sum.elim ext F)).prod :=
    timeOrderedVertexProduct_apply R times σ _
  rw [← hQ, Q.map_sum (fun i q => g q • vertex i q)]
  apply Finset.sum_congr rfl
  intro q _
  rw [Q.map_smul_univ (fun i => g (q i)) (fun i => vertex i (q i))]
  simp only [RingHom.id_apply, hQ]

/-- The ordered product with two fixed insertions is the product of the
three consecutive interaction blocks and the two external operators. -/
theorem stableEventOrder_prod_two_eq_cut
    {A : Type*} [Monoid A] {n : ℕ}
    (c d : ℝ) (hcd : c ≤ d) (σ : Fin n → ℝ) (hσ : StrictAnti σ)
    (ext : Fin 2 → A) (vertex : Fin n → A) :
    ((stableEventOrder (m := 2) (twoPointExternalTimes d c) σ).map
      (Sum.elim ext vertex)).prod =
      let xs := List.ofFn vertex
      let k := intervalIntegral.orderedSimplexAboveCutCount d σ
      let m := intervalIntegral.orderedSimplexAboveCutCount c σ - k
      (xs.take k).prod * ext 0 *
        (((xs.drop k).take m).prod * ext 1 * (xs.drop (k + m)).prod) := by
  rw [stableEventOrder_two_eq_cut c d hcd σ hσ]
  simp only [List.map_append, List.map_cons, List.map_take, List.map_drop,
    List.map_ofFn, Function.comp_def, Sum.elim_inr, Sum.elim_inl,
    List.prod_append, List.prod_cons, mul_assoc]

end SecondQuantization.Common
