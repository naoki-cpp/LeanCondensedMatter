import LeanCondensedMatter.Math.Analysis.OrderedSimplex.Cut
import LeanCondensedMatter.Math.Combinatorics.Order.StableEvents

set_option linter.style.header false

/-!
# Stable event order at the cuts of an ordered simplex
-/

namespace intervalIntegral

open Combinatorics

noncomputable def countAbove (c : ℝ) (ts : List ℝ) : ℕ :=
  ts.foldr (fun t r => (if c < t then 1 else 0) + r) 0

theorem countAbove_ofFn {n : ℕ} (c : ℝ) (σ : Fin n → ℝ) :
    countAbove c (List.ofFn σ) = intervalIntegral.orderedSimplexAboveCutCount c σ := by
  unfold countAbove intervalIntegral.orderedSimplexAboveCutCount
  induction n with
  | zero => simp
  | succ n ih => simp only [List.ofFn_succ, List.foldr_cons, Fin.sum_univ_succ, ih]

open Classical in
/-- Insert the external slots into the already ordered interaction slots. -/
noncomputable def insertEvents {m n : ℕ} (t : Fin m → ℝ) (σ : Fin n → ℝ)
    (es : List (Fin m)) (vs : List (Fin n)) : List (Fin m ⊕ Fin n) :=
  (es.map Sum.inl).foldr (List.orderedInsert (eventPrecedes t σ)) (vs.map Sum.inr)

/-- A leading insertion splits off exactly the strictly later vertices.
The remaining slots can be processed recursively, even at ties. -/
theorem insertEvents_cons {m n : ℕ} (t : Fin m → ℝ) (σ : Fin n → ℝ)
    (ht : Antitone t) (hσ : Antitone σ) (e : Fin m) (es : List (Fin m))
    (he : ∀ a ∈ es, e ≤ a) (vs : List (Fin n)) (hv : vs.Pairwise (· ≤ ·)) :
    insertEvents t σ (e :: es) vs =
      let k := countAbove (t e) (vs.map σ)
      (vs.take k).map Sum.inr ++ Sum.inl e :: insertEvents t σ es (vs.drop k) := by
  classical
  let R := eventPrecedes t σ
  have hleft (i : Fin n) : R (.inl e) (.inr i) ↔ σ i ≤ t e :=
    (eventPrecedes_iff_of_rank t σ (.inl e) (.inr i) (e.isLt.le.trans (Nat.le_add_right _ i.val))).trans not_lt
  have hhead (l : List (Fin n)) (hl : ∀ i ∈ l, σ i ≤ t e) :
      List.orderedInsert R (.inl e) (insertEvents t σ es l) =
        .inl e :: insertEvents t σ es l := by
    have hall : ∀ y ∈ insertEvents t σ es l, R (.inl e) y := by
      unfold insertEvents
      induction es with
      | nil => simp only [List.map_nil, List.foldr_nil, List.forall_mem_map]; exact fun i hi => (hleft i).2 (hl i hi)
      | cons a zs0 ih =>
        intro y hy
        simp only [List.map_cons, List.foldr_cons, List.mem_orderedInsert] at hy
        rcases hy with rfl | hy
        · exact (eventPrecedes_iff_of_rank t σ (.inl e) (.inl a)
            (he a (by simp))).2 (not_lt.mpr (ht (he a (by simp))))
        exact ih (fun z hz => he z (by simp [hz])) y hy
    generalize insertEvents t σ es l = ys at hall ⊢
    cases ys with
    | nil => rfl
    | cons a zs0 => simp [List.orderedInsert, hall a (by simp)]
  have hskip (a : Fin m) (zs0 : List (Fin m)) (i : Fin n) (l : List (Fin n))
      (ha : ∀ z ∈ a :: zs0, e ≤ z) (hi : t e < σ i) :
      insertEvents t σ (a :: zs0) (i :: l) = .inr i :: insertEvents t σ (a :: zs0) l := by
    suffices ∀ bs : List (Fin m), (∀ z ∈ bs, e ≤ z) →
        insertEvents t σ bs (i :: l) = .inr i :: insertEvents t σ bs l from this _ ha
    intro bs
    induction bs with
    | nil => intro; rfl
    | cons z zs ih =>
      intro hz
      have hn : ¬ eventPrecedes t σ (.inl z) (.inr i) := by
        rw [eventPrecedes_iff_of_rank t σ (.inl z) (.inr i) (z.isLt.le.trans (Nat.le_add_right _ i.val))]
        exact not_not.mpr (lt_of_le_of_lt (ht (hz z (by simp))) hi)
      unfold insertEvents at ih ⊢
      simp only [List.map_cons, List.foldr_cons] at ih ⊢
      rw [ih (fun w hw => hz w (by simp [hw]))]
      simp [List.orderedInsert, hn]
  induction vs with
  | nil => exact hhead [] (by simp)
  | cons i is ih =>
    obtain ⟨hi, his⟩ := List.pairwise_cons.mp hv
    by_cases h : t e < σ i
    · rw [hskip e es i is (List.forall_mem_cons.mpr ⟨le_rfl, he⟩) h, ih his]
      simp [countAbove, h, Nat.one_add]
    · have hl : ∀ j ∈ i :: is, σ j ≤ t e := by
        simp only [List.forall_mem_cons]
        exact ⟨le_of_not_gt h, fun j hj => (hσ (hi j hj)).trans (le_of_not_gt h)⟩
      have hz : ∀ l : List (Fin n), (∀ j ∈ l, σ j ≤ t e) → countAbove (t e) (l.map σ) = 0 := by
        intro l
        induction l with
        | nil => intro; rfl
        | cons j js ih =>
          intro hj
          have hjs := ih (fun z h => hj z (List.mem_cons_of_mem _ h))
          simp only [countAbove, List.map_cons, List.foldr_cons, not_lt.mpr (hj j (by simp)),
            ite_false, zero_add] at hjs ⊢
          exact hjs
      simp only [hz _ hl, List.take_zero, List.map_nil, List.nil_append, List.drop_zero]
      exact hhead _ hl

/-- On the strictly decreasing interaction-time chamber, the stable
two-insertion order consists of the three successive interaction segments
separated by the two external events. Equal-time interactions are placed
after the corresponding external event, and the first external event
precedes the second when their times coincide. -/
theorem stableEventOrder_two_eq_cut {n : ℕ}
    (t : Fin 2 → ℝ) (hcd : t 1 ≤ t 0) (σ : Fin n → ℝ) (hσ : StrictAnti σ) :
    stableEventOrder (m := 2) t σ =
      let l := List.ofFn (fun i : Fin n => (Sum.inr i : (Fin 2 ⊕ Fin n)))
      let k := orderedSimplexAboveCutCount (t 0) σ
      let m := orderedSimplexAboveCutCount (t 1) σ - k
      l.take k ++ Sum.inl 0 ::
        ((l.drop k).take m ++ Sum.inl 1 :: l.drop (k + m)) := by
  classical
  let l := List.ofFn (fun i : Fin n => (Sum.inr i : (Fin 2 ⊕ Fin n)))
  let k := orderedSimplexAboveCutCount (t 0) σ
  let m := orderedSimplexAboveCutCount (t 1) σ - k
  let a : (Fin 2 ⊕ Fin n) := Sum.inl 0
  let b : (Fin 2 ⊕ Fin n) := Sum.inl 1
  let R := eventPrecedes (m := 2) t σ
  let count (e : Fin 2) := orderedSimplexAboveCutCount (t e) σ
  have hsum : k + m = count 1 :=
    Nat.add_sub_of_le (orderedSimplexAboveCutCount_antitone hcd σ)
  -- An external event precedes exactly the suffix at or below its cut, including ties.
  have hcut (e : Fin 2) (i : Fin n) : R (Sum.inl e) (Sum.inr i) ↔ count e ≤ i.val := by
    exact (eventPrecedes_iff_of_rank (m := 2) t
      σ (.inl e) (.inr i) (e.isLt.le.trans (Nat.le_add_right _ i.val))).trans
      ((not_congr (lt_orderedSimplexAboveCutCount_iff _ σ hσ i).symm).trans not_lt)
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
    (eventPrecedes_iff_of_rank (m := 2) t
      σ a b (Nat.zero_le _)).2 (not_lt.mpr hcd)
  -- Insert event 1 first. Event 0 still cuts at k, even when t 0 = t 1.
  have hb := hinsert b _ _ (hsplit 1).1 (hsplit 1).2
  rw [List.take_append_drop, ← hsum, List.take_add, List.append_assoc] at hb
  rw [stableEventOrder_of_antitone _ σ hσ.antitone]
  change List.orderedInsert R a (List.orderedInsert R b l) = _
  rw [hb]
  apply hinsert a _ _ (hsplit 0).1
  rw [List.forall_mem_append, List.forall_mem_cons, ← List.drop_drop]
  exact ⟨fun x hx => (hsplit 0).2 x (List.mem_of_mem_take hx), hab,
    fun x hx => (hsplit 0).2 x (List.mem_of_mem_drop hx)⟩

/-- The ordered product with two fixed insertions is the product of the
three consecutive interaction blocks and the two external operators. -/
theorem stableEventOrder_prod_two_eq_cut
    {A : Type*} [Monoid A] {n : ℕ}
    (t : Fin 2 → ℝ) (hcd : t 1 ≤ t 0) (σ : Fin n → ℝ) (hσ : StrictAnti σ)
    (ext : Fin 2 → A) (vertex : Fin n → A) :
    ((stableEventOrder (m := 2) t σ).map
      (Sum.elim ext vertex)).prod =
      let xs := List.ofFn vertex
      let k := orderedSimplexAboveCutCount (t 0) σ
      let m := orderedSimplexAboveCutCount (t 1) σ - k
      (xs.take k).prod * ext 0 *
        (((xs.drop k).take m).prod * ext 1 * (xs.drop (k + m)).prod) := by
  have _hcut := orderedSimplexAboveCutCount_antitone hcd σ
  rw [stableEventOrder_two_eq_cut t hcd σ hσ]
  simp only [List.map_append, List.map_cons, List.map_take, List.map_drop,
    List.map_ofFn, Function.comp_def, Sum.elim_inr, Sum.elim_inl,
    List.prod_append, List.prod_cons, mul_assoc]

end intervalIntegral
