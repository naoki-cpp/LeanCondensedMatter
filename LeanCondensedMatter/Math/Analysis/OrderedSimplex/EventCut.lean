import LeanCondensedMatter.Math.Analysis.OrderedSimplex.Cut
import LeanCondensedMatter.Math.Combinatorics.Order.StableEvents

set_option linter.style.header false

/-!
# Stable event order at the cuts of an ordered simplex
-/

namespace intervalIntegral

open Combinatorics

/-- Count vertices strictly above a cut. Vertices tied with the insertion stay in the suffix. -/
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

theorem countAbove_drop {n : ℕ} (c : ℝ) (σ : Fin n → ℝ) (ha : StrictAnti σ)
    (k : ℕ) (hk : k ≤ intervalIntegral.orderedSimplexAboveCutCount c σ) :
    countAbove c ((List.ofFn σ).drop k) = intervalIntegral.orderedSimplexAboveCutCount c σ - k := by
  induction k generalizing n with
  | zero => simp [countAbove_ofFn]
  | succ k ih =>
    cases n with
    | zero => simp [intervalIntegral.orderedSimplexAboveCutCount] at hk
    | succ n =>
      have ht := (intervalIntegral.lt_orderedSimplexAboveCutCount_iff c σ ha 0).mp
        (show 0 < intervalIntegral.orderedSimplexAboveCutCount c σ from lt_of_lt_of_le (Nat.succ_pos k) hk)
      have he : intervalIntegral.orderedSimplexAboveCutCount c σ =
          intervalIntegral.orderedSimplexAboveCutCount c (fun i : Fin n => σ i.succ) + 1 := by
        unfold intervalIntegral.orderedSimplexAboveCutCount
        rw [Fin.sum_univ_succ, ite_eq_left ht, add_comm]
      rw [he] at hk ⊢
      rw [Nat.succ_sub_succ_eq_sub, List.ofFn_succ]
      exact ih _ (fun _ _ hij => ha (Fin.succ_lt_succ_iff.mpr hij)) (Nat.le_of_succ_le_succ hk)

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
  have ht : Antitone t := Fin.antitone_iff_succ_le.mpr fun i => by
    rw [Subsingleton.elim i 0]
    exact hcd
  let vs := List.ofFn (id : Fin n → Fin n)
  have hv : vs.Pairwise (· ≤ ·) := List.pairwise_ofFn.mpr fun _ _ hij => hij.le
  have he : stableEventOrder t σ = insertEvents t σ [0, 1] vs := by
    rw [stableEventOrder_of_antitone t σ hσ.antitone]
    simp only [insertEvents, vs, List.map_ofFn, Function.comp_def, id_eq]
    rfl
  rw [he, insertEvents_cons t σ ht hσ.antitone 0 [1] (by simp) vs hv]
  dsimp only
  rw [insertEvents_cons t σ ht hσ.antitone 1 [] (by simp) _ (hv.sublist (List.drop_sublist _ _))]
  have hk := orderedSimplexAboveCutCount_antitone hcd σ
  simp only [vs, List.map_drop, List.map_take, List.map_ofFn, Function.comp_def, id_eq,
    countAbove_ofFn, countAbove_drop _ _ hσ _ hk, insertEvents, List.map_nil, List.foldr_nil,
    List.drop_drop]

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
