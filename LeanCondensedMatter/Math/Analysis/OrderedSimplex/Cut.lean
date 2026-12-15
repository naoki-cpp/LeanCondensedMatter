import LeanCondensedMatter.Math.Analysis.OrderedSimplex.Integral

set_option linter.style.header false

/-!
# Cutting an ordered simplex at a fixed time

For `0 ≤ c ≤ β`, the decreasing time coordinates split into an initial
block above `c` and a remaining block below it. The cut integral exposes
the outer coordinates on `[c, β]` and then integrates the remaining
coordinates on `[0, c]`. Summing over the possible sizes of the initial
block recovers the full ordered-simplex integral.

The result uses measurable local boundedness, not continuity across
the cut. The boundary where a coordinate equals the cut contributes no
extra term. Two cuts subdivide the simplex into three intervals using
cumulative coordinate counts. Neither construction assumes a product integrand.
-/

namespace intervalIntegral

open MeasureTheory Set

noncomputable section

/-- Number of time coordinates strictly above a fixed cut. -/
def orderedSimplexAboveCutCount {n : ℕ} (c : ℝ) (σ : Fin n → ℝ) : ℕ :=
  ∑ i : Fin n, if c < σ i then 1 else 0

private theorem aboveCutCount_le {n : ℕ} (c : ℝ) (σ : Fin n → ℝ) :
    orderedSimplexAboveCutCount c σ ≤ n := by
  calc
    orderedSimplexAboveCutCount c σ ≤ ∑ _ : Fin n, (1 : ℕ) :=
      Finset.sum_le_sum fun i _ => by split_ifs <;> omega
    _ = n := by simp

private theorem aboveCutCount_eq_zero {n : ℕ} {c : ℝ} {σ : Fin n → ℝ}
    (h : ∀ i, σ i ≤ c) : orderedSimplexAboveCutCount c σ = 0 := by
  unfold orderedSimplexAboveCutCount
  exact Finset.sum_eq_zero fun i _ => by simp [not_lt_of_ge (h i)]

private theorem aboveCutCount_cons {n : ℕ} (c t : ℝ) (σ : Fin n → ℝ) :
    orderedSimplexAboveCutCount c (Fin.cons t σ) =
      if c < t then orderedSimplexAboveCutCount c σ + 1 else orderedSimplexAboveCutCount c σ := by
  simp only [orderedSimplexAboveCutCount, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ]
  split_ifs <;> omega

/-- For strictly decreasing coordinates, the points above a fixed cut
are exactly the initial segment of indices of length given by the cut count.
Coordinates equal to the cut belong to the remaining segment. -/
theorem lt_orderedSimplexAboveCutCount_iff {n : ℕ} (c : ℝ)
    (σ : Fin n → ℝ) (hσ : StrictAnti σ) (i : Fin n) :
    i.val < orderedSimplexAboveCutCount c σ ↔ c < σ i := by
  induction n with
  | zero => exact i.elim0
  | succ n ih =>
      have htail : StrictAnti (Fin.tail σ) := by
        intro a b hab
        exact hσ (Fin.succ_lt_succ_iff.mpr hab)
      by_cases h0 : c < σ 0
      · have hcount := aboveCutCount_cons c (σ 0) (Fin.tail σ)
        rw [Fin.cons_self_tail] at hcount
        rw [hcount]
        simp only [h0, ite_true]
        induction i using Fin.cases with
        | zero => simp [h0]
        | succ i =>
            change i.val + 1 < orderedSimplexAboveCutCount c (Fin.tail σ) + 1 ↔
              c < Fin.tail σ i
            have hlt : i.val + 1 < orderedSimplexAboveCutCount c (Fin.tail σ) + 1 ↔
                i.val < orderedSimplexAboveCutCount c (Fin.tail σ) := by omega
            exact hlt.trans (ih (Fin.tail σ) htail i)
      · have hall (j : Fin (n + 1)) : σ j ≤ c :=
          (hσ.antitone (Fin.zero_le j)).trans (le_of_not_gt h0)
        rw [aboveCutCount_eq_zero hall]
        simp [not_lt_of_ge (hall i)]

private theorem measurable_aboveCutCount {n : ℕ} (c : ℝ) :
    Measurable (orderedSimplexAboveCutCount (n := n) c) := by
  unfold orderedSimplexAboveCutCount
  apply Finset.measurable_sum
  intro i _
  exact Measurable.ite
    (measurableSet_lt measurable_const (continuous_apply i).measurable)
    measurable_const measurable_const

private theorem measurableLocallyBounded_cut {n : ℕ} {f : (Fin n → ℝ) → ℂ}
    (hf : MeasurableLocallyBounded f) (c : ℝ) (k : ℕ) :
    MeasurableLocallyBounded (fun σ => if orderedSimplexAboveCutCount c σ = k then f σ else 0) := by
  classical
  have hs : MeasurableSet {σ : Fin n → ℝ | orderedSimplexAboveCutCount c σ = k} :=
    (measurable_aboveCutCount (n := n) c) (measurableSet_singleton k)
  refine ⟨Measurable.ite hs hf.1 measurable_const, ?_⟩
  intro R hR
  obtain ⟨C, hC, hb⟩ := hf.2 R hR
  refine ⟨C, hC, ?_⟩
  intro σ hσ
  change ‖if orderedSimplexAboveCutCount c σ = k then f σ else 0‖ ≤ C
  by_cases hcount : orderedSimplexAboveCutCount c σ = k
  · simpa [hcount] using hb σ hσ
  · simpa [hcount] using hC

/-- Integrate the first `k` latest coordinates above the cut `c`, and the
remaining coordinates below it. Impossible counts contribute zero. This
recursive integral exposes the upper interval without requiring a
coordinate cast or a product representation of the integrand. -/
def orderedSimplexCutIntegral :
    (n k : ℕ) → ℝ → ℝ → ((Fin n → ℝ) → ℂ) → ℂ
  | 0, 0, _, _, f => f Fin.elim0
  | 0, _ + 1, _, _, _ => 0
  | n + 1, 0, c, _, f => orderedSimplexIntegral (n + 1) c f
  | n + 1, k + 1, c, β, f =>
      ∫ t in c..β, orderedSimplexCutIntegral n k c t (fun rest => f (Fin.cons t rest))

private theorem orderedSimplexIntegral_cut_below (n k : ℕ) {c β : ℝ}
    (hβ : 0 ≤ β) (hbc : β ≤ c) (f : (Fin n → ℝ) → ℂ) :
    orderedSimplexIntegral n β (fun σ => if orderedSimplexAboveCutCount c σ = k then f σ else 0) =
      if k = 0 then orderedSimplexIntegral n β f else 0 := by
  have h := orderedSimplexIntegral_congr_of_strictAnti n β hβ
    (fun σ => if orderedSimplexAboveCutCount c σ = k then f σ else 0)
    (fun σ => if k = 0 then f σ else 0) (by
      intro σ _ hσ
      rw [aboveCutCount_eq_zero (fun i => (hσ i).le.trans hbc)]
      simp [eq_comm])
  by_cases hk : k = 0
  · simpa [hk] using h
  · simpa [hk] using h

/-- Restricting the full simplex to exactly `k` coordinates above the cut
equals the iterated integral with `k` upper-interval integrations followed
by the lower simplex. This also accounts for cuts at either endpoint. -/
theorem orderedSimplexIntegral_cut_eq (n k : ℕ) {c β : ℝ}
    (hc : 0 ≤ c) (hcb : c ≤ β) (f : (Fin n → ℝ) → ℂ)
    (hf : MeasurableLocallyBounded f) :
    orderedSimplexIntegral n β (fun σ => if orderedSimplexAboveCutCount c σ = k then f σ else 0) =
      orderedSimplexCutIntegral n k c β f := by
  induction n generalizing k β with
  | zero => cases k <;> simp [orderedSimplexAboveCutCount, orderedSimplexCutIntegral]
  | succ n ih =>
      let F : (Fin (n + 1) → ℝ) → ℂ :=
        fun σ => if orderedSimplexAboveCutCount c σ = k then f σ else 0
      let G : ℝ → ℂ := fun t =>
        orderedSimplexIntegral n t (fun rest => F (Fin.cons t rest))
      have hG : IntervalIntegrable G volume 0 β :=
        (measurableLocallyBounded_cut hf c k).intervalIntegrable_orderedSimplexIntegral_boundary β
      have hβ : 0 ≤ β := hc.trans hcb
      have hGc : IntervalIntegrable G volume 0 c := by
        apply hG.mono_set'
        grind [Set.uIoc, Set.uIcc]
      have hGcb : IntervalIntegrable G volume c β := by
        apply hG.mono_set'
        grind [Set.uIoc, Set.uIcc]
      change orderedSimplexIntegral (n + 1) β F = _
      rw [orderedSimplexIntegral_succ]
      change (∫ t in (0 : ℝ)..β, G t) = _
      rw [← integral_add_adjacent_intervals hGc hGcb]
      have hlow : (∫ t in (0 : ℝ)..c, G t) =
          if k = 0 then orderedSimplexIntegral (n + 1) c f else 0 := by
        change orderedSimplexIntegral (n + 1) c F = _
        exact orderedSimplexIntegral_cut_below (n + 1) k hc le_rfl f
      rw [hlow]
      cases k with
      | zero =>
          change orderedSimplexIntegral (n + 1) c f + (∫ t in c..β, G t) =
            orderedSimplexIntegral (n + 1) c f
          have hhigh : (∫ t in c..β, G t) = 0 := by
            calc
              _ = ∫ t in c..β, (0 : ℂ) := by
                apply integral_congr_Ioo_of_le hcb
                intro t ht
                dsimp only [G, F]
                have hzero : (fun rest : Fin n → ℝ =>
                    if orderedSimplexAboveCutCount c (Fin.cons t rest) = 0 then
                      f (Fin.cons t rest) else 0) = fun _ => (0 : ℂ) := by
                  funext rest
                  simp [aboveCutCount_cons, ht.1]
                rw [hzero, orderedSimplexIntegral_zero_fun]
              _ = 0 := by simp
          rw [hhigh, add_zero]
      | succ k =>
          simp only [Nat.succ_ne_zero, ite_false, zero_add, orderedSimplexCutIntegral]
          apply integral_congr_Ioo_of_le hcb
          intro t ht
          dsimp only [G, F]
          calc
            _ = orderedSimplexIntegral n t
                (fun rest => if orderedSimplexAboveCutCount c rest = k then f (Fin.cons t rest) else 0) := by
              apply orderedSimplexIntegral_congr
              intro rest
              simp [aboveCutCount_cons, ht.1]
            _ = _ := ih k ht.1.le _ (hf.finCons t)

/-- A single fixed-time cut decomposes an ordered-simplex integral into
the sum of its upper-block cardinality sectors. The full integrand may
couple the coordinates of both blocks. -/
theorem orderedSimplexIntegral_eq_sum_cut (n : ℕ) {c β : ℝ}
    (hc : 0 ≤ c) (hcb : c ≤ β) (f : (Fin n → ℝ) → ℂ)
    (hf : MeasurableLocallyBounded f) :
    orderedSimplexIntegral n β f =
      ∑ k ∈ Finset.range (n + 1), orderedSimplexCutIntegral n k c β f := by
  classical
  calc
    _ = orderedSimplexIntegral n β (fun σ =>
        ∑ k ∈ Finset.range (n + 1), if orderedSimplexAboveCutCount c σ = k then f σ else 0) := by
      apply orderedSimplexIntegral_congr
      intro σ
      have hk : orderedSimplexAboveCutCount c σ ∈ Finset.range (n + 1) :=
        Finset.mem_range.mpr (Nat.lt_succ_of_le (aboveCutCount_le c σ))
      simp [hk]
    _ = _ := by
      rw [orderedSimplexIntegral_finsetSum_of_measurableLocallyBounded
        (Finset.range (n + 1)) n β _ (fun k _ => measurableLocallyBounded_cut hf c k)]
      exact Finset.sum_congr rfl fun k _ => orderedSimplexIntegral_cut_eq n k hc hcb f hf

/-- A piecewise integrand may be replaced in each cut sector by its
corresponding branch. Agreement is only required on the strict ordered
chamber and for the relevant count; the branches may couple the coordinates
and need not agree at the cut. -/
theorem orderedSimplexIntegral_eq_sum_cut_of_eq (n : ℕ) {c β : ℝ}
    (hc : 0 ≤ c) (hcb : c ≤ β) (f : (Fin n → ℝ) → ℂ)
    (hf : MeasurableLocallyBounded f)
    (branch : ℕ → (Fin n → ℝ) → ℂ)
    (hbranch : ∀ k ≤ n, MeasurableLocallyBounded (branch k))
    (h : ∀ σ : Fin n → ℝ, StrictAnti σ → (∀ i, σ i < β) →
      f σ = branch (orderedSimplexAboveCutCount c σ) σ) :
    orderedSimplexIntegral n β f =
      ∑ k ∈ Finset.range (n + 1), orderedSimplexCutIntegral n k c β (branch k) := by
  rw [orderedSimplexIntegral_eq_sum_cut n hc hcb f hf]
  apply Finset.sum_congr rfl
  intro k hk
  have hkn : k ≤ n := Nat.le_of_lt_succ (Finset.mem_range.mp hk)
  rw [← orderedSimplexIntegral_cut_eq n k hc hcb f hf,
    ← orderedSimplexIntegral_cut_eq n k hc hcb (branch k) (hbranch k hkn)]
  apply orderedSimplexIntegral_congr_of_strictAnti n β (hc.trans hcb)
  intro σ hanti hbound
  by_cases hcount : orderedSimplexAboveCutCount c σ = k
  · simpa [hcount] using h σ hanti hbound
  · simp [hcount]

/-- Moving a cut to a later time cannot increase the number of coordinates above it. -/
theorem orderedSimplexAboveCutCount_antitone {n : ℕ} {c d : ℝ} (hcd : c ≤ d)
    (σ : Fin n → ℝ) :
    orderedSimplexAboveCutCount d σ ≤ orderedSimplexAboveCutCount c σ := by
  unfold orderedSimplexAboveCutCount
  apply Finset.sum_le_sum
  intro i _
  by_cases hd : d < σ i
  · simp [hd, hcd.trans_lt hd]
  · simp [hd]

/-- Integrate `k` coordinates above the upper cut `d`, then `m`
coordinates between the cuts `c` and `d`, and finally the remaining
coordinates below `c`. The latest coordinates remain outermost.
The middle and lower intervals use the existing single-cut integral. -/
def orderedSimplexTwoCutIntegral :
    (n k m : ℕ) → ℝ → ℝ → ℝ → ((Fin n → ℝ) → ℂ) → ℂ
  | n, 0, m, c, d, _, f => orderedSimplexCutIntegral n m c d f
  | 0, _ + 1, _, _, _, _, _ => 0
  | n + 1, k + 1, m, c, d, β, f =>
      ∫ t in d..β, orderedSimplexTwoCutIntegral n k m c d t (fun rest => f (Fin.cons t rest))

private theorem orderedSimplexCutIntegral_lowerMask_eq_twoCut
    (n k m : ℕ) {c d β : ℝ} (hc : 0 ≤ c) (hcd : c ≤ d) (hdβ : d ≤ β)
    (f : (Fin n → ℝ) → ℂ) (hf : MeasurableLocallyBounded f) :
    orderedSimplexCutIntegral n k d β
      (fun σ => if orderedSimplexAboveCutCount c σ = k + m then f σ else 0) =
      orderedSimplexTwoCutIntegral n k m c d β f := by
  induction n generalizing k β with
  | zero =>
      cases k <;> cases m <;>
        simp [orderedSimplexCutIntegral, orderedSimplexTwoCutIntegral, orderedSimplexAboveCutCount]
  | succ n ih =>
      cases k with
      | zero =>
          simpa [orderedSimplexCutIntegral, orderedSimplexTwoCutIntegral] using
            orderedSimplexIntegral_cut_eq (n + 1) m hc hcd f hf
      | succ k =>
          simp only [orderedSimplexCutIntegral, orderedSimplexTwoCutIntegral]
          apply integral_congr_Ioo_of_le hdβ
          intro t ht
          have hct : c < t := hcd.trans_lt ht.1
          have hfun : (fun rest : Fin n → ℝ =>
              if orderedSimplexAboveCutCount c (Fin.cons t rest) = k + 1 + m
                then f (Fin.cons t rest) else 0) =
              (fun rest => if orderedSimplexAboveCutCount c rest = k + m
                then f (Fin.cons t rest) else 0) := by
            funext rest
            have hcount : orderedSimplexAboveCutCount c rest + 1 = k + 1 + m ↔
                orderedSimplexAboveCutCount c rest = k + m := by omega
            simp only [aboveCutCount_cons, ite_eq_left hct, hcount]
          change orderedSimplexCutIntegral n k d t
            (fun rest => if orderedSimplexAboveCutCount c (Fin.cons t rest) = k + 1 + m
              then f (Fin.cons t rest) else 0) =
            orderedSimplexTwoCutIntegral n k m c d t (fun rest => f (Fin.cons t rest))
          rw [hfun]
          exact ih k ht.1.le _ (hf.finCons t)

/-- Restricting the full simplex to prescribed upper and middle
cardinalities gives the nested three-interval integral. The two count
conditions are cumulative; the upper count is `k` and the count above
the lower cut is `k + m`. -/
theorem orderedSimplexIntegral_twoCut_eq (n k m : ℕ) {c d β : ℝ}
    (hc : 0 ≤ c) (hcd : c ≤ d) (hdβ : d ≤ β)
    (f : (Fin n → ℝ) → ℂ) (hf : MeasurableLocallyBounded f) :
    orderedSimplexIntegral n β (fun σ =>
      if orderedSimplexAboveCutCount d σ = k then
        if orderedSimplexAboveCutCount c σ = k + m then f σ else 0
      else 0) = orderedSimplexTwoCutIntegral n k m c d β f := by
  rw [orderedSimplexIntegral_cut_eq n k (hc.trans hcd) hdβ _
    (measurableLocallyBounded_cut hf c (k + m))]
  exact orderedSimplexCutIntegral_lowerMask_eq_twoCut n k m hc hcd hdβ f hf

/-- The two fixed cuts decompose the full ordered simplex into its
three-interval sectors. The middle cardinality ranges from zero to the
remaining order after choosing the upper cardinality. -/
theorem orderedSimplexIntegral_eq_sum_twoCut (n : ℕ) {c d β : ℝ}
    (hc : 0 ≤ c) (hcd : c ≤ d) (hdβ : d ≤ β)
    (f : (Fin n → ℝ) → ℂ) (hf : MeasurableLocallyBounded f) :
    orderedSimplexIntegral n β f =
      ∑ k ∈ Finset.range (n + 1), ∑ m ∈ Finset.range (n - k + 1),
        orderedSimplexTwoCutIntegral n k m c d β f := by
  classical
  rw [orderedSimplexIntegral_eq_sum_cut n (hc.trans hcd) hdβ f hf]
  apply Finset.sum_congr rfl
  intro k hkRange
  have hkn : k ≤ n := Nat.le_of_lt_succ (Finset.mem_range.mp hkRange)
  rw [← orderedSimplexIntegral_cut_eq n k (hc.trans hcd) hdβ f hf]
  calc
    _ = orderedSimplexIntegral n β (fun σ =>
        ∑ m ∈ Finset.range (n - k + 1),
          if orderedSimplexAboveCutCount d σ = k then
            if orderedSimplexAboveCutCount c σ = k + m then f σ else 0
          else 0) := by
      apply orderedSimplexIntegral_congr
      intro σ
      by_cases hk : orderedSimplexAboveCutCount d σ = k
      · have hle : k ≤ orderedSimplexAboveCutCount c σ := by
          rw [← hk]
          exact orderedSimplexAboveCutCount_antitone hcd σ
        have hm : orderedSimplexAboveCutCount c σ - k ∈ Finset.range (n - k + 1) := by
          apply Finset.mem_range.mpr
          have hb := aboveCutCount_le c σ
          omega
        have hcount (m : ℕ) : orderedSimplexAboveCutCount c σ = k + m ↔
            m = orderedSimplexAboveCutCount c σ - k := by omega
        simp [hk, hcount, hm]
      · simp [hk]
    _ = _ := by
      rw [orderedSimplexIntegral_finsetSum_of_measurableLocallyBounded
        (Finset.range (n - k + 1)) n β _ (fun m _ =>
          measurableLocallyBounded_cut (measurableLocallyBounded_cut hf c (k + m)) d k)]
      exact Finset.sum_congr rfl fun m _ =>
        orderedSimplexIntegral_twoCut_eq n k m hc hcd hdβ f hf

/-- A two-cut sector with more upper and middle coordinates than the
perturbation order is empty. -/
theorem orderedSimplexTwoCutIntegral_eq_zero_of_lt (n k m : ℕ) {c d β : ℝ}
    (hc : 0 ≤ c) (hcd : c ≤ d) (hdβ : d ≤ β) (h : n < k + m)
    (f : (Fin n → ℝ) → ℂ) (hf : MeasurableLocallyBounded f) :
    orderedSimplexTwoCutIntegral n k m c d β f = 0 := by
  rw [← orderedSimplexIntegral_twoCut_eq n k m hc hcd hdβ f hf]
  calc
    _ = orderedSimplexIntegral n β (fun _ => 0) := by
      apply orderedSimplexIntegral_congr
      intro σ
      have hne : orderedSimplexAboveCutCount c σ ≠ k + m := by
        have hb := aboveCutCount_le c σ
        omega
      simp [hne]
    _ = 0 := orderedSimplexIntegral_zero_fun n β

/-- A two-cut piecewise integrand can be integrated using the branch
associated with each feasible pair of upper and middle cardinalities.
The branches may be coupled and need not agree at the cut boundaries. -/
theorem orderedSimplexIntegral_eq_sum_twoCut_of_eq (n : ℕ) {c d β : ℝ}
    (hc : 0 ≤ c) (hcd : c ≤ d) (hdβ : d ≤ β)
    (f : (Fin n → ℝ) → ℂ) (hf : MeasurableLocallyBounded f)
    (branch : ℕ → ℕ → (Fin n → ℝ) → ℂ)
    (hbranch : ∀ k m, k + m ≤ n → MeasurableLocallyBounded (branch k m))
    (h : ∀ σ : Fin n → ℝ, StrictAnti σ → (∀ i, σ i < β) →
      f σ = branch (orderedSimplexAboveCutCount d σ)
        (orderedSimplexAboveCutCount c σ - orderedSimplexAboveCutCount d σ) σ) :
    orderedSimplexIntegral n β f =
      ∑ k ∈ Finset.range (n + 1), ∑ m ∈ Finset.range (n - k + 1),
        orderedSimplexTwoCutIntegral n k m c d β (branch k m) := by
  rw [orderedSimplexIntegral_eq_sum_twoCut n hc hcd hdβ f hf]
  apply Finset.sum_congr rfl
  intro k hk
  apply Finset.sum_congr rfl
  intro m hm
  have hkn : k ≤ n := Nat.le_of_lt_succ (Finset.mem_range.mp hk)
  have hmn : m ≤ n - k := Nat.le_of_lt_succ (Finset.mem_range.mp hm)
  have hkm : k + m ≤ n := by omega
  rw [← orderedSimplexIntegral_twoCut_eq n k m hc hcd hdβ f hf,
    ← orderedSimplexIntegral_twoCut_eq n k m hc hcd hdβ (branch k m) (hbranch k m hkm)]
  apply orderedSimplexIntegral_congr_of_strictAnti n β (hc.trans (hcd.trans hdβ))
  intro σ hanti hbound
  by_cases hupper : orderedSimplexAboveCutCount d σ = k
  · by_cases hlower : orderedSimplexAboveCutCount c σ = k + m
    · have hmiddle : orderedSimplexAboveCutCount c σ - orderedSimplexAboveCutCount d σ = m := by
        omega
      have heq := h σ hanti hbound
      rw [hmiddle, hupper] at heq
      simpa [hupper, hlower] using heq
    · simp [hupper, hlower]
  · simp [hupper]

end
end intervalIntegral
