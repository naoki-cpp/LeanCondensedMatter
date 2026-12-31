import Mathlib.Data.Nat.Dist
import LeanCondensedMatter.Math.Analysis.OrderedSimplex.Integral

set_option linter.style.header false

/-!
# Cutting an ordered simplex at a fixed time

For `0 ≤ c ≤ β`, the decreasing time coordinates split into an initial
block above `c` and a remaining block below it. The cut integral exposes
the outer coordinates on `[c, β]` and then integrates the remaining
coordinates on `[0, c]`. Summing over the possible sizes of the initial
block recovers the full ordered-simplex integral.

For piecewise integrands, measurable local boundedness of each feasible
branch suffices. The original function only needs to agree with those
branches at strictly decreasing times in `(0, β)` away from the cuts.
Any finite set of cuts partitions the simplex by cumulative coordinate counts.
A finite label may group these counts into sectors. No product structure is required.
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

private theorem measurableLocallyBounded_mask {n : ℕ} {f : (Fin n → ℝ) → ℂ}
    (hf : MeasurableLocallyBounded f) {p : (Fin n → ℝ) → Prop} [DecidablePred p]
    (hs : MeasurableSet {σ | p σ}) :
    MeasurableLocallyBounded (fun σ => if p σ then f σ else 0) := by
  refine ⟨Measurable.ite hs hf.1 measurable_const, ?_⟩
  intro K hK
  refine ((hf.2 K hK).union (isCompact_singleton (x := (0 : ℂ))).isBounded).subset ?_
  rintro _ ⟨σ, hσ, rfl⟩
  dsimp only
  split
  · exact Or.inl (mem_image_of_mem _ hσ)
  · exact Or.inr rfl

private theorem measurableLocallyBounded_cut {n : ℕ} {f : (Fin n → ℝ) → ℂ}
    (hf : MeasurableLocallyBounded f) (c : ℝ) (k : ℕ) :
    MeasurableLocallyBounded (fun σ => if orderedSimplexAboveCutCount c σ = k then f σ else 0) := by
  exact measurableLocallyBounded_mask hf
    ((measurable_aboveCutCount (n := n) c) (measurableSet_singleton k))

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
    (hβ : 0 ≤ β) (hbc : β ≤ c) (f : (Fin n → ℝ) → ℂ) (hf : MeasurableLocallyBounded f) :
    orderedSimplexIntegral n β (fun σ => if orderedSimplexAboveCutCount c σ = k then f σ else 0) =
      if k = 0 then orderedSimplexIntegral n β f else 0 := by
  have hg : MeasurableLocallyBounded (fun σ => if k = 0 then f σ else 0) := by
    by_cases hk : k = 0
    · simpa only [hk, ↓reduceIte] using hf
    · simpa only [hk, ↓reduceIte] using (measurableLocallyBounded_const (X := Fin n → ℝ) 0)
  have h := orderedSimplexIntegral_congr_of_strictAnti (s := ∅) (by simp) n β hβ
    (fun σ => if orderedSimplexAboveCutCount c σ = k then f σ else 0)
    (fun σ => if k = 0 then f σ else 0) hg (by
      intro σ _ hσ
      rw [aboveCutCount_eq_zero (fun i => (hσ i).1.2.le.trans hbc)]
      simp [eq_comm])
  by_cases hk : k = 0 <;> simpa [hk] using h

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
      rw [orderedSimplexIntegral_succ n β F hG]
      change (∫ t in (0 : ℝ)..β, G t) = _
      rw [← integral_add_adjacent_intervals hGc hGcb]
      have hlow : (∫ t in (0 : ℝ)..c, G t) =
          if k = 0 then orderedSimplexIntegral (n + 1) c f else 0 := by
        change orderedSimplexIntegral (n + 1) c F = _
        exact orderedSimplexIntegral_cut_below (n + 1) k hc le_rfl f hf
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
                simp [G, F, aboveCutCount_cons, ht.1]
              _ = 0 := by simp
          rw [hhigh, add_zero]
      | succ k =>
          have hhigh : Set.EqOn G
              (fun t => orderedSimplexCutIntegral n k c t (fun rest => f (Fin.cons t rest)))
              (Set.Ioc c β) := by
            intro t ht
            simpa [G, F, aboveCutCount_cons, ht.1] using ih k ht.1.le _ (hf.finCons t)
          have _hint : IntervalIntegrable
              (fun t => orderedSimplexCutIntegral n k c t (fun rest => f (Fin.cons t rest)))
              volume c β := hGcb.congr (by simpa only [Set.uIoc_of_le hcb] using hhigh)
          simp only [Nat.succ_ne_zero, ite_false, zero_add, orderedSimplexCutIntegral]
          exact integral_congr_Ioo_of_le hcb fun _ ht => hhigh (Set.Ioo_subset_Ioc_self ht)

/-- Partition by any finite family of time cuts. The label can retain all
cumulative counts or group them into coarser sectors. Only the branches on
the strict chamber away from the cuts determine the integral. -/
theorem orderedSimplexIntegral_eq_sum_cuts {ι : Type*} [DecidableEq ι]
    (n : ℕ) {β : ℝ} (hβ : 0 ≤ β) (cuts : Finset ℝ) (s : Finset ι)
    (label : (↥cuts → ℕ) → ι)
    (hs : ∀ σ : Fin n → ℝ, label (fun c => orderedSimplexAboveCutCount c.val σ) ∈ s)
    (f : (Fin n → ℝ) → ℂ) (branch : ι → (Fin n → ℝ) → ℂ)
    (hb : ∀ i ∈ s, MeasurableLocallyBounded (branch i))
    (h : ∀ σ : Fin n → ℝ, StrictAnti σ → (∀ j, σ j ∈ Ioo 0 β \ (↑cuts : Set ℝ)) →
      f σ = branch (label (fun c => orderedSimplexAboveCutCount c.val σ)) σ) :
    orderedSimplexIntegral n β f = ∑ i ∈ s, orderedSimplexIntegral n β (fun σ =>
      if label (fun c => orderedSimplexAboveCutCount c.val σ) = i then branch i σ else 0) := by
  let counts (σ : Fin n → ℝ) (c : ↥cuts) := orderedSimplexAboveCutCount c.val σ
  have hm : Measurable counts := measurable_pi_iff.mpr fun c => measurable_aboveCutCount c.val
  let sector (i : ι) (σ : Fin n → ℝ) := if label (counts σ) = i then branch i σ else 0
  have hsec (i : ι) (hi : i ∈ s) : MeasurableLocallyBounded (sector i) :=
    measurableLocallyBounded_mask (hb i hi)
      (hm (Set.to_countable {u | label u = i}).measurableSet)
  change _ = ∑ i ∈ s, orderedSimplexIntegral n β (sector i)
  rw [← orderedSimplexIntegral_finsetSum_of_measurableLocallyBounded s n β sector hsec]
  apply orderedSimplexIntegral_congr_of_strictAnti (cuts.finite_toSet.measure_zero volume) n β hβ
  · exact MeasurableLocallyBounded.finsetSum _ sector hsec
  intro σ ha hσ
  simpa [sector, counts, hs σ] using h σ ha hσ

/-- A piecewise integrand may be replaced in each cut sector by its
corresponding branch. Agreement is only required on the strict ordered
chamber and for the relevant count; the branches may couple the coordinates
and need not agree at the cut. -/
theorem orderedSimplexIntegral_eq_sum_cut_of_eq (n : ℕ) {c β : ℝ}
    (hc : 0 ≤ c) (hcb : c ≤ β) (f : (Fin n → ℝ) → ℂ)
    (branch : ℕ → (Fin n → ℝ) → ℂ)
    (hbranch : ∀ k ≤ n, MeasurableLocallyBounded (branch k))
    (h : ∀ σ : Fin n → ℝ, StrictAnti σ → (∀ i, σ i ∈ Ioo 0 β \ {c}) →
      f σ = branch (orderedSimplexAboveCutCount c σ) σ) :
    orderedSimplexIntegral n β f =
      ∑ k ∈ Finset.range (n + 1), orderedSimplexCutIntegral n k c β (branch k) := by
  classical
  have hm (σ : Fin n → ℝ) := Finset.mem_range.mpr (Nat.lt_succ_of_le (aboveCutCount_le c σ))
  refine (orderedSimplexIntegral_eq_sum_cuts n (hc.trans hcb) {c} (Finset.range (n + 1))
    (fun u => u ⟨c, by simp⟩) hm f branch
    (fun k hk => hbranch k (Nat.le_of_lt_succ (Finset.mem_range.mp hk)))
    (by simpa using h)).trans ?_
  exact Finset.sum_congr rfl fun k hk => orderedSimplexIntegral_cut_eq n k hc hcb _
    (hbranch k (Nat.le_of_lt_succ (Finset.mem_range.mp hk)))

/-- A single fixed-time cut decomposes an ordered-simplex integral into
the sum of its upper-block cardinality sectors. The full integrand may
couple the coordinates of both blocks. -/
theorem orderedSimplexIntegral_eq_sum_cut (n : ℕ) {c β : ℝ}
    (hc : 0 ≤ c) (hcb : c ≤ β) (f : (Fin n → ℝ) → ℂ)
    (hf : MeasurableLocallyBounded f) :
    orderedSimplexIntegral n β f =
      ∑ k ∈ Finset.range (n + 1), orderedSimplexCutIntegral n k c β f := by
  exact orderedSimplexIntegral_eq_sum_cut_of_eq n hc hcb f (fun _ => f)
    (fun _ _ => hf) (fun _ _ _ => rfl)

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
          have hcount (a : ℕ) : a + 1 = k + 1 + m ↔ a = k + m := by omega
          simpa only [aboveCutCount_cons, ite_eq_left (hcd.trans_lt ht.1), hcount] using
            ih k ht.1.le _ (hf.finCons t)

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
    (f : (Fin n → ℝ) → ℂ)
    (branch : ℕ → ℕ → (Fin n → ℝ) → ℂ)
    (hbranch : ∀ k m, k + m ≤ n → MeasurableLocallyBounded (branch k m))
    (h : ∀ σ : Fin n → ℝ, StrictAnti σ → (∀ i, σ i ∈ Ioo 0 β \ {c, d}) →
      f σ = branch (orderedSimplexAboveCutCount d σ)
        (orderedSimplexAboveCutCount c σ - orderedSimplexAboveCutCount d σ) σ) :
    orderedSimplexIntegral n β f =
      ∑ k ∈ Finset.range (n + 1), ∑ m ∈ Finset.range (n - k + 1),
        orderedSimplexTwoCutIntegral n k m c d β (branch k m) := by
  classical
  let cuts : Finset ℝ := {c, d}
  let label (u : ↥cuts → ℕ) : Σ _ : ℕ, ℕ :=
    let k := u ⟨d, by simp [cuts]⟩
    ⟨k, Nat.dist k (u ⟨c, by simp [cuts]⟩)⟩
  let middle (k : ℕ) := if k ≤ n then Finset.range (n - k + 1) else ∅
  let s := (Finset.range (n + 1)).sigma middle
  have hl (σ : Fin n → ℝ) : label (fun t => orderedSimplexAboveCutCount t.val σ) =
      ⟨orderedSimplexAboveCutCount d σ,
        orderedSimplexAboveCutCount c σ - orderedSimplexAboveCutCount d σ⟩ := by
    simp only [label, Nat.dist_eq_sub_of_le (orderedSimplexAboveCutCount_antitone hcd σ)]
  have hs (σ : Fin n → ℝ) : label (fun t => orderedSimplexAboveCutCount t.val σ) ∈ s := by
    have hcount := aboveCutCount_le c σ
    have := orderedSimplexAboveCutCount_antitone hcd σ
    simp only [hl, s, Finset.mem_sigma, middle, ite_eq_left (aboveCutCount_le d σ), Finset.mem_range]
    omega
  have hb (i : Σ _ : ℕ, ℕ) (hi : i ∈ s) : MeasurableLocallyBounded (branch i.1 i.2) := by
    have hk := Nat.le_of_lt_succ (Finset.mem_range.mp (Finset.mem_sigma.mp hi).1)
    simp only [s, Finset.mem_sigma, middle, ite_eq_left hk, Finset.mem_range] at hi
    exact hbranch i.1 i.2 (by omega)
  refine (orderedSimplexIntegral_eq_sum_cuts n (hc.trans (hcd.trans hdβ)) cuts s label hs f
    (fun i => branch i.1 i.2) hb (by simpa only [hl, cuts, Finset.coe_insert,
      Finset.coe_singleton] using h)).trans ?_
  unfold s
  rw [Finset.sum_sigma]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hk' := Nat.le_of_lt_succ (Finset.mem_range.mp hk)
  simp only [middle, ite_eq_left hk']
  refine Finset.sum_congr rfl fun m hm => ?_
  have hm' := Finset.mem_range.mp hm
  rw [← orderedSimplexIntegral_twoCut_eq n k m hc hcd hdβ _ (hbranch k m (by omega))]
  apply orderedSimplexIntegral_congr
  intro σ
  have := orderedSimplexAboveCutCount_antitone hcd σ
  simp only [hl, Sigma.mk.inj_iff, heq_eq_eq]
  split_ifs <;> first | rfl | omega

/-- The two fixed cuts decompose the full ordered simplex into its
three-interval sectors. The middle cardinality ranges from zero to the
remaining order after choosing the upper cardinality. -/
theorem orderedSimplexIntegral_eq_sum_twoCut (n : ℕ) {c d β : ℝ}
    (hc : 0 ≤ c) (hcd : c ≤ d) (hdβ : d ≤ β)
    (f : (Fin n → ℝ) → ℂ) (hf : MeasurableLocallyBounded f) :
    orderedSimplexIntegral n β f =
      ∑ k ∈ Finset.range (n + 1), ∑ m ∈ Finset.range (n - k + 1),
        orderedSimplexTwoCutIntegral n k m c d β f := by
  exact orderedSimplexIntegral_eq_sum_twoCut_of_eq n hc hcd hdβ f (fun _ _ => f)
    (fun _ _ _ => hf) (fun _ _ _ => rfl)

end
end intervalIntegral
