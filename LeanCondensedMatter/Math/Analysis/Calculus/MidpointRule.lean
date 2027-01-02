import LeanCondensedMatter.Math.Analysis.Calculus.RectangleIntegral
import Mathlib.Topology.Order.ProjIcc
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.UniformSpace.HeineCantor
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Basic.Real.Basic
import Mathlib.Order.Interval.Set.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

set_option linter.style.header false

/-! # Composite midpoint rule on a uniform interval partition -/

namespace MidpointRule

/-- Zero-based quadrature node. A zero-cell partition has no indices. -/
noncomputable def node (a b : ℝ) {n : ℕ} (i : Fin n) : ℝ :=
  a + (b - a) / n * ((i.val : ℝ) + 1 / 2)

/-- Midpoint quadrature is open (DLMF §3.5(iv)): neither endpoint is sampled. -/
theorem node_mem_Ioo {a b : ℝ} (hab : a < b) {n : ℕ} (i : Fin n) : node a b i ∈ Set.Ioo a b := by
  have hn : (0 : ℝ) < n := by exact_mod_cast Nat.zero_lt_of_lt i.isLt
  have hi : (i.val : ℝ) + 1 ≤ n := by exact_mod_cast Nat.succ_le_of_lt i.isLt
  have h := sub_pos.mpr hab
  refine ⟨lt_add_of_pos_right _ (mul_pos (div_pos h hn) (by positivity)), ?_⟩
  unfold node
  rw [add_comm, ← lt_sub_iff_add_lt, div_mul_eq_mul_div, div_lt_iff₀ hn]
  exact mul_lt_mul_of_pos_left (by linarith) h


open MeasureTheory Filter Set
open scoped BigOperators Topology

/-- Weight of a single cell in a uniform square grid. An empty grid has zero weight. -/
noncomputable def squareCellArea (side : ℝ) (n : ℕ) : ℝ :=
  if n = 0 then 0 else (side / n) ^ 2

/-- Product midpoint quadrature on a square with the geometric cell area as weight.
The quadrature is defined for the empty grid by the empty sum. -/
noncomputable def squareSum (a b : ℝ) (f : ℝ × ℝ → ℝ) (n : ℕ) : ℝ :=
  squareCellArea (b - a) n * ∑ ij : Fin n × Fin n, f (node a b ij.1, node a b ij.2)

private theorem tendsto_squareSum_of_continuous {a b : ℝ} (hab : a < b) (f : ℝ × ℝ → ℝ) (hf : Continuous f) :
    Tendsto (squareSum a b f) atTop
      (𝓝 (∫ k in Ico a b ×ˢ Ico a b, f k)) := by
  have _hi := (hf.continuousOn (s := Icc a b ×ˢ Icc a b)).integrableOn_Ico_prod_Ico
  rw [setIntegral_prod_Ico_eq_intervalIntegral hab.le hab.le hf.continuousOn]
  refine Metric.tendsto_atTop.mpr fun ε hε => ?_
  have hba := sub_pos.mpr hab
  let η := ε / (2 * (b - a) ^ 2)
  have hη : 0 < η := by dsimp [η]; positivity
  have hc : IsCompact (Icc a b ×ˢ Icc a b) := isCompact_Icc.prod isCompact_Icc
  obtain ⟨δ, hδ, hδf⟩ := Metric.uniformContinuousOn_iff.mp
    (hc.uniformContinuousOn_of_continuous hf.continuousOn) η hη
  obtain ⟨N, hN⟩ := exists_nat_gt ((b - a) / δ)
  refine ⟨N + 1, fun n hn => ?_⟩
  have hnpos : 0 < n := by omega
  have hnreal : 0 < (n : ℝ) := Nat.cast_pos.mpr hnpos
  let w := (b - a) / (n : ℝ)
  let p (i : ℕ) := a + w * i
  have hw : 0 < w := div_pos hba hnreal
  have hwδ : w < δ := by
    have hNn : (N : ℝ) ≤ n := Nat.cast_le.mpr (by omega)
    apply (div_lt_iff₀ hnreal).mpr
    rw [mul_comm]
    exact (div_lt_iff₀ hδ).mp (hN.trans_le hNn)
  have hp0 : p 0 = a := by simp [p]
  have hpn : p n = b := by
    dsimp [p, w]
    rw [div_mul_cancel₀ _ hnreal.ne']
    ring
  have hpstep (i : ℕ) : p (i + 1) - p i = w := by simp [p, Nat.cast_add]; ring
  have hpmono : Monotone p := fun _ _ hij => by
    exact add_le_add (le_refl a) (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hij) hw.le)
  have hpbox (i : Fin n) : Icc (p i.val) (p (i.val + 1)) ⊆ Icc a b := by
    rw [← hp0, ← hpn]
    exact Icc_subset_Icc (hpmono (Nat.zero_le _)) (hpmono (Nat.succ_le_of_lt i.isLt))
  have htag (i : Fin n) : node a b i ∈ Icc (p i.val) (p (i.val + 1)) := by
    have hmi : node a b i = p i.val + w / 2 := by
      unfold node p w
      ring
    rw [hmi]
    exact ⟨by linarith, by linarith [hpstep i.val]⟩
  have hclose (i : Fin n) {x : ℝ} (hx : x ∈ Icc (p i.val) (p (i.val + 1))) :
      dist (node a b i) x < δ := by
    have hm := htag i
    have hl := hpstep i.val
    rw [Real.dist_eq, abs_lt]
    exact ⟨by linarith [hx.2, hm.1], by linarith [hx.1, hm.2]⟩
  have hpoint (i j : Fin n) {x y : ℝ}
      (hx : x ∈ Icc (p i.val) (p (i.val + 1))) (hy : y ∈ Icc (p j.val) (p (j.val + 1))) :
      ‖f (node a b i, node a b j) - f (x, y)‖ ≤ η := by
    rw [← dist_eq_norm]
    apply le_of_lt (hδf _ ⟨hpbox i (htag i), hpbox j (htag j)⟩ _ ⟨hpbox i hx, hpbox j hy⟩ ?_)
    rw [Prod.dist_eq, max_lt_iff]
    exact ⟨hclose i hx, hclose j hy⟩
  have hfy (x : ℝ) : Continuous fun y => f (x, y) :=
    hf.comp (continuous_const.prodMk continuous_id)
  have hfx (l u : ℝ) : Continuous fun x => ∫ y in l..u, f (x, y) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := fun (x y : ℝ) => f (x, y)) hf l u
  have hsplit (g : ℝ → ℝ) (hg : Continuous g) :
      (∑ i : Fin n, ∫ x in p i.val..p (i.val + 1), g x) = ∫ x in a..b, g x := by
    rw [Fin.sum_univ_eq_sum_range (fun i => ∫ x in p i..p (i + 1), g x),
      intervalIntegral.sum_integral_adjacent_intervals (fun k _ => hg.intervalIntegrable (p k) (p (k + 1))),
      hp0, hpn]
  have hsum :
      (∫ x in a..b, ∫ y in a..b, f (x, y)) =
        ∑ i : Fin n, ∑ j : Fin n, ∫ x in p i.val..p (i.val + 1),
          ∫ y in p j.val..p (j.val + 1), f (x, y) := by
    rw [← hsplit _ (hfx a b)]
    refine Finset.sum_congr rfl fun i _ => ?_
    have _hblocks : IntervalIntegrable
        (fun x => ∑ j : Fin n, ∫ y in p j.val..p (j.val + 1), f (x, y))
        volume (p i.val) (p (i.val + 1)) :=
      (continuous_finsetSum _ fun j _ => hfx (p j.val) (p (j.val + 1))).intervalIntegrable _ _
    rw [← intervalIntegral.integral_finsetSum (s := (Finset.univ : Finset (Fin n))) (fun j _ =>
      (hfx (p j.val) (p (j.val + 1))).intervalIntegrable _ _)]
    exact intervalIntegral.integral_congr fun x _ => (hsplit _ (hfy x)).symm
  have herr (i j : Fin n) :
      ‖w ^ 2 * f (node a b i, node a b j) - (∫ x in p i.val..p (i.val + 1),
          ∫ y in p j.val..p (j.val + 1), f (x, y))‖ ≤ η * w * w := by
    let c := f (node a b i, node a b j)
    have he (x : ℝ) : (∫ y in p j.val..p (j.val + 1), c - f (x, y)) =
        w * c - ∫ y in p j.val..p (j.val + 1), f (x, y) := by
      simp only [intervalIntegral.integral_sub intervalIntegrable_const ((hfy x).intervalIntegrable _ _),
        intervalIntegral.integral_const, hpstep, smul_eq_mul]
    have hrep : (∫ x in p i.val..p (i.val + 1),
          ∫ y in p j.val..p (j.val + 1), c - f (x, y)) =
        w ^ 2 * c - (∫ x in p i.val..p (i.val + 1),
          ∫ y in p j.val..p (j.val + 1), f (x, y)) := by
      simp_rw [he]
      rw [intervalIntegral.integral_sub intervalIntegrable_const
        ((hfx (p j.val) (p (j.val + 1))).intervalIntegrable _ _),
        intervalIntegral.integral_const, hpstep, smul_eq_mul, sq, mul_assoc]
    change ‖w ^ 2 * c - _‖ ≤ _
    rw [← hrep]
    refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := η * w) fun x hx => ?_).trans_eq ?_
    · rw [uIoc_of_le (hpmono (Nat.le_succ _))] at hx
      refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := η) fun y hy => ?_).trans_eq ?_
      · rw [uIoc_of_le (hpmono (Nat.le_succ _))] at hy
        exact hpoint i j (Ioc_subset_Icc_self hx) (Ioc_subset_Icc_self hy)
      · rw [hpstep, abs_of_pos hw]
    · rw [hpstep, abs_of_pos hw]
  rw [dist_eq_norm, squareSum, squareCellArea, ite_eq_right hnpos.ne', Fintype.sum_prod_type, hsum]
  simp only [Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine lt_of_le_of_lt ((norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ =>
    (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => herr i j))) ?_
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have htot : (n : ℝ) * (n * (η * w * w)) = ε / 2 := by
    dsimp [η, w]
    field_simp [hnreal.ne', hba.ne']
  rw [htot]
  linarith

/-- Midpoint quadrature only needs continuity on the closed square. Clamping both coordinates
preserves every sample and the integral, including for the empty grid.
See [DLMF §3.5(iv)](https://dlmf.nist.gov/3.5#iv) for the open one-dimensional rule. -/
theorem tendsto_squareSum {a b : ℝ} (hab : a < b) (f : ℝ × ℝ → ℝ)
    (hf : ContinuousOn f (Icc a b ×ˢ Icc a b)) :
    Tendsto (squareSum a b f) atTop
      (𝓝 (∫ k in Ico a b ×ˢ Ico a b, f k)) := by
  let p := Set.projIcc a b hab.le
  let g : ℝ × ℝ → ℝ := fun z => f (p z.1, p z.2)
  have hg : Continuous g := hf.comp_continuous
    ((continuous_subtype_val.comp (continuous_projIcc.comp continuous_fst)).prodMk
      (continuous_subtype_val.comp (continuous_projIcc.comp continuous_snd)))
    (fun z => ⟨(p z.1).property, (p z.2).property⟩)
  have _hi := (hg.continuousOn (s := Icc a b ×ˢ Icc a b)).integrableOn_Ico_prod_Ico
  have heq : EqOn g f (Icc a b ×ˢ Icc a b) := by
    rintro ⟨x, y⟩ ⟨hx, hy⟩
    simp only [g, p, Set.projIcc_of_mem _ hx, Set.projIcc_of_mem _ hy]
  have hs : squareSum a b g = squareSum a b f := by
    funext n
    unfold squareSum
    apply congrArg (squareCellArea (b - a) n * ·)
    exact Finset.sum_congr rfl fun ij _ => heq
      ⟨Ioo_subset_Icc_self (node_mem_Ioo hab ij.1), Ioo_subset_Icc_self (node_mem_Ioo hab ij.2)⟩
  have h := tendsto_squareSum_of_continuous hab g hg
  rw [hs, setIntegral_congr_fun (measurableSet_Ico.prod measurableSet_Ico)
    (heq.mono (prod_mono Ico_subset_Icc_self Ico_subset_Icc_self))] at h
  exact h

end MidpointRule
