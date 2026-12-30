import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

set_option linter.style.header false

/-! # Energy decay for radial systems -/

namespace RadialODE

/-- For the two-component radial first-order system, the corrected energy
`H = r (x² + y²) - xy + x² / (2r)` has derivative `-x² / (2r²)`.
On `r ≥ 2` it bounds `r (x² + y²) / 2` from above, giving decay
without special-function asymptotics. -/
theorem exists_energy_bound_of_firstOrderSystem
    (x y : ℝ → ℝ)
    (hx : ∀ r : ℝ, 2 ≤ r → HasDerivAt x (-y r) r)
    (hy : ∀ r : ℝ, 2 ≤ r → HasDerivAt y (x r - y r / r) r) :
    ∃ K : ℝ, ∀ r : ℝ, 2 ≤ r → x r ^ 2 + y r ^ 2 ≤ K / r := by
  let E : ℝ → ℝ := fun r => x r ^ 2 + y r ^ 2
  -- Extend the denominator continuously away from the ray of the estimate.
  let ρ (r : ℝ) := max 1 r
  have hρ (r : ℝ) : 0 < ρ r := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hρeq (r : ℝ) (hr : 2 ≤ r) : ρ r = r := max_eq_right (by linarith)
  let H : ℝ → ℝ := fun r => r * E r - x r * y r + x r ^ 2 / (2 * ρ r)
  have hE_nonneg (r : ℝ) : 0 ≤ E r := by
    dsimp [E]
    positivity
  have _hd (r : ℝ) (hr : 2 ≤ r) : 2 * r ^ 2 ≠ 0 := by
    have : 0 < r := by linarith
    positivity
  have hH_hasDerivAt (r : ℝ) (hr : 2 ≤ r) :
      HasDerivAt H (-(x r ^ 2 / (2 * r ^ 2))) r := by
    have hrne : r ≠ 0 := ne_of_gt (by linarith : 0 < r)
    have hxr := hx r hr
    have hyr := hy r hr
    have hE' := (hxr.pow 2).add (hyr.pow 2)
    have hρ' : HasDerivAt ρ 1 r := by
      refine (hasDerivAt_id r).congr_of_eventuallyEq ?_
      filter_upwards [Ioi_mem_nhds (show (1 : ℝ) < r by linarith)] with t ht
      exact max_eq_right ht.le
    have hquot := (hxr.pow 2).div (hρ'.const_mul (2 : ℝ))
      (mul_ne_zero (by norm_num) (hρ r).ne')
    have hH' := (((hasDerivAt_id r).mul hE').sub (hxr.mul hyr)).add hquot
    convert hH' using 1
    · rfl
    · simp only [Pi.add_apply, Pi.pow_apply, id_eq, hρeq r hr]
      field_simp [hrne]
      ring
  have hanti : AntitoneOn H (Set.Ici (2 : ℝ)) := by
    apply antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici (2 : ℝ))
      (f' := fun r => -(x r ^ 2 / (2 * ρ r ^ 2)))
    · intro r hr
      have _hr : 0 < r := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 2) hr
      exact (hH_hasDerivAt r hr).continuousAt.continuousWithinAt
    · intro r hr
      have _hr : 0 < r := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 2) (interior_subset hr)
      rw [hρeq r (interior_subset hr)]
      exact (hH_hasDerivAt r (interior_subset hr)).hasDerivWithinAt
    · intro r _
      exact neg_nonpos.mpr (div_nonneg (sq_nonneg _) (by positivity))
  have hbound (r : ℝ) (hr : 2 ≤ r) : E r ≤ 2 * H 2 / r := by
    have hxy : 2 * (x r * y r) ≤ E r := by
      dsimp [E]
      nlinarith [sq_nonneg (x r - y r)]
    have hmul : 0 ≤ (r - 1) * E r :=
      mul_nonneg (by linarith) (hE_nonneg r)
    have hden : 0 < 2 * r := by linarith
    have hterm : 0 ≤ x r ^ 2 / (2 * r) := div_nonneg (sq_nonneg _) hden.le
    have hlower : r * E r ≤ 2 * H r := by
      simp only [H, hρeq r hr]
      nlinarith [hxy, hmul, hterm]
    apply (le_div_iff₀ (by linarith : 0 < r)).2
    rw [mul_comm]
    exact hlower.trans (mul_le_mul_of_nonneg_left
      (hanti Set.self_mem_Ici hr hr) (by norm_num))
  exact ⟨2 * H 2, hbound⟩

/-- Decay of the squared norm of the radial first-order system. -/
theorem energy_tendsto_zero_of_firstOrderSystem
    (x y : ℝ → ℝ)
    (hx : ∀ r : ℝ, 2 ≤ r → HasDerivAt x (-y r) r)
    (hy : ∀ r : ℝ, 2 ≤ r → HasDerivAt y (x r - y r / r) r) :
    Filter.Tendsto (fun r : ℝ => x r ^ 2 + y r ^ 2)
      Filter.atTop (nhds 0) := by
  obtain ⟨K, hbound⟩ := exists_energy_bound_of_firstOrderSystem x y hx hy
  have hlim : Filter.Tendsto (fun r : ℝ => K / r)
      Filter.atTop (nhds 0) := by
    simpa only [id_eq] using
      (Filter.tendsto_id : Filter.Tendsto (fun r : ℝ => r)
        Filter.atTop Filter.atTop).const_div_atTop K
  refine squeeze_zero' ?_ ?_ hlim
  · exact Filter.Eventually.of_forall fun r => add_nonneg (sq_nonneg _) (sq_nonneg _)
  · exact (Filter.eventually_ge_atTop (2 : ℝ)).mono hbound

end RadialODE
