import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

set_option linter.style.header false

/-!
# Ordinary differential equations

Explicit solutions of scalar linear equations and a Lyapunov energy estimate
for the two-component radial first-order system.
-/

namespace Real

/-- A globally differentiable real function satisfying the scalar decay equation
is determined by its initial value. The coefficient need not be positive. -/
theorem eq_initial_mul_exp_neg_of_hasDerivAt (rate : ℝ) (f : ℝ → ℝ)
    (hderiv : ∀ t, HasDerivAt f (-(rate * f t)) t) (t : ℝ) :
    f t = f 0 * Real.exp (-(rate * t)) := by
  let g : ℝ → ℝ := fun s => f s * Real.exp (rate * s)
  have hgzero (s : ℝ) : HasDerivAt g 0 s := by
    have he : HasDerivAt (fun u : ℝ => Real.exp (rate * u))
        (Real.exp (rate * s) * rate) s := by
      simpa only [id_eq, mul_one] using
        (((hasDerivAt_id s).const_mul rate).exp)
    change HasDerivAt (fun u : ℝ => f u * Real.exp (rate * u)) 0 s
    convert (hderiv s).mul he using 1
    ring
  have h := is_const_of_deriv_eq_zero
    (fun s => (hgzero s).differentiableAt)
    (fun s => (hgzero s).deriv) t 0
  simpa [g, mul_assoc, ← Real.exp_add] using
    congrArg (fun x : ℝ => x * Real.exp (-(rate * t))) h

end Real

namespace RadialODE

/-- For the two-component radial first-order system, the corrected energy
`H = r (x² + y²) - xy + x² / (2r)` has derivative `-x² / (2r²)`.
On `r ≥ 2` it bounds `r (x² + y²) / 2` from above, giving decay
without special-function asymptotics. -/
theorem energy_tendsto_zero_of_firstOrderSystem
    (x y : ℝ → ℝ)
    (hx : ∀ r : ℝ, 2 ≤ r → HasDerivAt x (-y r) r)
    (hy : ∀ r : ℝ, 2 ≤ r → HasDerivAt y (x r - y r / r) r) :
    Filter.Tendsto (fun r : ℝ => x r ^ 2 + y r ^ 2)
      Filter.atTop (nhds 0) := by
  let E : ℝ → ℝ := fun r => x r ^ 2 + y r ^ 2
  let H : ℝ → ℝ := fun r => r * E r - x r * y r + x r ^ 2 / (2 * r)
  have hE_nonneg (r : ℝ) : 0 ≤ E r := by
    dsimp [E]
    positivity
  have hH_hasDerivAt (r : ℝ) (hr : 2 ≤ r) :
      HasDerivAt H (-(x r ^ 2 / (2 * r ^ 2))) r := by
    have hrne : r ≠ 0 := ne_of_gt (by linarith : 0 < r)
    have hxr := hx r hr
    have hyr := hy r hr
    have hE' := (hxr.pow 2).add (hyr.pow 2)
    have hquot := (hxr.pow 2).div ((hasDerivAt_id r).const_mul (2 : ℝ))
      (mul_ne_zero (by norm_num) hrne)
    have hH' := (((hasDerivAt_id r).mul hE').sub (hxr.mul hyr)).add hquot
    convert hH' using 1
    · rfl
    · dsimp [E, H]
      field_simp [hrne]
      ring
  have hinterior (r : ℝ) (hr : r ∈ interior (Set.Ici (2 : ℝ))) : 2 ≤ r :=
    le_of_lt (by simpa only [interior_Ici, Set.mem_Ioi] using hr)
  have hanti : AntitoneOn H (Set.Ici (2 : ℝ)) := by
    apply antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici (2 : ℝ))
      (f' := fun r => -(x r ^ 2 / (2 * r ^ 2)))
    · intro r hr
      exact (hH_hasDerivAt r hr).continuousAt.continuousWithinAt
    · intro r hr
      exact (hH_hasDerivAt r (hinterior r hr)).hasDerivWithinAt
    · intro r _
      exact neg_nonpos.mpr (div_nonneg (sq_nonneg _) (by positivity))
  have hbound (r : ℝ) (hr : 2 ≤ r) : E r ≤ 2 * H 2 / r := by
    have hxy : 2 * (x r * y r) ≤ E r := by
      dsimp [E]
      nlinarith [sq_nonneg (x r - y r)]
    have hmul : 0 ≤ (r - 1) * E r :=
      mul_nonneg (by linarith) (hE_nonneg r)
    have hterm : 0 ≤ x r ^ 2 / (2 * r) :=
      div_nonneg (sq_nonneg _) (by linarith)
    have hlower : r * E r ≤ 2 * H r := by
      dsimp only [H]
      nlinarith [hxy, hmul, hterm]
    apply (le_div_iff₀ (by linarith : 0 < r)).2
    calc
      E r * r = r * E r := mul_comm _ _
      _ ≤ 2 * H r := hlower
      _ ≤ 2 * H 2 := by
        have h := hanti (show (2 : ℝ) ∈ Set.Ici 2 by norm_num)
          (Set.mem_Ici.mpr hr) hr
        linarith
  have hlim : Filter.Tendsto (fun r : ℝ => 2 * H 2 / r)
      Filter.atTop (nhds 0) := by
    simpa only [id_eq] using
      (Filter.tendsto_id : Filter.Tendsto (fun r : ℝ => r)
        Filter.atTop Filter.atTop).const_div_atTop (2 * H 2)
  refine squeeze_zero' ?_ ?_ hlim
  · exact Filter.Eventually.of_forall hE_nonneg
  · filter_upwards [Filter.eventually_ge_atTop (2 : ℝ)] with r hr
    exact hbound r hr

end RadialODE
