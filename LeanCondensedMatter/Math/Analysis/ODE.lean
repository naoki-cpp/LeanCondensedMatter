import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

set_option linter.style.header false

/-!
# Ordinary differential equations

Explicit solutions of scalar linear equations on normed vector spaces and a Lyapunov energy estimate
for the two-component radial first-order system.
-/

namespace NormedSpace

/-- Solutions of a constant scalar linear ODE in a real or complex normed vector space
are obtained by multiplying the initial value by the scalar exponential. -/
theorem eq_exp_smul_initial_of_hasDerivAt {𝕜 E : Type*} [RCLike 𝕜]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace 𝕜 E]
    [IsScalarTower ℝ 𝕜 E] (c : 𝕜) (f : ℝ → E)
    (hf : ∀ t, HasDerivAt f (c • f t) t) (t : ℝ) :
    f t = NormedSpace.exp (t • c) • f 0 := by
  let g (s : ℝ) := NormedSpace.exp (s • (-c)) • f s
  have hg (s : ℝ) : HasDerivAt g 0 s := by
    have hp : HasDerivAt (fun r : ℝ => NormedSpace.exp (r • (-c)))
        ((-c) * NormedSpace.exp (s • (-c))) s :=
      hasDerivAt_exp_smul_const' (-c) s
    have h := hp.smul (hf s)
    have hz : NormedSpace.exp (s • (-c)) • (c • f s) +
        ((-c) * NormedSpace.exp (s • (-c))) • f s = 0 := by
      rw [smul_smul, ← add_smul]
      have hscalar : NormedSpace.exp (s • (-c)) * c +
          (-c) * NormedSpace.exp (s • (-c)) = 0 := by ring
      rw [hscalar, zero_smul]
    exact h.congr_deriv hz
  have hconst := is_const_of_deriv_eq_zero
    (fun s => (hg s).differentiableAt) (fun s => (hg s).deriv) t 0
  have heq : NormedSpace.exp (-(t • c)) • f t = f 0 := by
    simpa only [g, smul_neg, zero_smul, neg_zero, NormedSpace.exp_zero, one_smul] using hconst
  let +nondep : NormedAlgebra ℚ 𝕜 := .restrictScalars ℚ ℝ 𝕜
  have hunit : NormedSpace.exp (t • c) * NormedSpace.exp (-(t • c)) = 1 := by
    rw [← NormedSpace.exp_add, add_neg_cancel, NormedSpace.exp_zero]
  rw [← heq, smul_smul, hunit, one_smul]

/-- A cubic generator with `G³ = -G` has a Rodrigues exponential in any real
Banach algebra. The constant-coefficient differential equation is identified
using Mathlib's global ODE uniqueness, not a matrix-specific calculation. -/
theorem exp_smul_of_mul_cube_eq_neg {A : Type*} [NormedRing A]
    [NormedAlgebra ℝ A] [CompleteSpace A] (G : A)
    (hG : G * (G * G) = -G) (t : ℝ) :
    NormedSpace.exp (t • G) =
      1 + Real.sin t • G + (1 - Real.cos t) • (G * G) := by
  let U (s : ℝ) : A := 1 + Real.sin s • G + (1 - Real.cos s) • (G * G)
  have hU (s : ℝ) : HasDerivAt U (G * U s) s := by
    have hs : HasDerivAt Real.sin (Real.cos s) s := Real.hasDerivAt_sin s
    have hc : HasDerivAt (fun r : ℝ => 1 - Real.cos r) (Real.sin s) s := by
      simpa using (Real.hasDerivAt_cos s).const_sub 1
    have h := ((hs.smul_const G).const_add (1 : A)).add (hc.smul_const (G * G))
    change HasDerivAt U _ s at h
    apply h.congr_deriv
    change Real.cos s • G + Real.sin s • (G * G) =
      G * ((1 + Real.sin s • G) + (1 - Real.cos s) • (G * G))
    rw [mul_add, mul_add, mul_one, mul_smul_comm, mul_smul_comm, hG, smul_neg]
    module
  have hlip : LipschitzWith ‖G‖₊ (fun x : A => G * x) := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    rw [dist_eq_norm, dist_eq_norm, ← mul_sub]
    exact norm_mul_le G (x - y)
  have h := ODE_solution_unique_univ
    (v := fun (_ : ℝ) (x : A) => G * x)
    (s := fun _ => Set.univ) (t₀ := 0)
    (f := fun r : ℝ => NormedSpace.exp (r • G)) (g := U)
    (fun _ => hlip.lipschitzOnWith)
    (fun r => ⟨hasDerivAt_exp_smul_const' G r, Set.mem_univ _⟩)
    (fun r => ⟨hU r, Set.mem_univ _⟩)
    (by simp [U])
  exact congrFun h t

/-- Complex-coefficient form of the real-parameter Rodrigues identity.
The scalar restriction is performed on the abstract algebra before any
matrix representation is chosen. -/
theorem exp_complex_smul_of_mul_cube_eq_neg {A : Type*} [NormedRing A]
    [NormedAlgebra ℂ A] [CompleteSpace A] (G : A)
    (hG : G * (G * G) = -G) (t : ℝ) :
    NormedSpace.exp ((t : ℂ) • G) =
      1 + (Real.sin t : ℂ) • G + (1 - (Real.cos t : ℂ)) • (G * G) := by
  have h := exp_smul_of_mul_cube_eq_neg G hG t
  have h' : NormedSpace.exp ((t : ℂ) • G) =
      1 + (Real.sin t : ℂ) • G + ((1 - Real.cos t : ℝ) : ℂ) • (G * G) := by
    simpa only [RCLike.real_smul_eq_coe_smul (K := ℂ)] using h
  rw [Complex.ofReal_sub, Complex.ofReal_one] at h'
  exact h'

end NormedSpace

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
