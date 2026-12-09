import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Complex.RealDeriv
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
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

set_option linter.style.header false

/-!
# Ordinary differential equations

Explicit solutions of scalar linear equations on normed vector spaces, variation of constants
in Banach algebras, and a Lyapunov energy estimate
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

/-- A cubic generator with `G³ = -G` has a Rodrigues exponential in any
complex Banach algebra. The parameter is real; both the exponential and
polynomial are differentiated with the same complex scalar action. -/
theorem exp_complex_smul_of_mul_cube_eq_neg {A : Type*} [NormedRing A]
    [NormedAlgebra ℂ A] [CompleteSpace A] (G : A)
    (hG : G * (G * G) = -G) (t : ℝ) :
    NormedSpace.exp ((t : ℂ) • G) =
      1 + (Real.sin t : ℂ) • G + (1 - (Real.cos t : ℂ)) • (G * G) := by
  let U (s : ℝ) : A := 1 + (Real.sin s : ℂ) • G +
    (1 - (Real.cos s : ℂ)) • (G * G)
  have hU (s : ℝ) : HasDerivAt U (G * U s) s := by
    have hs : HasDerivAt (fun r : ℝ => (Real.sin r : ℂ)) (Real.cos s : ℂ) s :=
      (Real.hasDerivAt_sin s).ofReal_comp
    have hc : HasDerivAt (fun r : ℝ => 1 - (Real.cos r : ℂ)) (Real.sin s : ℂ) s := by
      simpa only [Complex.ofReal_neg, neg_neg] using
        HasDerivAt.const_sub (1 : ℂ) (Real.hasDerivAt_cos s).ofReal_comp
    have h := ((hs.smul_const G).const_add (1 : A)).add (hc.smul_const (G * G))
    change HasDerivAt U _ s at h
    apply h.congr_deriv
    change (Real.cos s : ℂ) • G + (Real.sin s : ℂ) • (G * G) =
      G * ((1 + (Real.sin s : ℂ) • G) + (1 - (Real.cos s : ℂ)) • (G * G))
    rw [mul_add, mul_add, mul_one, mul_smul_comm, mul_smul_comm, hG, smul_neg]
    module
  have hExp (s : ℝ) : HasDerivAt (fun r : ℝ => NormedSpace.exp ((r : ℂ) • G))
      (G * NormedSpace.exp ((s : ℂ) • G)) s := by
    have h := (hasDerivAt_exp_smul_const' G (s : ℂ)).scomp s
      Complex.ofRealCLM.hasDerivAt
    simpa only [Function.comp_def, Complex.ofRealCLM_apply, Complex.ofReal_one, one_smul] using h
  have hlip : LipschitzWith ‖G‖₊ (fun x : A => G * x) := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    rw [dist_eq_norm, dist_eq_norm, ← mul_sub]
    exact norm_mul_le G (x - y)
  have h := ODE_solution_unique_univ
    (v := fun (_ : ℝ) (x : A) => G * x)
    (s := fun _ => Set.univ) (t₀ := 0)
    (f := fun r : ℝ => NormedSpace.exp ((r : ℂ) • G)) (g := U)
    (fun _ => hlip.lipschitzOnWith)
    (fun r => ⟨hExp r, Set.mem_univ _⟩)
    (fun r => ⟨hU r, Set.mem_univ _⟩)
    (by simp [U])
  exact congrFun h t


/-- Variation of constants is equivalent to the forced initial-value problem in a Banach
algebra. The exponential kernel reproduces every continuous forcing, and the solution is
unique; for nonnegative time the integral is causal. The interval form avoids a distribution
or inverse-Laplace assumption. -/
theorem hasDerivAt_mul_add_iff_exp_add_integral {A : Type*} [NormedRing A]
    [NormedAlgebra ℝ A] [CompleteSpace A] (a x₀ : A) (X F : ℝ → A)
    (hF : Continuous F) :
    (X 0 = x₀ ∧ ∀ t : ℝ, HasDerivAt X (a * X t + F t) t) ↔
      ∀ t : ℝ, X t = exp (t • a) * x₀ +
        ∫ s in (0 : ℝ)..t, exp ((t - s) • a) * F s := by
  let +nondep : NormedAlgebra ℚ A := .restrictScalars ℚ ℝ A
  let J (t : ℝ) := ∫ s in (0 : ℝ)..t, exp ((-s) • a) * F s
  let Y (t : ℝ) := exp (t • a) * (x₀ + J t)
  have hgroup (t s : ℝ) :
      exp (t • a) * exp (s • a) = exp ((t + s) • a) := by
    rw [add_smul, exp_add_of_commute (((Commute.refl a).smul_left t).smul_right s)]
  have hunit (t : ℝ) : exp (t • a) * exp ((-t) • a) = 1 := by
    rw [hgroup, add_neg_cancel, zero_smul, exp_zero]
  have hcont : Continuous (fun s : ℝ => exp ((-s) • a) * F s) :=
    (exp_continuous.comp (continuous_neg.smul continuous_const)).mul hF
  have hJ (t : ℝ) : HasDerivAt J (exp ((-t) • a) * F t) t :=
    (hcont.integral_hasStrictDerivAt 0 t).hasDerivAt
  have hY (t : ℝ) : HasDerivAt Y (a * Y t + F t) t := by
    have h := (hasDerivAt_exp_smul_const' a t).mul ((hJ t).const_add x₀)
    apply h.congr_deriv
    change (a * exp (t • a)) * (x₀ + J t) +
        exp (t • a) * (exp ((-t) • a) * F t) =
      a * (exp (t • a) * (x₀ + J t)) + F t
    rw [mul_assoc a, ← mul_assoc (exp (t • a)) (exp ((-t) • a)), hunit, one_mul]
  have hYzero : Y 0 = x₀ := by simp [Y, J]
  have hformula (t : ℝ) : Y t = exp (t • a) * x₀ +
      ∫ s in (0 : ℝ)..t, exp ((t - s) • a) * F s := by
    dsimp only [Y, J]
    rw [mul_add]
    congr 1
    change (ContinuousLinearMap.mul ℝ A (exp (t • a)))
      (∫ s in (0 : ℝ)..t, exp ((-s) • a) * F s) = _
    rw [← ContinuousLinearMap.intervalIntegral_comp_comm _ (hcont.intervalIntegrable 0 t)]
    apply intervalIntegral.integral_congr
    intro s _
    change exp (t • a) * (exp ((-s) • a) * F s) = _
    rw [← mul_assoc, hgroup, sub_eq_add_neg]
  constructor
  · rintro ⟨hzero, hX⟩ t
    have hlip (s : ℝ) : LipschitzWith ‖a‖₊ (fun x : A => a * x + F s) := by
      apply LipschitzWith.of_dist_le_mul
      intro x y
      rw [dist_eq_norm, dist_eq_norm]
      rw [show a * x + F s - (a * y + F s) = a * (x - y) by rw [mul_sub]; abel]
      exact norm_mul_le a (x - y)
    have heq := ODE_solution_unique_univ
      (v := fun s x => a * x + F s) (s := fun _ => Set.univ) (t₀ := 0)
      (f := X) (g := Y)
      (fun s => (hlip s).lipschitzOnWith)
      (fun s => ⟨hX s, Set.mem_univ _⟩)
      (fun s => ⟨hY s, Set.mem_univ _⟩)
      (hzero.trans hYzero.symm)
    exact (congrFun heq t).trans (hformula t)
  · intro h
    have heq : X = Y := funext fun t => (h t).trans (hformula t).symm
    rw [heq]
    exact ⟨hYzero, hY⟩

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
