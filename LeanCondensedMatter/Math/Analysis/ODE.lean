import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.Analysis.Normed.Operator.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Normed.MulAction
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Tactic.Module
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

set_option linter.style.header false

/-!
# Ordinary differential equations

Explicit solutions of scalar linear equations on normed vector spaces, variation of constants
for bounded generators on Banach spaces, and a Lyapunov energy estimate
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
  have heq : f = fun s : ℝ => exp (s • c) • f 0 := by
    refine ODE_solution_unique_univ (v := fun _ x => c • x) (s := fun _ => Set.univ)
      (t₀ := 0) (fun _ => (lipschitzWith_smul c).lipschitzOnWith)
      (fun s => ⟨hf s, Set.mem_univ _⟩) (fun s => ⟨?_, Set.mem_univ _⟩) ?_
    · simpa only [smul_smul] using (hasDerivAt_exp_smul_const' c s).smul_const (f 0)
    · simp
  exact congrFun heq t

/-- The integrated interaction-picture equation for a bounded linear generator.
Only the transformed source must be integrable on the selected interval. -/
theorem exp_neg_apply_eq_initial_add_integral_of_hasDerivAt {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (A : E →L[ℝ] E) (X F : ℝ → E) (t₀ t : ℝ)
    (hX : ∀ s, HasDerivAt X (A (X s) + F s) s)
    (hF : IntervalIntegrable (fun s : ℝ => exp ((-s) • A) (F s))
      MeasureTheory.volume t₀ t) :
    exp ((-t) • A) (X t) = exp ((-t₀) • A) (X t₀) +
      ∫ s in t₀..t, exp ((-s) • A) (F s) := by
  have hd (s : ℝ) : HasDerivAt (fun u : ℝ => exp ((-u) • A) (X u))
      (exp ((-s) • A) (F s)) s := by
    have h : HasDerivAt (fun u : ℝ => exp ((-u) • A) (X u))
        ((exp ((-s) • A) * (-A)) (X s) +
          exp ((-s) • A) (A (X s) + F s)) s := by
      simpa only [smul_neg, neg_smul] using
        (hasDerivAt_exp_smul_const (-A) s).clm_apply (hX s)
    apply h.congr_deriv
    change exp ((-s) • A) ((-A) (X s)) +
      exp ((-s) • A) (A (X s) + F s) = exp ((-s) • A) (F s)
    simp only [neg_apply, map_neg, map_add]
    abel
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hd s) hF
  rw [h]
  abel

/-- Variation of constants is equivalent to the forced initial-value problem for a bounded
linear generator on a real Banach space, including the underlying real space of a complex
Banach space. The exponential kernel reproduces every continuous forcing; uniqueness is
part of the equivalence. -/
theorem hasDerivAt_apply_add_iff_exp_add_integral {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (A : E →L[ℝ] E) (x₀ : E) (X F : ℝ → E) (t₀ : ℝ) (hF : Continuous F) :
    (X t₀ = x₀ ∧ ∀ t : ℝ, HasDerivAt X (A (X t) + F t) t) ↔
      ∀ t : ℝ, X t = exp ((t - t₀) • A) x₀ +
        ∫ s in t₀..t, exp ((t - s) • A) (F s) := by
  let +nondep : NormedAlgebra ℚ (E →L[ℝ] E) := .restrictScalars ℚ ℝ _
  have hgroup (t s : ℝ) (x : E) :
      exp (t • A) (exp (s • A) x) = exp ((t + s) • A) x := by
    change (exp (t • A) * exp (s • A)) x = _
    rw [add_smul, exp_add_of_commute (((Commute.refl A).smul_left t).smul_right s)]
  have hunit (t : ℝ) (x : E) : exp (t • A) (exp ((-t) • A) x) = x := by
    rw [hgroup, add_neg_cancel, zero_smul, exp_zero]
    rfl
  have hcont : Continuous (fun s : ℝ => exp ((-s) • A) (F s)) :=
    (exp_continuous.comp (continuous_neg.smul continuous_const)).clm_apply hF
  let J (t : ℝ) := ∫ s in t₀..t, exp ((-s) • A) (F s)
  let Y (t : ℝ) := exp (t • A) (exp ((-t₀) • A) x₀ + J t)
  have hformula (t : ℝ) : Y t = exp ((t - t₀) • A) x₀ +
      ∫ s in t₀..t, exp ((t - s) • A) (F s) := by
    dsimp only [Y, J]
    rw [map_add, hgroup, show t + -t₀ = t - t₀ by rw [sub_eq_add_neg],
      ← (exp (t • A)).intervalIntegral_comp_comm (hcont.intervalIntegrable t₀ t)]
    congr 1
    apply intervalIntegral.integral_congr
    intro s _
    change exp (t • A) (exp ((-s) • A) (F s)) = exp ((t - s) • A) (F s)
    rw [hgroup, sub_eq_add_neg]
  constructor
  · rintro ⟨hzero, hX⟩ t
    have h := exp_neg_apply_eq_initial_add_integral_of_hasDerivAt A X F t₀ t hX
      (hcont.intervalIntegrable t₀ t)
    rw [hzero] at h
    have heq := congrArg (fun x : E => exp (t • A) x) h
    change exp (t • A) (exp ((-t) • A) (X t)) = Y t at heq
    rw [hunit] at heq
    exact heq.trans (hformula t)
  · intro h
    have heq : X = Y := funext fun t => (h t).trans (hformula t).symm
    rw [heq]
    refine ⟨?_, ?_⟩
    · simp only [Y, J, intervalIntegral.integral_same, add_zero, hunit]
    · intro t
      have hJ : HasDerivAt J (exp ((-t) • A) (F t)) t :=
        (hcont.integral_hasStrictDerivAt t₀ t).hasDerivAt
      have hd := (hasDerivAt_exp_smul_const' A t).clm_apply
        (hJ.const_add (exp ((-t₀) • A) x₀))
      apply hd.congr_deriv
      change A (exp (t • A) (exp ((-t₀) • A) x₀ + J t)) +
        exp (t • A) (exp ((-t) • A) (F t)) =
        A (exp (t • A) (exp ((-t₀) • A) x₀ + J t)) + F t
      rw [hunit]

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
  have heq : (fun s : ℝ => exp (s • G)) = U := by
    apply ODE_solution_unique_univ (v := fun _ x => G * x)
      (s := fun _ => Set.univ) (t₀ := 0)
      (fun _ => (ContinuousLinearMap.mul ℝ A G).lipschitzWith.lipschitzOnWith)
    · exact fun s => ⟨hasDerivAt_exp_smul_const' G s, Set.mem_univ _⟩
    · exact fun s => ⟨hU s, Set.mem_univ _⟩
    · simp [U]
  simpa [U, Complex.coe_smul] using congrFun heq t


section Laplace

open MeasureTheory Set Filter
open scoped Topology

variable {E : Type*} [NormedAddCommGroup E]

/-- An exponentially decaying norm majorant ensures half-line Bochner integrability. -/
theorem integrableOn_of_norm_le_exp_mul (f : ℝ → E) (C a : ℝ) (ha : a < 0)
    (hf : AEStronglyMeasurable f (volume.restrict (Ioi 0)))
    (hb : ∀ t : ℝ, 0 ≤ t → ‖f t‖ ≤ C * Real.exp (a * t)) :
    IntegrableOn f (Ioi 0) := by
  apply ((integrableOn_exp_mul_Ioi ha 0).const_mul C).mono' hf
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  exact hb t (le_of_lt ht)

/-- An exponentially decaying norm majorant forces the orbit to vanish at infinity. -/
theorem tendsto_zero_of_norm_le_exp_mul (f : ℝ → E) (C a : ℝ) (ha : a < 0)
    (hb : ∀ t : ℝ, 0 ≤ t → ‖f t‖ ≤ C * Real.exp (a * t)) :
    Tendsto f atTop (𝓝 0) := by
  have hneg : Tendsto (fun t : ℝ => a * t) atTop atBot :=
    (tendsto_const_mul_atBot_of_neg ha).2 tendsto_id
  have hupper : Tendsto (fun t : ℝ => C * Real.exp (a * t)) atTop (𝓝 0) := by
    simpa only [Function.comp_apply, mul_zero] using (Real.tendsto_exp_atBot.comp hneg).const_mul C
  apply (tendsto_zero_iff_norm_tendsto_zero).2
  refine squeeze_zero' (Eventually.of_forall fun t => norm_nonneg (f t)) ?_ hupper
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
  exact hb t ht

variable [NormedSpace ℂ E]

/-- Multiplying an orbit of exponential growth by a complex exponential shifts the growth bound
by the real part of the exponent. -/
theorem norm_exp_smul_le_of_norm_le_exp_mul (c : ℂ) (v : E) (C ω t : ℝ)
    (hb : ‖v‖ ≤ C * Real.exp (ω * t)) :
    ‖Complex.exp (t • c) • v‖ ≤ C * Real.exp ((c.re + ω) * t) := by
  rw [norm_smul, Complex.norm_exp]
  have hre : (t • c).re = c.re * t := by
    change RCLike.re (t • c) = c.re * t
    rw [RCLike.smul_re]
    exact mul_comm _ _
  rw [hre]
  calc
    _ ≤ Real.exp (c.re * t) * (C * Real.exp (ω * t)) :=
      mul_le_mul_of_nonneg_left hb (Real.exp_nonneg _)
    _ = _ := by
      rw [← show c.re * t + ω * t = (c.re + ω) * t by ring, Real.exp_add]
      ring

/-- The orbit identity behind the semigroup resolvent Laplace formula (Engel–Nagel,
*One-Parameter Semigroups for Linear Evolution Equations*, II.1.10).
For `f' = -c f - g`, exponential growth bounds and `Re c + ω < 0` imply
`∫₀∞ exp(tc) g(t) dt = f(0)`. In the semigroup application take
`f(t) = T(t)y`, `g(t) = T(t)(λ-G)y`, and `c = -λ`.
No semigroup structure, self-adjointness, or bounded generator is required by this
analytic identity; existence of the inverse of the generator shift is a separate question. -/
theorem integral_exp_smul_eq_initial_of_hasDerivAt [CompleteSpace E]
    (c : ℂ) (f g : ℝ → E) (Cf Cg ω : ℝ) (hc : c.re + ω < 0)
    (hf : ∀ t : ℝ, HasDerivAt f (-(c • f t) - g t) t)
    (hg : Continuous g)
    (hfb : ∀ t : ℝ, 0 ≤ t → ‖f t‖ ≤ Cf * Real.exp (ω * t))
    (hgb : ∀ t : ℝ, 0 ≤ t → ‖g t‖ ≤ Cg * Real.exp (ω * t)) :
    (∫ t : ℝ in Ioi 0, Complex.exp (t • c) • g t) = f 0 := by
  have hp (t : ℝ) : HasDerivAt (fun u : ℝ => Complex.exp (u • c))
      (c * Complex.exp (t • c)) t := by
    simpa only [← Complex.exp_eq_exp_ℂ] using hasDerivAt_exp_smul_const' c t
  have hd (t : ℝ) : HasDerivAt (fun u : ℝ => Complex.exp (u • c) • f u)
      (-(Complex.exp (t • c) • g t)) t := by
    apply ((hp t).fun_smul (hf t)).congr_deriv
    module
  have hcont : Continuous (fun t : ℝ => Complex.exp (t • c) • g t) :=
    (Complex.continuous_exp.comp (continuous_id.smul continuous_const)).smul hg
  have hint := integrableOn_of_norm_le_exp_mul _ Cg (c.re + ω) hc
    hcont.aestronglyMeasurable (fun t ht => norm_exp_smul_le_of_norm_le_exp_mul
      c (g t) Cg ω t (hgb t ht))
  have hlim := tendsto_zero_of_norm_le_exp_mul _ Cf (c.re + ω) hc
    (fun t ht => norm_exp_smul_le_of_norm_le_exp_mul c (f t) Cf ω t (hfb t ht))
  have hi := integral_Ioi_of_hasDerivAt_of_tendsto
    ((hd 0).continuousAt.continuousWithinAt (s := Ici 0)) (fun t _ => hd t) hint.neg hlim
  rw [integral_neg, zero_sub] at hi
  simpa using neg_injective hi

end Laplace

end NormedSpace

namespace Real

/-- A stable scalar mode with forcing bounded by `C` has a decaying initial
layer and an error bounded by `C / d`. Only forward-time bounds and a
positive damping rate are needed. -/
theorem abs_le_exp_decay_add_of_hasDerivAt
    (y f : ℝ → ℝ) {d C t : ℝ} (hd : 0 < d) (ht : 0 ≤ t)
    (hy : ∀ s, 0 ≤ s → HasDerivAt y (-d * y s + f s) s)
    (hf : ∀ s, 0 ≤ s → |f s| ≤ C) :
    |y t| ≤ exp (-(d * t)) * |y 0| + (C / d) * (1 - exp (-(d * t))) := by
  have upper (u g : ℝ → ℝ)
      (hu : ∀ s, 0 ≤ s → HasDerivAt u (-d * u s + g s) s)
      (hg : ∀ s, 0 ≤ s → g s ≤ C) :
      u t ≤ exp (-(d * t)) * u 0 + (C / d) * (1 - exp (-(d * t))) := by
    let G (s : ℝ) := exp (d * s) * (u s - C / d)
    have hG (s : ℝ) (hs : 0 ≤ s) :
        HasDerivAt G (exp (d * s) * (g s - C)) s := by
      have h := (((hasDerivAt_id s).const_mul d).exp).mul ((hu s hs).sub_const (C / d))
      apply h.congr_deriv
      simp only [id_eq, mul_one]
      field_simp
      ring
    have hanti : AntitoneOn G (Set.Ici 0) := by
      apply antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici (0 : ℝ))
        (f' := fun s => exp (d * s) * (g s - C))
      · intro s hs
        exact (hG s hs).continuousAt.continuousWithinAt
      · intro s hs
        exact (hG s (interior_subset hs)).hasDerivWithinAt
      · intro s hs
        exact mul_nonpos_of_nonneg_of_nonpos (exp_nonneg _) (sub_nonpos.mpr (hg s (interior_subset hs)))
    have h : exp (d * t) * (u t - C / d) ≤ u 0 - C / d := by
      simpa only [G, mul_zero, exp_zero, one_mul] using
        hanti (Set.self_mem_Ici (a := (0 : ℝ))) (show t ∈ Set.Ici 0 from ht) ht
    have hh := mul_le_mul_of_nonneg_left h (exp_nonneg (-(d * t)))
    rw [← mul_assoc, ← exp_add, neg_add_cancel, exp_zero, one_mul] at hh
    nlinarith only [hh]
  have hpos := upper y f hy (fun s hs => (le_abs_self _).trans (hf s hs))
  have hneg := upper (fun s => -y s) (fun s => -f s)
    (fun s hs => ((hy s hs).neg).congr_deriv (by ring))
    (fun s hs => (neg_le_abs _).trans (hf s hs))
  rw [abs_le]
  constructor
  · have h := mul_le_mul_of_nonneg_left (neg_le_abs (y 0)) (exp_nonneg (-(d * t)))
    linarith only [hneg, h]
  · have h := mul_le_mul_of_nonneg_left (le_abs_self (y 0)) (exp_nonneg (-(d * t)))
    linarith only [hpos, h]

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
  have hanti : AntitoneOn H (Set.Ici (2 : ℝ)) := by
    apply antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici (2 : ℝ))
      (f' := fun r => -(x r ^ 2 / (2 * r ^ 2)))
    · intro r hr
      exact (hH_hasDerivAt r hr).continuousAt.continuousWithinAt
    · intro r hr
      exact (hH_hasDerivAt r (interior_subset hr)).hasDerivWithinAt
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
    rw [mul_comm]
    exact hlower.trans (mul_le_mul_of_nonneg_left
      (hanti Set.self_mem_Ici hr hr) (by norm_num))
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
