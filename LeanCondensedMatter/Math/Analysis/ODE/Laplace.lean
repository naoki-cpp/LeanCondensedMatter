import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Normed.MulAction
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Tactic.Module

set_option linter.style.header false

/-! # Exponential bounds and Laplace integration -/

namespace NormedSpace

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
  have hint : Integrable (fun t : ℝ => Complex.exp (t • c) • g t) (volume.restrict (Ioi 0)) :=
    integrableOn_of_norm_le_exp_mul _ Cg (c.re + ω) hc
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
