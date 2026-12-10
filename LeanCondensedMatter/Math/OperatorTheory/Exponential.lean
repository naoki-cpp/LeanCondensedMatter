import Mathlib.Analysis.Normed.Algebra.Exponential
import Mathlib.Analysis.Normed.Operator.Basic
import Mathlib.Analysis.Normed.Algebra.Spectrum
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Tactic.Ring

set_option linter.style.header false

/-! # Exponentials and their resolvents

A bounded operator exponential acts on any eigenvector through the scalar
exponential of its eigenvalue. No eigenbasis or finite-dimensionality is needed.
-/

namespace NormedSpace
noncomputable section

variable {𝕜 H : Type*} [NontriviallyNormedField 𝕜] [CharZero 𝕜]
  [ContinuousSMul ℚ 𝕜] [CompleteSpace 𝕜] [NormedAddCommGroup H]
  [NormedSpace 𝕜 H] [CompleteSpace H]

/-- Evaluate the exponential of a bounded linear operator on an eigenvector over a complete
normed field with continuous rational scalar multiplication. -/
theorem exp_apply_of_eigenvector (T : H →L[𝕜] H) (v : H) (c : 𝕜)
    (heigen : T v = c • v) :
    (NormedSpace.exp T) v = (NormedSpace.exp c) • v := by
  have hpow (n : ℕ) : (T ^ n) v = c ^ n • v := by
    induction n with
    | zero => simp
    | succ n ih =>
        rw [pow_succ T, pow_succ' c]
        simp only [mul_apply_eq_comp, heigen, map_smul, ih, smul_smul]
  let eval : (H →L[𝕜] H) →L[𝕜] H := ContinuousLinearMap.apply 𝕜 H v
  let span : 𝕜 →L[𝕜] H := ContinuousLinearMap.toSpanSingleton 𝕜 v
  have hop := (NormedSpace.exp_series_hasSum_exp' (𝕂 := 𝕜) T).map
    eval eval.continuous
  have hscalar := (NormedSpace.exp_series_hasSum_exp' (𝕂 := 𝕜) c).map
    span span.continuous
  apply hop.unique
  refine hscalar.congr_fun fun n => ?_
  change ((Nat.factorial n : 𝕜)⁻¹) • ((T ^ n) v) =
    (((Nat.factorial n : 𝕜)⁻¹) * c ^ n) • v
  rw [hpow, smul_smul]

end
end NormedSpace

namespace NormedSpace

open MeasureTheory Set Filter
open scoped Topology

/-- The half-line Laplace transform of a Banach-algebra exponential is the generator's
resolvent in its exponential-growth half-plane. Both inverse identities follow by integrating
the derivative of the shifted exponential. This is the bounded-generator case of
Engel and Nagel, *One-Parameter Semigroups for Linear Evolution Equations*, II.1.10.
No inverse-Laplace, unbounded-domain or approximation theorem is assumed. -/
theorem integral_exp_smul_eq_resolvent {A : Type*} [NormedRing A]
    [NormedAlgebra ℂ A] [CompleteSpace A] (a : A) (z : ℂ) (C ω : ℝ)
    (hz : ω < z.re)
    (hbound : ∀ t : ℝ, 0 ≤ t → ‖exp (t • a)‖ ≤ C * Real.exp (ω * t)) :
    (∫ t : ℝ in Ioi 0, Complex.exp (-z * (t : ℂ)) • exp (t • a)) =
      resolvent a z := by
  let +nondep : NormedAlgebra ℚ A := .restrictScalars ℚ ℂ A
  let b : A := a - algebraMap ℂ A z
  let F : ℝ → A := fun t => exp (t • b)
  have hsplit (t : ℝ) : F t = Complex.exp (-z * (t : ℂ)) • exp (t • a) := by
    have ht : t • b = algebraMap ℂ A (-z * (t : ℂ)) + t • a := by
      simp only [b, smul_sub, Algebra.algebraMap_eq_smul_one, ← Complex.coe_smul,
        smul_smul, neg_mul, neg_smul]
      rw [mul_comm (t : ℂ) z]
      abel
    dsimp only [F]
    rw [ht, exp_add_of_commute (Algebra.commutes _ _),
      ← algebraMap_exp_comm, ← Complex.exp_eq_exp_ℂ]
    exact (Algebra.smul_def _ _).symm
  have hnorm (t : ℝ) (ht : 0 ≤ t) :
      ‖F t‖ ≤ C * Real.exp ((ω - z.re) * t) := by
    rw [hsplit, norm_smul, Complex.norm_exp]
    have hre : (-z * (t : ℂ)).re = -z.re * t := by
      simp [Complex.mul_re]
    rw [hre]
    calc
      _ ≤ Real.exp (-z.re * t) * (C * Real.exp (ω * t)) :=
        mul_le_mul_of_nonneg_left (hbound t ht) (Real.exp_nonneg _)
      _ = C * Real.exp ((ω - z.re) * t) := by
        rw [← show -z.re * t + ω * t = (ω - z.re) * t by ring, Real.exp_add]
        ring
  have hmajor : IntegrableOn (fun t : ℝ => C * Real.exp ((ω - z.re) * t)) (Ioi 0) :=
    (integrableOn_exp_mul_Ioi (sub_neg.mpr hz) 0).const_mul C
  have hcont : Continuous F := continuous_iff_continuousAt.mpr fun t =>
    (hasDerivAt_exp_smul_const' b t).continuousAt
  have hint : IntegrableOn F (Ioi 0) := by
    apply hmajor.mono' hcont.aestronglyMeasurable
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact hnorm t (le_of_lt ht)
  have hlim : Tendsto F atTop (𝓝 0) := by
    have hneg : Tendsto (fun t : ℝ => (ω - z.re) * t) atTop atBot :=
      (tendsto_const_mul_atBot_of_neg (sub_neg.mpr hz)).2 tendsto_id
    have hupper : Tendsto (fun t : ℝ => C * Real.exp ((ω - z.re) * t)) atTop (𝓝 0) := by
      simpa only [Function.comp_apply, mul_zero] using (Real.tendsto_exp_atBot.comp hneg).const_mul C
    apply (tendsto_zero_iff_norm_tendsto_zero).2
    refine squeeze_zero' (Eventually.of_forall fun t => norm_nonneg (F t)) ?_ hupper
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    exact hnorm t ht
  let G : A := ∫ t : ℝ in Ioi 0, F t
  have hl := integral_Ioi_of_hasDerivAt_of_tendsto'
    (a := (0 : ℝ)) (f := F) (f' := fun t => b * F t)
    (fun t _ => hasDerivAt_exp_smul_const' b t)
    ((ContinuousLinearMap.mul ℝ A b).integrable_comp hint) hlim
  have hr := integral_Ioi_of_hasDerivAt_of_tendsto'
    (a := (0 : ℝ)) (f := F) (f' := fun t => F t * b)
    (fun t _ => hasDerivAt_exp_smul_const b t)
    (((ContinuousLinearMap.mul ℝ A).flip b).integrable_comp hint) hlim
  rw [integral_const_mul_of_integrable hint] at hl
  rw [integral_mul_const_of_integrable hint] at hr
  have hleft : (algebraMap ℂ A z - a) * G = 1 := by
    rw [show algebraMap ℂ A z - a = -b by simp [b, neg_sub], neg_mul]
    change -(b * ∫ t : ℝ in Ioi 0, F t) = 1
    rw [hl]
    simp [F]
  have hright : G * (algebraMap ℂ A z - a) = 1 := by
    rw [show algebraMap ℂ A z - a = -b by simp [b, neg_sub], mul_neg]
    change -((∫ t : ℝ in Ioi 0, F t) * b) = 1
    rw [hr]
    simp [F]
  have hres : z ∈ resolventSet ℂ a :=
    ⟨⟨algebraMap ℂ A z - a, G, hleft, hright⟩, rfl⟩
  simp_rw [← hsplit]
  change G = resolvent a z
  rw [spectrum.resolvent_eq hres]
  calc
    G = (↑(hres.unit⁻¹) : A) * ((algebraMap ℂ A z - a) * G) := by
      rw [← mul_assoc, hres.val_inv_mul, one_mul]
    _ = _ := by rw [hleft, mul_one]

end NormedSpace
