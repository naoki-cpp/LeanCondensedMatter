import LeanCondensedMatter.Math.Analysis.Calculus.CompactSupportInterval
import LeanCondensedMatter.Math.Analysis.Lorentzian.Kernel
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Tactic.Ring

set_option linter.style.header false

/-!
# Strict-threshold Lorentzian integrals

Exact truncation and positive zero-broadening limits of a shifted Lorentzian
kernel multiplied by a strict step. The weight depends only on the ordering of
the center and threshold.
-/

namespace Lorentzian

noncomputable section

open Filter MeasureTheory

/-- The asymptotic strict-threshold Lorentzian weight assigned to an isolated pole on a symmetric
finite energy window. -/
def strictThresholdPoleWeight (cutoff center : ℝ) : ℝ :=
  if center < cutoff then Real.pi
  else if cutoff < center then 0
  else Real.pi / 2

@[simp] theorem strictThresholdPoleWeight_of_below
    {cutoff center : ℝ} (h : center < cutoff) :
    strictThresholdPoleWeight cutoff center = Real.pi := by
  simp [strictThresholdPoleWeight, h]

@[simp] theorem strictThresholdPoleWeight_of_above
    {cutoff center : ℝ} (h : cutoff < center) :
    strictThresholdPoleWeight cutoff center = 0 := by
  simp [strictThresholdPoleWeight, h, not_lt.mpr h.le]

@[simp] theorem strictThresholdPoleWeight_at_cutoff
    (cutoff : ℝ) :
    strictThresholdPoleWeight cutoff cutoff = Real.pi / 2 := by
  simp [strictThresholdPoleWeight]

private theorem intervalIntegrable_strictThreshold_spectralKernel
    (a b center cutoff broadening : ℝ) :
    IntervalIntegrable (fun energy => (if energy < cutoff then (1 : ℝ) else 0) *
      spectralKernel (energy - center) broadening) volume a b := by
  have h : IntervalIntegrable (fun x => spectralKernel (x - center) broadening) volume a b := by
    by_cases hb : broadening = 0
    · simp [spectralKernel, hb]
    exact ((continuous_spectralKernel_fixed_broadening _ hb).comp
      (continuous_id.sub continuous_const)).intervalIntegrable _ _
  rw [intervalIntegrable_iff]
  have heq : (fun x => (if x < cutoff then (1 : ℝ) else 0) *
      spectralKernel (x - center) broadening) =
      (Set.Iio cutoff).indicator (fun x => spectralKernel (x - center) broadening) := by
    funext x
    simp only [Set.indicator, Set.mem_Iio, ite_mul, one_mul, zero_mul]
  rw [heq]
  exact h.def'.indicator measurableSet_Iio

/-- Unified strict-threshold finite-window pole extraction. -/
theorem tendsto_strictThreshold_spectralKernel_finite_window
    (center cutoff radius : ℝ) (hradius : 0 < radius) :
    Tendsto
      (fun broadening : ℝ =>
        ∫ energy in center - radius..center + radius,
          (if energy < cutoff then (1 : ℝ) else 0) *
            spectralKernel (energy - center) broadening)
      (nhdsWithin 0 (Set.Ioi 0))
      (nhds (strictThresholdPoleWeight cutoff center)) := by
  let c := max (center - radius) (min cutoff (center + radius))
  have hbounds : center - radius ≤ center + radius := by linarith
  have hleft : center - radius ≤ c := le_max_left _ _
  have hright : c ≤ center + radius := max_le hbounds (min_le_right _ _)
  have hexact (broadening : ℝ) (hbroadening : broadening ≠ 0) :
      (∫ energy in center - radius..center + radius,
          (if energy < cutoff then (1 : ℝ) else 0) *
            spectralKernel (energy - center) broadening) =
        Real.arctan ((c - center) / broadening) +
          Real.arctan (radius / broadening) := by
    have hshift (a b : ℝ) :
        IntervalIntegrable (fun energy => spectralKernel (energy - center) broadening)
          volume a b :=
      ((continuous_spectralKernel_fixed_broadening _ hbroadening).comp
        (continuous_id.sub continuous_const)).intervalIntegrable _ _
    have _hstep : IntervalIntegrable
        (fun energy => if energy < c then spectralKernel (energy - center) broadening else 0)
        volume (center - radius) (center + radius) := by
      simpa only [ite_mul, one_mul, zero_mul] using intervalIntegrable_strictThreshold_spectralKernel
        (center - radius) (center + radius) center c broadening
    calc
      _ = ∫ energy in center - radius..center + radius,
          (if energy < c then (1 : ℝ) else 0) *
            spectralKernel (energy - center) broadening := by
        apply intervalIntegral.integral_congr_ae
        filter_upwards [(volume : Measure ℝ).ae_ne (center + radius)] with energy hne
        intro henergy
        rw [Set.uIoc_of_le hbounds] at henergy
        have hlt : energy < center + radius := lt_of_le_of_ne henergy.2 hne
        have hcut : energy < c ↔ energy < cutoff := by
          simp [c, lt_max_iff, lt_min_iff, not_lt.mpr henergy.1.le, hlt]
        by_cases h : energy < cutoff
        · simp only [ite_eq_left h, ite_eq_left (hcut.mpr h)]
        · simp only [ite_eq_right h, ite_eq_right (fun hc => h (hcut.mp hc))]
      _ = ∫ energy in center - radius..c,
          spectralKernel (energy - center) broadening := by
        simpa only [Set.indicator, Set.mem_Iio, ite_mul, one_mul, zero_mul] using
          (MeasureTheory.integral_indicator_Iio (μ := volume)
            (fun energy => spectralKernel (energy - center) broadening) hleft hright
            (hshift _ _))
      _ = _ := by
        rw [intervalIntegral.integral_comp_sub_right
          (fun offset => spectralKernel offset broadening) center,
          integral_spectralKernel _ _ _ hbroadening,
          show center - radius - center = -radius by ring,
          neg_div, Real.arctan_neg, sub_neg_eq_add]
  have hr := tendsto_arctan_pos_div_broadening radius hradius
  have hlimit : Tendsto
      (fun broadening : ℝ => Real.arctan ((c - center) / broadening) +
        Real.arctan (radius / broadening))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (strictThresholdPoleWeight cutoff center)) := by
    rcases lt_trichotomy center cutoff with hbelow | heq | habove
    · have hc : center < c :=
        lt_of_lt_of_le (lt_min hbelow (by linarith)) (le_max_right _ _)
      have h := (tendsto_arctan_pos_div_broadening (c - center) (sub_pos.mpr hc)).add hr
      rw [show Real.pi / 2 + Real.pi / 2 = Real.pi by ring] at h
      rw [strictThresholdPoleWeight_of_below hbelow]
      exact h
    · have hc : c = center := by
        dsimp [c]
        rw [← heq, min_eq_left (by linarith), max_eq_right (by linarith)]
      rw [← heq, strictThresholdPoleWeight_at_cutoff]
      refine hr.congr' ?_
      refine Filter.eventually_of_mem self_mem_nhdsWithin ?_
      intro broadening _hbroadening
      change 0 < broadening at _hbroadening
      simp [hc]
    · have hc : c < center :=
        max_lt (by linarith) (lt_of_le_of_lt (min_le_left _ _) habove)
      have h := (tendsto_arctan_neg_div_broadening (c - center) (sub_neg.mpr hc)).add hr
      rw [show -Real.pi / 2 + Real.pi / 2 = 0 by ring] at h
      rw [strictThresholdPoleWeight_of_above habove]
      exact h
  refine hlimit.congr' ?_
  refine Filter.eventually_of_mem self_mem_nhdsWithin ?_
  intro broadening hbroadening
  change 0 < broadening at hbroadening
  exact (hexact broadening hbroadening.ne').symm

end

end Lorentzian
