import LeanCondensedMatter.Analysis.Calculus.CompactSupportInterval
import LeanCondensedMatter.Analysis.Lorentzian.Kernel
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

/-- If the threshold lies in a fixed symmetric window, the strict threshold truncates the
Lorentzian energy integral exactly at the threshold. The strict-vs-nonstrict endpoint difference
is a singleton and hence invisible to Lebesgue integration. -/
theorem integral_strictThreshold_mul_spectralKernel_of_cutoff_mem
    (center cutoff radius broadening : ℝ)
    (hleft : center - radius ≤ cutoff)
    (hright : cutoff ≤ center + radius) :
    (∫ energy in center - radius..center + radius,
        (if energy < cutoff then (1 : ℝ) else 0) *
          spectralKernel (energy - center) broadening) =
      ∫ energy in center - radius..cutoff,
        spectralKernel (energy - center) broadening := by
  exact MeasureTheory.integral_strictThreshold_mul
    (fun energy => spectralKernel (energy - center) broadening) hleft hright

/-- Exact arctangent form of the Threshold-truncated finite-window integral. -/
theorem integral_strictThreshold_mul_spectralKernel_eq_arctan_of_cutoff_mem
    (center cutoff radius broadening : ℝ)
    (hleft : center - radius ≤ cutoff)
    (hright : cutoff ≤ center + radius) :
    (∫ energy in center - radius..center + radius,
        (if energy < cutoff then (1 : ℝ) else 0) *
          spectralKernel (energy - center) broadening) =
      Real.arctan ((cutoff - center) / broadening) +
        Real.arctan (radius / broadening) := by
  rw [integral_strictThreshold_mul_spectralKernel_of_cutoff_mem
    center cutoff radius broadening hleft hright]
  rw [intervalIntegral.integral_comp_sub_right
    (fun offset => spectralKernel offset broadening) center,
    integral_spectralKernel, show center - radius - center = -radius by ring,
    show (-radius) / broadening = -(radius / broadening) by ring, Real.arctan_neg]
  ring

/-- Every fixed positive symmetric energy window around a pole below the threshold captures asymptotic
strict-threshold Lorentzian weight `π`, whether or not the window crosses the threshold. -/
theorem tendsto_strictThreshold_spectralKernel_below_finite_window
    (center cutoff radius : ℝ)
    (hradius : 0 < radius) (hbelow : center < cutoff) :
    Tendsto
      (fun broadening : ℝ =>
        ∫ energy in center - radius..center + radius,
          (if energy < cutoff then (1 : ℝ) else 0) *
            spectralKernel (energy - center) broadening)
      (nhdsWithin 0 (Set.Ioi 0))
      (nhds Real.pi) := by
  by_cases hright : cutoff ≤ center + radius
  · have hleft : center - radius ≤ cutoff := by linarith
    have hfermi := tendsto_arctan_pos_div_broadening
      (cutoff - center) (by linarith)
    have hradius' := tendsto_arctan_pos_div_broadening radius hradius
    have hsum := hfermi.add hradius'
    rw [show Real.pi / 2 + Real.pi / 2 = Real.pi by ring] at hsum
    refine hsum.congr' ?_
    filter_upwards with broadening
    exact (integral_strictThreshold_mul_spectralKernel_eq_arctan_of_cutoff_mem
      center cutoff radius broadening hleft hright).symm
  · have hbounds : center - radius ≤ center + radius := by linarith
    have hweight : ∀ energy ∈ Set.uIcc (center - radius) (center + radius),
        (if energy < cutoff then (1 : ℝ) else 0) = 1 := by
      intro energy henergy
      rw [Set.uIcc_of_le hbounds] at henergy
      exact ite_eq_left (lt_of_le_of_lt henergy.2 (lt_of_not_ge hright))
    have h := tendsto_integral_weight_mul_spectralKernel_of_ae_eq_const_on
      (fun energy : ℝ => if energy < cutoff then 1 else 0) center 1 radius hradius
      (Filter.Eventually.of_forall hweight)
    simpa using h

/-- Every fixed positive symmetric energy window around a pole above the threshold has asymptotic
strict-threshold Lorentzian weight `0`, whether or not the window crosses the threshold. -/
theorem tendsto_strictThreshold_spectralKernel_above_finite_window
    (center cutoff radius : ℝ)
    (hradius : 0 < radius) (habove : cutoff < center) :
    Tendsto
      (fun broadening : ℝ =>
        ∫ energy in center - radius..center + radius,
          (if energy < cutoff then (1 : ℝ) else 0) *
            spectralKernel (energy - center) broadening)
      (nhdsWithin 0 (Set.Ioi 0))
      (nhds 0) := by
  by_cases hleft : center - radius ≤ cutoff
  · have hright : cutoff ≤ center + radius := by linarith
    have hfermi := tendsto_arctan_neg_div_broadening
      (cutoff - center) (by linarith)
    have hradius' := tendsto_arctan_pos_div_broadening radius hradius
    have hsum := hfermi.add hradius'
    rw [show -Real.pi / 2 + Real.pi / 2 = 0 by ring] at hsum
    refine hsum.congr' ?_
    filter_upwards with broadening
    exact (integral_strictThreshold_mul_spectralKernel_eq_arctan_of_cutoff_mem
      center cutoff radius broadening hleft hright).symm
  · have hbounds : center - radius ≤ center + radius := by linarith
    have hweight : ∀ energy ∈ Set.uIcc (center - radius) (center + radius),
        (if energy < cutoff then (1 : ℝ) else 0) = 0 := by
      intro energy henergy
      rw [Set.uIcc_of_le hbounds] at henergy
      exact ite_eq_right (not_lt.mpr (le_trans (le_of_not_ge hleft) henergy.1))
    have h := tendsto_integral_weight_mul_spectralKernel_of_ae_eq_const_on
      (fun energy : ℝ => if energy < cutoff then 1 else 0) center 0 radius hradius
      (Filter.Eventually.of_forall hweight)
    simpa using h

/-- On a symmetric window centered exactly at the threshold, the strict threshold keeps
exactly one half of the Lorentzian spectral mass. -/
theorem integral_strictThreshold_spectralKernel_at_cutoff_eq_half_mass
    (cutoff radius broadening : ℝ) (hradius : 0 ≤ radius) :
    (∫ energy in cutoff - radius..cutoff + radius,
        (if energy < cutoff then (1 : ℝ) else 0) *
          spectralKernel (energy - cutoff) broadening) =
      (1 / 2 : ℝ) *
        (∫ offset in -radius..radius,
          spectralKernel offset broadening) := by
  rw [integral_strictThreshold_mul_spectralKernel_eq_arctan_of_cutoff_mem
    cutoff cutoff radius broadening (by linarith) (by linarith),
    integral_spectralKernel_symmetric]
  simp

/-- An exact threshold-centered pole contributes half of the full Lorentzian mass in every fixed positive
symmetric window. -/
theorem tendsto_strictThreshold_spectralKernel_at_cutoff_finite_window
    (cutoff radius : ℝ) (hradius : 0 < radius) :
    Tendsto
      (fun broadening : ℝ =>
        ∫ energy in cutoff - radius..cutoff + radius,
          (if energy < cutoff then (1 : ℝ) else 0) *
            spectralKernel (energy - cutoff) broadening)
      (nhdsWithin 0 (Set.Ioi 0))
      (nhds (Real.pi / 2)) := by
  have hmass := tendsto_integral_spectralKernel_symmetric radius hradius
  have hhalf :=
    (tendsto_const_nhds : Tendsto (fun _ : ℝ => (1 / 2 : ℝ))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (1 / 2 : ℝ))).mul hmass
  rw [show (1 / 2 : ℝ) * Real.pi = Real.pi / 2 by ring] at hhalf
  refine hhalf.congr' ?_
  filter_upwards with broadening
  exact (integral_strictThreshold_spectralKernel_at_cutoff_eq_half_mass
    cutoff radius broadening hradius.le).symm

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
  rcases lt_trichotomy center cutoff with hbelow | heq | habove
  · simpa [strictThresholdPoleWeight, hbelow] using
      tendsto_strictThreshold_spectralKernel_below_finite_window
        center cutoff radius hradius hbelow
  · subst cutoff
    simpa [strictThresholdPoleWeight] using
      tendsto_strictThreshold_spectralKernel_at_cutoff_finite_window
        center radius hradius
  · simpa [strictThresholdPoleWeight, habove,
      not_lt.mpr habove.le] using
      tendsto_strictThreshold_spectralKernel_above_finite_window
        center cutoff radius hradius habove

end

end Lorentzian
