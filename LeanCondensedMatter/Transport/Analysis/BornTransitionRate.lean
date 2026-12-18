import LeanCondensedMatter.Transport.Analysis.RadialDensityOfStates
import LeanCondensedMatter.Math.Analysis.Lorentzian.Pole
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Topology.Order.ProjIcc
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

set_option linter.style.header false

/-!
# Born transition rates

For the diagonal scattering term of Culcer, Sekine and MacDonald,
arXiv:1612.06865, Eqs. (26)–(27), distinguish the switching rate `η` in
`exp(-ηt)` from the energy half-width `ℏη`. The on-shell limit below tests
the kernel against a supplied continuous weight, not a discrete spectrum.
-/

namespace QuantumTheory.Transport

open Filter MeasureTheory
open scoped Interval

/-- Lorentzian-broadened rate for a supplied squared matrix element or spectral weight. -/
noncomputable def regularizedBornRate (hbar η gap weight : ℝ) : ℝ :=
  (2 / hbar ^ 2) * Lorentzian.spectralKernel (gap / hbar) η * weight

/-- The inverse-time regulator corresponds to energy half-width `hbar * η`.
In energy units the scalar prefactor is `2 / hbar`. -/
theorem regularizedBornRate_eq_energyWidth
    (hbar η gap weight : ℝ) (hhbar : 0 < hbar) (hη : 0 < η) :
    regularizedBornRate hbar η gap weight =
      (2 / hbar) * Lorentzian.spectralKernel gap (hbar * η) * weight := by
  have hd : η ^ 2 + (gap / hbar) ^ 2 ≠ 0 := by positivity
  have hd' : (hbar * η) ^ 2 + gap ^ 2 ≠ 0 := by positivity
  unfold regularizedBornRate Lorentzian.spectralKernel
  field_simp [hhbar.ne', hd, hd']

/-- The golden-rule prefactor times the on-shell weight on a fixed energy window. -/
theorem tendsto_integral_regularizedBornRate
    (hbar radius : ℝ) (hhbar : 0 < hbar) (hradius : 0 < radius)
    (weight : ℝ → ℝ) (hweight : ContinuousOn weight (Set.Icc (-radius) radius)) :
    Tendsto (fun η : ℝ => ∫ gap in -radius..radius,
      regularizedBornRate hbar η gap (weight gap))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds ((2 * Real.pi / hbar) * weight 0)) := by
  let factor : ℝ × ℝ → ℂ := fun p => (weight p.1 : ℂ)
  have h := Lorentzian.tendsto_integral_spectralKernel_mul factor radius hradius
    ⟨1, by norm_num, Complex.continuous_ofReal.continuousOn.comp
      (hweight.comp continuous_fst.continuousOn (fun _ hp => hp.1))
      (fun _ _ => Set.mem_univ _)⟩
  have hwidth : Tendsto (fun η : ℝ => hbar * η)
      (nhdsWithin 0 (Set.Ioi 0)) (nhdsWithin 0 (Set.Ioi 0)) := by
    rw [tendsto_iff_comap, comap_mulLeft_nhdsGT_zero hhbar]
  have hreal := (Complex.continuous_re.tendsto (Real.pi • factor (0, 0))).comp (h.comp hwidth)
  have hbase : Tendsto (fun η : ℝ => ∫ gap in -radius..radius,
      Lorentzian.spectralKernel gap (hbar * η) * weight gap)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (Real.pi * weight 0)) := by
    simpa only [Function.comp_def, factor, ← Complex.ofReal_mul,
      intervalIntegral.integral_ofReal, Complex.ofReal_re, Complex.real_smul] using hreal
  have hscaled := hbase.const_mul (2 / hbar)
  rw [show (2 / hbar) * (Real.pi * weight 0) =
    (2 * Real.pi / hbar) * weight 0 by ring] at hscaled
  apply hscaled.congr'
  filter_upwards [self_mem_nhdsWithin] with η hη
  rw [← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro gap _
  change (2 / hbar) * (Lorentzian.spectralKernel gap (hbar * η) * weight gap) =
    regularizedBornRate hbar η gap (weight gap)
  rw [regularizedBornRate_eq_energyWidth hbar η gap (weight gap) hhbar hη, mul_assoc]

/-- On an increasing dispersion branch with symmetric energy endpoints, the radial
Jacobian gives the density of states at any supplied shell point. Positive slope
yields the continuous inverse on this branch; no inverse dispersion is input.
Angular integration is supplied. -/
theorem tendsto_radial_integral_regularizedBornRate
    (d : ℕ) (coefficient hbar a b radius : ℝ)
    (hhbar : 0 < hbar) (hab : a ≤ b) (hradius : 0 < radius)
    (gap slope weight : ℝ → ℝ)
    (hderiv : ∀ p ∈ Set.Icc a b, HasDerivAt gap (slope p) p)
    (hslope : ContinuousOn slope (Set.Icc a b))
    (hslopePos : ∀ p ∈ Set.Icc a b, 0 < slope p)
    (hleft : gap a = -radius) (hright : gap b = radius)
    {pF : ℝ} (hpF : pF ∈ Set.Icc a b) (honShell : gap pF = 0)
    (hweight : ContinuousOn weight (Set.Icc a b)) :
    Tendsto (fun η : ℝ => ∫ p in a..b,
      regularizedBornRate hbar η (gap p) (weight p) *
        (coefficient * ((d : ℝ) * p ^ (d - 1))))
      (nhdsWithin 0 (Set.Ioi 0))
      (nhds ((2 * Real.pi / hbar) *
        (radialDensityOfStates d coefficient pF (slope pF) * weight pF))) := by
  have hc : ContinuousOn gap (Set.Icc a b) :=
    fun x hx => (hderiv x hx).continuousAt.continuousWithinAt
  have hmono := strictMonoOn_of_deriv_pos (convex_Icc a b) hc fun x hx =>
    (hderiv x (interior_subset hx)).deriv.symm ▸ hslopePos x (interior_subset hx)
  have himage := hc.image_Icc_of_monotoneOn hab hmono.monotoneOn
  rw [hleft, hright] at himage
  have hgap : Set.MapsTo gap (Set.Icc a b) (Set.Icc (-radius) radius) :=
    Set.mapsTo_iff_image_subset.mpr himage.subset
  let branch := StrictMono.orderIsoOfSurjective (hgap.restrict gap _ _)
    (fun x y h => hmono x.property y.property h)
    (hgap.restrict_surjective_iff.mpr himage.symm.subset)
  let inverse (E : ℝ) : ℝ := branch.symm (Set.projIcc (-radius) radius (by linarith) E)
  have hinverse : Continuous inverse :=
    continuous_subtype_val.comp (branch.symm.continuous.comp continuous_projIcc)
  have hinverseLeft (p : ℝ) (hp : p ∈ Set.Icc a b) : inverse (gap p) = p := by
    change (branch.symm (Set.projIcc _ _ _ (gap p)) : ℝ) = _
    rw [Set.projIcc_of_mem _ (hgap hp)]
    exact congrArg Subtype.val (branch.symm_apply_apply ⟨p, hp⟩)
  let g : ℝ → ℝ := fun p =>
    coefficient * ((d : ℝ) * p ^ (d - 1) / slope p) * weight p
  let density : ℝ → ℝ := g ∘ inverse
  have hg : ContinuousOn g (Set.Icc a b) := by
    dsimp only [g]
    exact (continuousOn_const.mul
      ((continuousOn_const.mul (continuousOn_id.pow _)).div hslope
        (fun p hp => (hslopePos p hp).ne'))).mul hweight
  have hdensity : ContinuousOn density (Set.Icc (-radius) radius) :=
    hg.comp hinverse.continuousOn (fun _ _ => (branch.symm _).property)
  have hlimit := tendsto_integral_regularizedBornRate hbar radius hhbar hradius density hdensity
  have hzero : inverse 0 = pF := honShell ▸ hinverseLeft pF hpF
  rw [radialDensityOfStates, abs_of_pos (hslopePos pF hpF), ← hzero]
  apply hlimit.congr'
  filter_upwards [self_mem_nhdsWithin] with η hη
  let F : ℝ → ℝ := fun x => regularizedBornRate hbar η x (density x)
  have hF : ContinuousOn F (Set.Icc (-radius) radius) := by
    dsimp only [F, regularizedBornRate]
    exact (continuousOn_const.mul
      ((Lorentzian.continuous_spectralKernel_fixed_broadening η
        (ne_of_gt hη)).comp (continuous_id.div_const hbar)).continuousOn).mul hdensity
  have hsub := intervalIntegral.integral_comp_mul_deriv'
    (a := a) (b := b) (f := gap) (f' := slope) (g := F)
    (fun p hp => hderiv p (by simpa only [Set.uIcc_of_le hab] using hp))
    (by simpa only [Set.uIcc_of_le hab] using hslope)
    (hF.mono (by
      rw [Set.uIcc_of_le hab]
      rintro _ ⟨p, hp, rfl⟩
      exact hgap hp))
  change (∫ x in -radius..radius, F x) = _
  rw [← hleft, ← hright, ← hsub]
  apply intervalIntegral.integral_congr
  intro p hp
  have hp' : p ∈ Set.Icc a b := by simpa only [Set.uIcc_of_le hab] using hp
  change F (gap p) * slope p =
    regularizedBornRate hbar η (gap p) (weight p) *
      (coefficient * ((d : ℝ) * p ^ (d - 1)))
  simp only [F, density, Function.comp_apply, hinverseLeft p hp', g, regularizedBornRate]
  field_simp [(hslopePos p hp').ne']

end QuantumTheory.Transport
