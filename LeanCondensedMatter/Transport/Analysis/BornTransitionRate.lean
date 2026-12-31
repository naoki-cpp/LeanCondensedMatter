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
noncomputable def regularizedBornRate (hbar η : ℝ) (_hhbar : hbar ≠ 0) (gap weight : ℝ) : ℝ :=
  (2 / hbar ^ 2) * Lorentzian.spectralKernel (gap / hbar) η * weight

/-- The inverse-time regulator corresponds to energy half-width `hbar * η`.
In energy units the scalar prefactor is `2 / hbar`. -/
theorem regularizedBornRate_eq_energyWidth
    (hbar η gap weight : ℝ) (hhbar : 0 < hbar) (hη : 0 < η) :
    regularizedBornRate hbar η hhbar.ne' gap weight =
      (2 / hbar) * Lorentzian.spectralKernel gap (hbar * η) * weight := by
  have hd : η ^ 2 + (gap / hbar) ^ 2 ≠ 0 := by positivity
  have hd' : (hbar * η) ^ 2 + gap ^ 2 ≠ 0 := by positivity
  simp only [regularizedBornRate, Lorentzian.spectralKernel, ite_eq_right hη.ne',
    ite_eq_right (mul_pos hhbar hη).ne']
  field_simp [hhbar.ne', hd, hd']

/-- The rate is twice the switching rate times the squared resolvent magnitude and weight. -/
theorem regularizedBornRate_eq_inv_normSq
    (hbar η E E' w : ℝ) (hhbar : 0 < hbar) (hη : 0 < η) :
    regularizedBornRate hbar η hhbar.ne' (E' - E) w =
      2 * η * (Complex.normSq ((E : ℂ) + ((hbar * η : ℝ) : ℂ) * Complex.I - (E' : ℂ)))⁻¹ * w := by
  rw [regularizedBornRate_eq_energyWidth _ _ _ _ hhbar hη]
  simp only [Lorentzian.spectralKernel, ite_eq_right (mul_pos hhbar hη).ne', Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
    show ((E : ℂ) + ((hbar * η : ℝ) : ℂ) * Complex.I).re = E by simp,
    show ((E : ℂ) + ((hbar * η : ℝ) : ℂ) * Complex.I).im = hbar * η by simp,
    Complex.ofReal_re, Complex.ofReal_im, sub_zero, ← pow_two]
  rw [sub_sq_comm E E', add_comm ((E' - E) ^ 2), div_eq_mul_inv (hbar * η), ← mul_assoc,
    show 2 / hbar * (hbar * η) = 2 * η by field_simp]

/-- The golden-rule prefactor times the on-shell weight on a fixed energy window. -/
theorem tendsto_integral_regularizedBornRate
    (hbar radius : ℝ) (hhbar : 0 < hbar) (hradius : 0 < radius)
    (weight : ℝ → ℝ) (hweight : ContinuousOn weight (Set.Icc (-radius) radius)) :
    Tendsto (fun η : ℝ => ∫ gap in -radius..radius,
      regularizedBornRate hbar η hhbar.ne' gap (weight gap))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds ((2 * Real.pi / hbar) * weight 0)) := by
  have horder : -radius ≤ radius := neg_le_self hradius.le
  have hw (γ : ℝ) : IntervalIntegrable
      (fun gap => Lorentzian.spectralKernel gap γ * weight gap) volume (-radius) radius :=
    (Lorentzian.intervalIntegrable_spectralKernel _ _ γ).mul_continuousOn
      (by rwa [Set.uIcc_of_le horder])
  have hscaled (η : ℝ) : IntervalIntegrable
      (fun gap => Lorentzian.spectralKernel gap (hbar * η) * weight gap) volume (-radius) radius :=
    hw _
  have _hi (η : ℝ) (hη : 0 < η) : IntervalIntegrable
      (fun gap => regularizedBornRate hbar η hhbar.ne' gap (weight gap)) volume (-radius) radius := by
    simp_rw [regularizedBornRate_eq_energyWidth _ _ _ _ hhbar hη, mul_assoc]
    exact (hscaled η).const_mul _
  have h := Lorentzian.tendsto_integral_spectralKernel_mul_rclike (fun p => weight p.1)
    radius hradius
    ⟨1, by norm_num, hweight.comp continuous_fst.continuousOn (fun _ hp => hp.1)⟩
  simp only [RCLike.ofReal_real_eq_id, id_eq, smul_eq_mul] at h
  have hwidth : Tendsto (fun η : ℝ => hbar * η)
      (nhdsWithin 0 (Set.Ioi 0)) (nhdsWithin 0 (Set.Ioi 0)) := by
    rw [tendsto_iff_comap, comap_mulLeft_nhdsGT_zero hhbar]
  rw [show (2 * Real.pi / hbar) * weight 0 =
    (2 / hbar) * (Real.pi * weight 0) by ring]
  refine ((h.comp hwidth).const_mul (2 / hbar)).congr' ?_
  refine (show ∀ᶠ η : ℝ in nhdsWithin 0 (Set.Ioi 0), 0 < η from self_mem_nhdsWithin).mono ?_
  intro η hη
  dsimp only
  have _hscaled := (hscaled η).const_mul (2 / hbar)
  rw [Function.comp_apply, ← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro gap _
  exact (mul_assoc (2 / hbar) _ _).symm.trans
    (regularizedBornRate_eq_energyWidth hbar η gap (weight gap) hhbar hη).symm

/-- On an increasing dispersion branch with symmetric energy endpoints, the radial
Jacobian gives the density of states at any supplied shell point. Positive slope
yields the continuous inverse on this branch; no inverse dispersion is input.
Angular integration is supplied. -/
theorem tendsto_radial_integral_regularizedBornRate
    (d : ℕ) (hd : 0 < d) (coefficient hbar a b radius : ℝ)
    (hhbar : 0 < hbar) (hab : a ≤ b) (hradius : 0 < radius)
    (gap slope weight : ℝ → ℝ)
    (hderiv : ∀ p ∈ Set.Icc a b, HasDerivAt gap (slope p) p)
    (hslope : ContinuousOn slope (Set.Icc a b))
    (hslopePos : ∀ p ∈ Set.Icc a b, 0 < slope p)
    (hleft : gap a = -radius) (hright : gap b = radius)
    {pF : ℝ} (hpF : pF ∈ Set.Icc a b) (honShell : gap pF = 0)
    (hweight : ContinuousOn weight (Set.Icc a b)) :
    Tendsto (fun η : ℝ => ∫ p in a..b,
      regularizedBornRate hbar η hhbar.ne' (gap p) (weight p) *
        (coefficient * ((d : ℝ) * p ^ (d - 1))))
      (nhdsWithin 0 (Set.Ioi 0))
      (nhds ((2 * Real.pi / hbar) *
        (radialDensityOfStates d coefficient pF (slope pF) hd (hslopePos pF hpF).ne' * weight pF))) := by
  have hc : ContinuousOn gap (Set.Icc a b) :=
    fun x hx => (hderiv x hx).continuousAt.continuousWithinAt
  have _hi (η : ℝ) (hη : 0 < η) : IntervalIntegrable (fun p =>
      regularizedBornRate hbar η hhbar.ne' (gap p) (weight p) *
        (coefficient * ((d : ℝ) * p ^ (d - 1)))) volume a b := by
    have hker := (Lorentzian.continuous_spectralKernel_fixed_broadening η hη.ne').comp_continuousOn
      (hc.div_const hbar)
    exact (((continuousOn_const.mul hker).mul hweight).mul
      (continuousOn_const.mul (continuousOn_const.mul (continuousOn_id.pow _)))).intervalIntegrable_of_Icc hab
  have _hd (x : ℝ) (hx : x ∈ interior (Set.Icc a b)) :=
    (hderiv x (interior_subset hx)).differentiableAt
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
  have hmem (x : ℝ) : inverse x ∈ Set.Icc a b :=
    (branch.symm (Set.projIcc (-radius) radius (by linarith) x)).property
  have hn (x : ℝ) : slope (inverse x) ≠ 0 := (hslopePos _ (hmem x)).ne'
  let density (x : ℝ) :=
    coefficient * ((d : ℝ) * (inverse x) ^ (d - 1) / slope (inverse x)) * weight (inverse x)
  have hdensity : ContinuousOn density (Set.Icc (-radius) radius) :=
    (continuousOn_const.mul
      ((continuousOn_const.mul (hinverse.continuousOn.pow _)).div
        (hslope.comp hinverse.continuousOn (fun x _ => hmem x)) (fun x _ => hn x))).mul
          (hweight.comp hinverse.continuousOn (fun x _ => hmem x))
  have hFcont (η : ℝ) (hη : 0 < η) : ContinuousOn
      (fun x => regularizedBornRate hbar η hhbar.ne' x (density x)) (Set.Icc (-radius) radius) :=
    (continuousOn_const.mul ((Lorentzian.continuous_spectralKernel_fixed_broadening η
      hη.ne').comp (continuous_id.div_const hbar)).continuousOn).mul hdensity
  have _hFint (η : ℝ) (hη : 0 < η) :=
    (hFcont η hη).intervalIntegrable_of_Icc (μ := volume) (neg_le_self hradius.le)
  have hlimit := tendsto_integral_regularizedBornRate hbar radius hhbar hradius density hdensity
  have hzero : inverse 0 = pF := honShell ▸ hinverseLeft pF hpF
  have _hp := (hslopePos pF hpF).ne'
  rw [radialDensityOfStates, abs_of_pos (hslopePos pF hpF), ← hzero]
  apply hlimit.congr'
  refine (show ∀ᶠ η : ℝ in nhdsWithin 0 (Set.Ioi 0), 0 < η from self_mem_nhdsWithin).mono ?_
  intro η hη
  dsimp only
  let F : ℝ → ℝ := fun x => regularizedBornRate hbar η hhbar.ne' x (density x)
  have hF : ContinuousOn F (Set.Icc (-radius) radius) := hFcont η hη
  have _hcomp := ((hF.comp hc hgap).mul hslope).intervalIntegrable_of_Icc (μ := volume) hab
  have _himage : IntervalIntegrable F volume (gap a) (gap b) := by
    rw [hleft, hright]
    exact _hFint η hη
  have _hleft : IntervalIntegrable F volume (gap a) radius := by
    rw [hleft]
    exact _hFint η hη
  have _hproduct : IntervalIntegrable (fun x => F (gap x) * slope x) volume a b := _hcomp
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
    regularizedBornRate hbar η hhbar.ne' (gap p) (weight p) *
      (coefficient * ((d : ℝ) * p ^ (d - 1)))
  have _hs := (hslopePos p hp').ne'
  simp only [F, density, hinverseLeft p hp', regularizedBornRate]
  field_simp [(hslopePos p hp').ne']

end QuantumTheory.Transport
