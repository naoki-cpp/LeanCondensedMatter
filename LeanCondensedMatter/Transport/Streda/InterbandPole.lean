import LeanCondensedMatter.QuantumTheory.GreenFunction.Spectral
import LeanCondensedMatter.Transport.Streda.OperatorKernel
import LeanCondensedMatter.Math.Analysis.Lorentzian.Pole
import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

set_option linter.style.header false

/-!
# Model-independent isolated interband Bastin pole algebra

For an isolated target band, measure probe energy relative to the target pole.  Let

```text
gap = E_target - E_source.
```

The opposite-band source resolvent then has denominator

```text
gap + offset ± i broadening.
```

All model dependence of the regular two-band Hall spectator is carried by `gap` and two ordered
current blocks `forward` and `reverse`.  This module owns the resulting scalar denominator
algebra, fixed-window regularity, Lorentzian pole extraction, and the corresponding `-2 i` Bastin
pole limit.

An energy weight is an ordinary scalar function on the window. No band type, Hamiltonian,
current operator, Berry curvature, momentum variable, or conductivity normalization appears here.
-/

namespace QuantumTheory
namespace Transport

noncomputable section

open Filter

/-- For nonzero resolvent width the ordered pair is continuous across the full
real energy interval, including coincident source and target energies. -/
theorem continuous_scalarBastinBandPairContribution_energy
    (source target Γ : ℝ) (fwd rev : ℂ) (hΓ : Γ ≠ 0) :
    Continuous (fun x => scalarBastinBandPairContribution source target x Γ fwd rev) := by
  have hc (side : SpectralSide) (e : ℝ) :
      Continuous (fun x : ℝ => scalarResolventCoefficient (spectralParameter side x Γ) e) := by
    apply continuous_iff_continuousAt.mpr
    intro x
    apply continuousAt_scalarResolventCoefficient
    · unfold spectralParameter spectralParameterOfRegulator
      fun_prop
    · exact continuousAt_const
    · intro hz
      exact side.regulator_ne_zero hΓ (by simpa using congrArg Complex.im hz)
  unfold scalarBastinBandPairContribution scalarSpectralDifferenceCoefficient
  exact ((((hc .retarded source).pow 2).mul
        ((hc .retarded target).sub (hc .advanced target))).mul continuous_const).sub
    ((((hc .advanced source).pow 2).mul ((hc .retarded target).sub (hc .advanced target))).mul continuous_const)

/-- Pointwise retarded-minus-advanced spectral coefficient vanishes away from a
real spectral pole. This is a scalar statement; taking a limit before energy integration
does not represent the distributional Hall response. -/
theorem tendsto_scalarSpectralDifferenceCoefficient_zero
    (targetEnergy probeEnergy : ℝ)
    (hprobe : probeEnergy ≠ targetEnergy) :
    Filter.Tendsto
      (fun broadening : ℝ =>
        scalarSpectralDifferenceCoefficient targetEnergy probeEnergy broadening)
      (nhds 0) (nhds 0) := by
  have hret := tendsto_scalarResolventCoefficient_spectralParameter_zero
    .retarded probeEnergy targetEnergy hprobe
  have hadv := tendsto_scalarResolventCoefficient_spectralParameter_zero
    .advanced probeEnergy targetEnergy hprobe
  simpa only [scalarSpectralDifferenceCoefficient, spectralParameter_retarded_ofRegulator,
    spectralParameter_advanced_ofRegulator, sub_self] using hret.sub hadv

/-- A scalar Bastin pair vanishes pointwise in the zero-broadening limit away from both poles. -/
theorem tendsto_scalarBastinBandPairContribution_zero
    (sourceEnergy targetEnergy probeEnergy : ℝ) (forward reverse : ℂ)
    (hsource : probeEnergy ≠ sourceEnergy) (htarget : probeEnergy ≠ targetEnergy) :
    Tendsto
      (fun broadening : ℝ =>
        scalarBastinBandPairContribution sourceEnergy targetEnergy probeEnergy broadening
          forward reverse)
      (nhds 0) (nhds 0) := by
  have hside (side : SpectralSide) :=
    tendsto_scalarResolventCoefficient_spectralParameter_zero side probeEnergy sourceEnergy hsource
  have hdiff := tendsto_scalarSpectralDifferenceCoefficient_zero targetEnergy probeEnergy htarget
  have hterm (side : SpectralSide) (z : ℂ) :=
    (((hside side).pow 2).mul hdiff).mul
      (tendsto_const_nhds : Tendsto (fun _ : ℝ => z) (nhds 0) (nhds z))
  simpa only [scalarBastinBandPairContribution, spectralParameter_retarded_ofRegulator,
    spectralParameter_advanced_ofRegulator, mul_zero, zero_mul, sub_self] using
    (hterm .retarded forward).sub (hterm .advanced reverse)

/-- With the sign convention after Eq. (14) of Geng et al. (arXiv:2105.12461), the
positive-width difference is `-2πi` times the normalized Lorentzian `L_η / π`.
For either sign of nonzero width both denominators are off the real axis. -/
theorem scalarSpectralDifferenceCoefficient_eq_lorentzian
    (targetEnergy probeEnergy broadening : ℝ) (hb : broadening ≠ 0) :
    scalarSpectralDifferenceCoefficient targetEnergy probeEnergy broadening =
      (-2 * Complex.I) *
        (Lorentzian.spectralKernel
          (probeEnergy - targetEnergy) broadening : ℂ) := by
  rw [scalarSpectralDifferenceCoefficient,
    scalarResolventCoefficient_spectralParameter _ _ _ _ hb,
    scalarResolventCoefficient_spectralParameter _ _ _ _ hb,
    spectralParameter_retarded_ofRegulator, spectralParameter_advanced_ofRegulator]
  simpa only [spectralParameterOfRegulator, Complex.ofReal_neg, neg_mul, sub_eq_add_neg] using
    Lorentzian.inv_add_I_sub_inv_sub_I_eq_spectralKernel
      (probeEnergy - targetEnergy) broadening hb

/-- If `|offset| ≤ radius`, a real shifted gap stays at least `|gap| - radius` away from zero. -/
theorem abs_gap_sub_radius_le_abs_gap_add_offset
    (gap offset radius : ℝ) (hoffset : |offset| ≤ radius) :
    |gap| - radius ≤ |gap + offset| := by
  apply sub_le_iff_le_add.mpr
  have h := abs_sub (gap + offset) offset
  rw [add_sub_cancel_right] at h
  exact h.trans (add_le_add le_rfl hoffset)

/-- Regular opposite-source interband current factor in target-centered coordinates. -/
noncomputable def interbandPoleRegularFactor
    (gap : ℝ) (forward reverse : ℂ) (offsetBroadening : ℝ × ℝ) : ℂ :=
  let r := scalarResolventCoefficient (spectralParameter .retarded (gap + offsetBroadening.1) offsetBroadening.2) 0
  let a := scalarResolventCoefficient (spectralParameter .advanced (gap + offsetBroadening.1) offsetBroadening.2) 0
  r ^ 2 * forward - a ^ 2 * reverse

private theorem spectralParameter_ne_zero_of_gap_or_width (side : SpectralSide) {x γ : ℝ}
    (h : x ≠ 0 ∨ γ ≠ 0) : spectralParameter side x γ ≠ 0 := by
  intro he
  rcases h with h | h
  · exact h (by simpa using congrArg Complex.re he)
  · exact side.regulator_ne_zero h (by simpa using congrArg Complex.im he)

/-- With real separation or nonzero width, both source resolvents are off their poles. -/
theorem interbandPoleRegularFactor_eq
    (gap offset width : ℝ) (forward reverse : ℂ) (h : gap + offset ≠ 0 ∨ width ≠ 0) :
    interbandPoleRegularFactor gap forward reverse (offset, width) =
      (spectralParameter .retarded (gap + offset) width)⁻¹ ^ 2 * forward -
      (spectralParameter .advanced (gap + offset) width)⁻¹ ^ 2 * reverse := by
  have hs (side : SpectralSide) := spectralParameter_ne_zero_of_gap_or_width side h
  have hne (side : SpectralSide) : spectralParameter side (gap + offset) width - (↑(0 : ℝ) : ℂ) ≠ 0 := by
    simpa only [Complex.ofReal_zero, sub_zero] using hs side
  simp only [interbandPoleRegularFactor, scalarResolventCoefficient_eq_inv _ _ (hne _),
    Complex.ofReal_zero, sub_zero]

/-- The source factor is regular off the actual pole, including at real-part
resonance when the regulator is nonzero. No boundary limit there is implied. -/
theorem continuousAt_interbandPoleRegularFactor
    (gap : ℝ) (forward reverse : ℂ) (p : ℝ × ℝ)
    (h : gap + p.1 ≠ 0 ∨ p.2 ≠ 0) :
    ContinuousAt (interbandPoleRegularFactor gap forward reverse) p := by
  have hside (side : SpectralSide) : ContinuousAt
      (fun q : ℝ × ℝ => scalarResolventCoefficient (spectralParameter side (gap + q.1) q.2) 0) p := by
    refine continuousAt_scalarResolventCoefficient (show Continuous (fun q : ℝ × ℝ => spectralParameter side (gap + q.1) q.2) by
      unfold spectralParameter spectralParameterOfRegulator SpectralSide.regulator
      fun_prop).continuousAt continuousAt_const ?_
    simpa only [Complex.ofReal_zero, sub_zero] using spectralParameter_ne_zero_of_gap_or_width side h
  exact (((hside .retarded).pow 2).mul continuousAt_const).sub
    (((hside .advanced).pow 2).mul continuousAt_const)

/-- A uniform lower bound on the absolute gap controls the regular factor throughout
the target window, for either sign of the width and arbitrary ordered current blocks. -/
theorem norm_interbandPoleRegularFactor_le
    {gap offset radius separation bound : ℝ} (width : ℝ) {forward reverse : ℂ}
    (hgap : separation ≤ |gap|) (hradius : radius < separation)
    (hoffset : |offset| ≤ radius) (hf : ‖forward‖ ≤ bound) (hr : ‖reverse‖ ≤ bound) :
    ‖interbandPoleRegularFactor gap forward reverse (offset, width)‖ ≤
      2 * (separation - radius)⁻¹ ^ 2 * bound := by
  have hsep : separation - radius ≤ |gap + offset| :=
    (sub_le_sub hgap (le_refl radius)).trans
      (abs_gap_sub_radius_le_abs_gap_add_offset gap offset radius hoffset)
  have hshift := abs_pos.mp ((sub_pos.mpr hradius).trans_le hsep)
  have _hne (side : SpectralSide) : spectralParameter side (gap + offset) width ≠ 0 :=
    spectralParameter_ne_zero_of_gap_or_width side (Or.inl hshift)
  rw [interbandPoleRegularFactor_eq _ _ _ _ _ (Or.inl hshift)]
  have hterm (side : SpectralSide) (z : ℂ) (hz : ‖z‖ ≤ bound) :
      ‖(spectralParameter side (gap + offset) width)⁻¹ ^ 2 * z‖ ≤
        (separation - radius)⁻¹ ^ 2 * bound := by
    rw [norm_mul, norm_pow]
    exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg _)
      (norm_inv_spectralParameter_le_inv side _ width _ (sub_pos.mpr hradius) hsep) 2)
      hz (norm_nonneg _) (sq_nonneg _)
  rw [mul_assoc, two_mul]
  exact (norm_sub_le _ _).trans (add_le_add (hterm .retarded forward hf)
    (hterm .advanced reverse hr))

/-- The ordered Bastin pair at target-centered energy
is the Lorentzian pole times the regular source factor. -/
theorem scalarBastinBandPairContribution_targetCentered
    (sourceEnergy targetEnergy offset broadening : ℝ) (forward reverse : ℂ) (hb : broadening ≠ 0) :
    scalarBastinBandPairContribution sourceEnergy targetEnergy
        (targetEnergy + offset) broadening forward reverse =
      (-2 * Complex.I) * (Lorentzian.spectralKernel offset broadening : ℂ) *
        interbandPoleRegularFactor (targetEnergy - sourceEnergy) forward reverse
          (offset, broadening) := by
  rw [interbandPoleRegularFactor_eq _ _ _ _ _ (Or.inr hb)]
  unfold scalarBastinBandPairContribution
  dsimp
  simp only [scalarSpectralDifferenceCoefficient_eq_lorentzian _ _ _ hb,
    scalarResolventCoefficient_spectralParameter _ _ _ _ hb,
    show targetEnergy + offset - targetEnergy = offset by ring,
    show targetEnergy + offset - sourceEnergy = targetEnergy - sourceEnergy + offset by ring]
  ring

/-- The regular factor is continuous along every nonreal horizontal line. -/
theorem continuous_interbandPoleRegularFactor_fixed_broadening (gap γ : ℝ) (forward reverse : ℂ) (hγ : γ ≠ 0) :
    Continuous (fun x => interbandPoleRegularFactor gap forward reverse (x, γ)) := by
  apply continuous_iff_continuousAt.mpr
  intro x
  exact (continuousAt_interbandPoleRegularFactor gap forward reverse (x, γ)
    (Or.inr hγ)).comp (f := fun t : ℝ => (t, γ)) (by fun_prop)

/-- A real continuous occupation times a fixed positive-width pair has a finite
integral on every compact energy window. -/
theorem intervalIntegrable_realWeighted_scalarBastinBandPairContribution
    (source target Γ a b : ℝ) (forward reverse : ℂ) (f : ℝ → ℝ)
    (hf : Continuous f) (hΓ : 0 < Γ) :
    IntervalIntegrable (fun E => (f E : ℂ) *
      scalarBastinBandPairContribution source target E Γ forward reverse)
      MeasureTheory.volume a b :=
  ((Complex.continuous_ofReal.comp hf).mul
    (continuous_scalarBastinBandPairContribution_energy source target Γ forward reverse
      hΓ.ne')).intervalIntegrable _ _

/-- The pointwise pair is continuous in energy for each width. At width zero the
two spectral coefficients coincide everywhere. This gives no distributional limit. -/
theorem continuous_scalarBastinBandPairContribution_fixed_width
    (source target Γ : ℝ) (forward reverse : ℂ) :
    Continuous (fun x => scalarBastinBandPairContribution source target x Γ forward reverse) := by
  by_cases hΓ : Γ = 0
  · subst Γ
    simp only [scalarBastinBandPairContribution, scalarSpectralDifferenceCoefficient,
      spectralParameter_retarded_ofRegulator, spectralParameter_advanced_ofRegulator,
      neg_zero, sub_self, mul_zero, zero_mul]
    exact continuous_const
  exact continuous_scalarBastinBandPairContribution_energy _ _ _ _ _ hΓ

/-- The shift to the target energy preserves integrability at every fixed width. -/
theorem intervalIntegrable_weighted_scalarBastinBandPairContribution_targetCentered
    (source target Γ a b : ℝ) (forward reverse : ℂ) (f : ℝ → ℂ)
    (hf : IntervalIntegrable f MeasureTheory.volume a b) :
    IntervalIntegrable (fun x => f x *
      scalarBastinBandPairContribution source target (target + x) Γ forward reverse)
      MeasureTheory.volume a b :=
  hf.mul_continuousOn ((continuous_scalarBastinBandPairContribution_fixed_width source target
    Γ forward reverse).comp ((continuous_const (y := target)).add continuous_id)).continuousOn

/-- For nonzero width, both the isolated Lorentzian and its opposite-source
factor are continuous, so an integrable weight suffices on any compact interval. -/
theorem intervalIntegrable_weighted_spectralKernel_mul_interbandPoleRegularFactor
    (gap width a b : ℝ) (forward reverse : ℂ) (weight : ℝ → ℂ) (hb : width ≠ 0)
    (hi : IntervalIntegrable weight MeasureTheory.volume a b) :
    IntervalIntegrable (fun offset => weight offset *
      ((Lorentzian.spectralKernel offset width : ℂ) *
        interbandPoleRegularFactor gap forward reverse (offset, width)))
      MeasureTheory.volume a b :=
  hi.mul_continuousOn
    ((Complex.continuous_ofReal.comp (Lorentzian.continuous_spectralKernel_fixed_broadening _ hb)).mul
      (continuous_interbandPoleRegularFactor_fixed_broadening gap _ forward reverse hb)).continuousOn

/-- Integrable scalar weights preserve the exact finite-window Bastin pole factorization. -/
theorem integral_weighted_scalarBastinBandPairContribution_targetCentered
    (sourceEnergy targetEnergy radius broadening : ℝ) (forward reverse : ℂ)
    (weight : ℝ → ℂ) (hb : broadening ≠ 0)
    (hi : IntervalIntegrable weight MeasureTheory.volume (-radius) radius) :
    (∫ offset in -radius..radius, weight offset *
      scalarBastinBandPairContribution sourceEnergy targetEnergy
        (targetEnergy + offset) broadening forward reverse) =
      (-2 * Complex.I) * (∫ offset in -radius..radius, weight offset *
        ((Lorentzian.spectralKernel offset broadening : ℂ) *
          interbandPoleRegularFactor (targetEnergy - sourceEnergy) forward reverse
            (offset, broadening))) := by
  have _hl := intervalIntegrable_weighted_scalarBastinBandPairContribution_targetCentered
    sourceEnergy targetEnergy broadening _ _ forward reverse weight hi
  have _hr := intervalIntegrable_weighted_spectralKernel_mul_interbandPoleRegularFactor
    (targetEnergy - sourceEnergy) broadening _ _ forward reverse weight hb hi
  rw [← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro offset _
  dsimp only
  rw [scalarBastinBandPairContribution_targetCentered _ _ _ _ _ _ hb]
  ring

/-- Any integrable weight of norm at most one preserves the uniform Bastin pole integral bound. -/
theorem norm_integral_weighted_scalarBastinBandPairContribution_targetCentered_le
    (sourceEnergy targetEnergy radius broadening C : ℝ) (forward reverse : ℂ)
    (weight : ℝ → ℂ) (hradius : 0 ≤ radius) (hbroadening : 0 < broadening) (hC : 0 ≤ C)
    (hi : IntervalIntegrable weight MeasureTheory.volume (-radius) radius)
    (hweight : ∀ offset ∈ Set.Ioc (-radius) radius, ‖weight offset‖ ≤ 1)
    (hfactor : ∀ offset ∈ Set.Ioc (-radius) radius,
      ‖interbandPoleRegularFactor (targetEnergy - sourceEnergy) forward reverse
        (offset, broadening)‖ ≤ C) :
    ‖∫ offset in -radius..radius, weight offset *
      scalarBastinBandPairContribution sourceEnergy targetEnergy
        (targetEnergy + offset) broadening forward reverse‖ ≤ 2 * (C * Real.pi) := by
  have hright := intervalIntegrable_weighted_spectralKernel_mul_interbandPoleRegularFactor
    (targetEnergy - sourceEnergy) broadening _ _ forward reverse weight hbroadening.ne' hi
  rw [integral_weighted_scalarBastinBandPairContribution_targetCentered _ _ _ _ _ _ _ hbroadening.ne' hi]
  have htwo : ‖(-2 * Complex.I : ℂ)‖ = 2 := by norm_num
  rw [← htwo]
  apply Lorentzian.norm_const_mul_integral_le_mul_pi_of_spectralKernel_bound
    _ _ radius broadening C hradius hbroadening.ne' hC
    hright
  intro offset hoffset
  rw [norm_mul]
  refine le_trans (mul_le_mul_of_nonneg_right (hweight offset hoffset) (norm_nonneg _)) ?_
  rw [one_mul]
  exact Lorentzian.norm_spectralKernel_mul_le offset broadening C _ hbroadening.le
    (hfactor offset hoffset)

/-- At the target pole the regular factor is the inverse-gap-squared antisymmetric current block. -/
theorem interbandPoleRegularFactor_zero
    (gap : ℝ) (forward reverse : ℂ) (_hg : gap ≠ 0) :
    interbandPoleRegularFactor gap forward reverse (0, 0) =
      (forward - reverse) / ((gap ^ 2 : ℝ) : ℂ) := by
  have _hne (side : SpectralSide) : spectralParameter side (gap + 0) 0 ≠ 0 :=
    spectralParameter_ne_zero_of_gap_or_width side (Or.inl (by simpa using _hg))
  rw [interbandPoleRegularFactor_eq _ _ _ _ _ (Or.inl (by simpa using _hg))]
  have hz (side : SpectralSide) : spectralParameter side (gap + 0) 0 = (gap : ℂ) := by
    cases side <;> simp [spectralParameter, spectralParameterOfRegulator, SpectralSide.regulator]
  rw [hz, hz]
  simp [div_eq_mul_inv, sub_mul, mul_comm]

/-- Real part of the ordered pole coefficient for a real target weight, from the Bastin
ordering in [Bonbien–Manchon, Eq. (5)](https://arxiv.org/pdf/2005.04678#page=2).
This algebraic evaluation does not assert a coalescing-pole limit. -/
theorem interbandPoleLimit_re (gap : ℝ) (forward reverse : ℂ) (occupation : ℝ) (hg : gap ≠ 0) :
    (((-2 * Complex.I) * (Real.pi • ((occupation : ℂ) *
      interbandPoleRegularFactor gap forward reverse (0, 0)))).re) =
      2 * Real.pi * ((forward - reverse).im / gap ^ 2) * occupation := by
  have him : (interbandPoleRegularFactor gap forward reverse (0, 0)).im =
      (forward - reverse).im / gap ^ 2 := by
    rw [interbandPoleRegularFactor_zero _ _ _ hg, Complex.div_ofReal_im]
  simp [Complex.mul_re, Complex.mul_im, him]
  ring

/-- A target-centered window of radius smaller than the gap avoids the source pole,
even at zero broadening. -/
private theorem continuousOn_interbandPoleRegularFactor
    (gap : ℝ) (forward reverse : ℂ) {radius etaMax : ℝ} (hradius : radius < |gap|) :
    ContinuousOn (interbandPoleRegularFactor gap forward reverse)
      (Set.Icc (-radius) radius ×ˢ Set.Icc 0 etaMax) := by
  intro p hp
  apply (continuousAt_interbandPoleRegularFactor gap forward reverse p ?_).continuousWithinAt
  left
  exact abs_pos.mp ((sub_pos.mpr hradius).trans_le
    (abs_gap_sub_radius_le_abs_gap_add_offset gap p.1 radius (abs_le.mpr hp.1)))

/-- A continuous complex weight on a fixed, target-centered window multiplies the ordered
Bastin pole limit by its value at the target. This treats only the pair whose source energy
lies outside the integration window. See [Bonbien–Manchon, Eq. (5)](https://arxiv.org/pdf/2005.04678#page=2)
for the ordered occupation-weighted kernel. The hypotheses concern the finite window only;
no differentiability of the weight or uniform momentum limit is assumed. -/
theorem tendsto_integral_weighted_scalarBastinBandPairContribution_targetCentered
    (sourceEnergy targetEnergy radius : ℝ) (forward reverse : ℂ) (weight : ℝ → ℂ)
    (hradiusPos : 0 < radius) (hradius : radius < |targetEnergy - sourceEnergy|)
    (hweight : ContinuousOn weight (Set.Icc (-radius) radius)) :
    Tendsto
      (fun broadening : ℝ =>
        ∫ offset in -radius..radius, weight offset *
          scalarBastinBandPairContribution sourceEnergy targetEnergy
            (targetEnergy + offset) broadening forward reverse)
      (nhdsWithin 0 (Set.Ioi 0))
      (nhds ((-2 * Complex.I) *
        (Real.pi • (weight 0 *
          interbandPoleRegularFactor (targetEnergy - sourceEnergy) forward reverse (0, 0))))) := by
  let factor := fun p : ℝ × ℝ => weight p.1 *
    interbandPoleRegularFactor (targetEnergy - sourceEnergy) forward reverse p
  have hw : ContinuousOn (fun p : ℝ × ℝ => weight p.1)
      (Set.Icc (-radius) radius ×ˢ Set.Icc (0 : ℝ) 1) := by
    refine hweight.comp continuous_fst.continuousOn ?_
    intro p hp
    exact hp.1
  have hfactor : ContinuousOn factor (Set.Icc (-radius) radius ×ˢ Set.Icc (0 : ℝ) 1) :=
    hw.mul (continuousOn_interbandPoleRegularFactor _ _ _ hradius)
  have hkernel := Lorentzian.eventually_intervalIntegrable_spectralKernel_mul factor radius hradiusPos
    ⟨1, zero_lt_one, hfactor⟩
  have hlimit := Lorentzian.tendsto_integral_spectralKernel_mul factor radius hradiusPos
    ⟨1, zero_lt_one, hfactor⟩
  have hc : Tendsto (fun _ : ℝ => (-2 * Complex.I : ℂ))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (-2 * Complex.I)) := tendsto_const_nhds
  have hi : IntervalIntegrable weight MeasureTheory.volume (-radius) radius := by
    apply ContinuousOn.intervalIntegrable
    rwa [Set.uIcc_of_le (by linarith : -radius ≤ radius)]
  apply (hc.mul hlimit).congr'
  filter_upwards [self_mem_nhdsWithin, hkernel] with γ hγ _hi
  change 0 < γ at hγ
  rw [integral_weighted_scalarBastinBandPairContribution_targetCentered _ _ _ _ _ _ _ hγ.ne' hi]
  simp only [factor, mul_left_comm (weight _)]

private theorem gap_ne_of_window {source target radius : ℝ} (hr : 0 < radius)
    (hg : radius < |target - source|) : target - source ≠ 0 :=
  abs_pos.mp (hr.trans hg)

/-- For a real occupation on the physical energy window, the real part of the
ordered target-pole integral selects the imaginary difference of the two current
blocks. The unit weight needs no separate reduction. This is the isolated pair in
[Bonbien–Manchon, Eq. (5)](https://arxiv.org/pdf/2005.04678#page=2), without
conductivity prefactors or the source-resonant term. -/
theorem tendsto_integral_weighted_scalarBastinBandPairContribution_targetCentered_re
    (source target radius : ℝ) (forward reverse : ℂ) (occupation : ℝ → ℝ)
    (hradiusPos : 0 < radius) (hradius : radius < |target - source|)
    (hoccupation : ContinuousOn occupation (Set.Icc (target - radius) (target + radius))) :
    Tendsto
      (fun broadening : ℝ =>
        (∫ offset in -radius..radius, (occupation (target + offset) : ℂ) *
          scalarBastinBandPairContribution source target (target + offset)
            broadening forward reverse).re)
      (nhdsWithin 0 (Set.Ioi 0))
      (nhds (2 * Real.pi * ((forward - reverse).im / (target - source) ^ 2) *
        occupation target)) := by
  let weight (offset : ℝ) : ℂ := (occupation (target + offset) : ℂ)
  have hweight : ContinuousOn weight (Set.Icc (-radius) radius) := by
    apply Complex.continuous_ofReal.comp_continuousOn
    refine hoccupation.comp (continuous_const.add continuous_id).continuousOn ?_
    intro offset hoffset
    exact ⟨by linarith [hoffset.1], by linarith [hoffset.2]⟩
  have hg : target - source ≠ 0 := gap_ne_of_window hradiusPos hradius
  simpa only [Function.comp_def, weight, add_zero, interbandPoleLimit_re _ _ _ _ hg] using
    Complex.continuous_re.continuousAt.tendsto.comp
      (tendsto_integral_weighted_scalarBastinBandPairContribution_targetCentered
        source target radius forward reverse weight hradiusPos hradius hweight)

end
end Transport
end QuantumTheory
