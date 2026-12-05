import LeanCondensedMatter.Transport.Resolvent.Spectral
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

No band type, Hamiltonian, current operator, Berry curvature, occupation, momentum variable, or
conductivity normalization appears here.
-/

namespace QuantumTheory
namespace Transport

noncomputable section

open Filter

/-- Retarded-minus-advanced scalar coefficient at a real target energy. -/
noncomputable def scalarSpectralDifferenceCoefficient
    (targetEnergy probeEnergy broadening : ℝ) : ℂ :=
  scalarResolventCoefficient
      (retardedSpectralParameter probeEnergy broadening) targetEnergy -
    scalarResolventCoefficient
      (advancedSpectralParameter probeEnergy broadening) targetEnergy

/-- Ordered finite-broadening Bastin pair for arbitrary source and target energies
and the two current-trace orderings. -/
noncomputable def scalarBastinBandPairContribution
    (sourceEnergy targetEnergy probeEnergy broadening : ℝ) (forward reverse : ℂ) : ℂ :=
  let r := scalarResolventCoefficient (retardedSpectralParameter probeEnergy broadening) sourceEnergy
  let a := scalarResolventCoefficient (advancedSpectralParameter probeEnergy broadening) sourceEnergy
  let d := scalarSpectralDifferenceCoefficient targetEnergy probeEnergy broadening
  r ^ 2 * d * forward - a ^ 2 * d * reverse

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
  simpa only [scalarSpectralDifferenceCoefficient, retardedSpectralParameter,
    advancedSpectralParameter, spectralParameter_retarded_ofRegulator,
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
  simpa only [scalarBastinBandPairContribution, retardedSpectralParameter,
    advancedSpectralParameter, spectralParameter_retarded_ofRegulator,
    spectralParameter_advanced_ofRegulator, mul_zero, zero_mul, sub_self] using
    (hterm .retarded forward).sub (hterm .advanced reverse)

/-- The scalar retarded-minus-advanced coefficient is exactly the Lorentzian spectral pole. -/
theorem scalarSpectralDifferenceCoefficient_eq_lorentzian
    (targetEnergy probeEnergy broadening : ℝ)
    (hbroadening : broadening ≠ 0) :
    scalarSpectralDifferenceCoefficient targetEnergy probeEnergy broadening =
      (-2 * Complex.I) *
        (Lorentzian.spectralKernel
          (probeEnergy - targetEnergy) broadening : ℂ) := by
  unfold scalarSpectralDifferenceCoefficient scalarResolventCoefficient
    retardedSpectralParameter advancedSpectralParameter
  rw [spectralParameter_retarded_ofRegulator, spectralParameter_advanced_ofRegulator]
  unfold spectralParameterOfRegulator
  simpa [sub_eq_add_neg, add_assoc, add_left_comm, add_comm] using
    Lorentzian.inv_add_I_sub_inv_sub_I_eq_spectralKernel
      (probeEnergy - targetEnergy) broadening hbroadening

/-- Source-band scalar resolvent in coordinates centered at the target-band pole. -/
noncomputable def targetCenteredSourceCoefficient
    (side : SpectralSide) (gap offset broadening : ℝ) : ℂ :=
  scalarResolventCoefficient
    (spectralParameter side offset broadening) (-gap)

/-- Target-centered source denominator in the explicit `gap + offset + iγ` form. -/
theorem targetCenteredSourceCoefficient_eq
    (side : SpectralSide) (gap offset broadening : ℝ) :
    targetCenteredSourceCoefficient side gap offset broadening =
      ((((gap + offset : ℝ) : ℂ) +
        ((side.regulator broadening : ℝ) : ℂ) * Complex.I))⁻¹ := by
  unfold targetCenteredSourceCoefficient scalarResolventCoefficient
    spectralParameter spectralParameterOfRegulator
  congr 1
  push_cast
  ring

/-- A positive lower bound for the real source denominator controls either spectral-side
resolvent, independently of broadening. -/
theorem norm_targetCenteredSourceCoefficient_le_inv
    (side : SpectralSide) (gap offset broadening margin : ℝ)
    (hmargin : 0 < margin) (hsep : margin ≤ |gap + offset|) :
    ‖targetCenteredSourceCoefficient side gap offset broadening‖ ≤ margin⁻¹ := by
  rw [targetCenteredSourceCoefficient_eq, norm_inv]
  have hden : margin ≤
      ‖((gap + offset : ℝ) : ℂ) + (side.regulator broadening : ℂ) * Complex.I‖ :=
    hsep.trans (by
      simpa using (Complex.abs_re_le_norm
        (((gap + offset : ℝ) : ℂ) + (side.regulator broadening : ℂ) * Complex.I)))
  exact (inv_le_inv₀ (hmargin.trans_le hden) hmargin).2 hden

/-- Shifting the energy origin to the target pole leaves only the target-source gap. -/
theorem scalarResolventCoefficient_targetCentered
    (side : SpectralSide) (sourceEnergy targetEnergy offset broadening : ℝ) :
    scalarResolventCoefficient
        (spectralParameter side (targetEnergy + offset) broadening) sourceEnergy =
      targetCenteredSourceCoefficient side (targetEnergy - sourceEnergy) offset broadening := by
  unfold targetCenteredSourceCoefficient scalarResolventCoefficient
    spectralParameter spectralParameterOfRegulator
  congr 1
  push_cast
  ring

/-- If `|offset| ≤ radius`, a real shifted gap stays at least `|gap| - radius` away from zero. -/
theorem abs_gap_sub_radius_le_abs_gap_add_offset
    (gap offset radius : ℝ) (hoffset : |offset| ≤ radius) :
    |gap| - radius ≤ |gap + offset| := by
  have htri : |gap| ≤ |gap + offset| + |offset| := by
    calc
      |gap| = |(gap + offset) + (-offset)| := by
        congr 1
        ring
      _ ≤ |gap + offset| + |-offset| := abs_add_le _ _
      _ = |gap + offset| + |offset| := by rw [abs_neg]
  linarith

/-- Regular opposite-source interband current factor in target-centered coordinates. -/
noncomputable def interbandPoleRegularFactor
    (gap : ℝ) (forward reverse : ℂ) (offsetBroadening : ℝ × ℝ) : ℂ :=
  let r := targetCenteredSourceCoefficient
    .retarded gap offsetBroadening.1 offsetBroadening.2
  let a := targetCenteredSourceCoefficient
    .advanced gap offsetBroadening.1 offsetBroadening.2
  r ^ 2 * forward - a ^ 2 * reverse

/-- At nonzero broadening the ordered Bastin pair at target-centered energy
is the Lorentzian pole times the regular source factor. -/
theorem scalarBastinBandPairContribution_targetCentered
    (sourceEnergy targetEnergy offset broadening : ℝ) (forward reverse : ℂ)
    (hbroadening : broadening ≠ 0) :
    scalarBastinBandPairContribution sourceEnergy targetEnergy
        (targetEnergy + offset) broadening forward reverse =
      (-2 * Complex.I) * (Lorentzian.spectralKernel offset broadening : ℂ) *
        interbandPoleRegularFactor (targetEnergy - sourceEnergy) forward reverse
          (offset, broadening) := by
  unfold scalarBastinBandPairContribution interbandPoleRegularFactor
  dsimp
  rw [scalarSpectralDifferenceCoefficient_eq_lorentzian
    targetEnergy (targetEnergy + offset) broadening hbroadening]
  simp only [retardedSpectralParameter, advancedSpectralParameter]
  rw [scalarResolventCoefficient_targetCentered .retarded,
    scalarResolventCoefficient_targetCentered .advanced]
  rw [show targetEnergy + offset - targetEnergy = offset by ring]
  ring

/-- Arbitrary scalar weighting preserves the exact finite-window Bastin pole factorization. -/
theorem integral_weighted_scalarBastinBandPairContribution_targetCentered
    (sourceEnergy targetEnergy radius broadening : ℝ) (forward reverse : ℂ)
    (weight : ℝ → ℂ) (hbroadening : broadening ≠ 0) :
    (∫ offset in -radius..radius, weight offset *
      scalarBastinBandPairContribution sourceEnergy targetEnergy
        (targetEnergy + offset) broadening forward reverse) =
      (-2 * Complex.I) * (∫ offset in -radius..radius, weight offset *
        ((Lorentzian.spectralKernel offset broadening : ℂ) *
          interbandPoleRegularFactor (targetEnergy - sourceEnergy) forward reverse
            (offset, broadening))) := by
  rw [← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro offset _
  dsimp only
  rw [scalarBastinBandPairContribution_targetCentered _ _ _ _ _ _ hbroadening]
  ring

/-- Any weight of norm at most one preserves the uniform Bastin pole integral bound. -/
theorem norm_integral_weighted_scalarBastinBandPairContribution_targetCentered_le
    (sourceEnergy targetEnergy radius broadening C : ℝ) (forward reverse : ℂ)
    (weight : ℝ → ℂ) (hradius : 0 ≤ radius) (hbroadening : 0 < broadening) (hC : 0 ≤ C)
    (hweight : ∀ offset ∈ Set.Ioc (-radius) radius, ‖weight offset‖ ≤ 1)
    (hfactor : ∀ offset ∈ Set.Ioc (-radius) radius,
      ‖interbandPoleRegularFactor (targetEnergy - sourceEnergy) forward reverse
        (offset, broadening)‖ ≤ C) :
    ‖∫ offset in -radius..radius, weight offset *
      scalarBastinBandPairContribution sourceEnergy targetEnergy
        (targetEnergy + offset) broadening forward reverse‖ ≤ 2 * (C * Real.pi) := by
  rw [integral_weighted_scalarBastinBandPairContribution_targetCentered
    _ _ _ _ _ _ _ hbroadening.ne']
  have htwo : ‖(-2 * Complex.I : ℂ)‖ = 2 := by norm_num
  rw [← htwo]
  apply Lorentzian.norm_const_mul_integral_le_mul_pi_of_spectralKernel_bound
    _ _ radius broadening C hradius hbroadening.ne' hC
  intro offset hoffset
  rw [norm_mul]
  refine le_trans (mul_le_mul_of_nonneg_right (hweight offset hoffset) (norm_nonneg _)) ?_
  rw [one_mul]
  exact Lorentzian.norm_spectralKernel_mul_le offset broadening C _ hbroadening.le
    (hfactor offset hoffset)

/-- At the target pole the regular factor is the inverse-gap-squared antisymmetric current block. -/
theorem interbandPoleRegularFactor_zero
    (gap : ℝ) (forward reverse : ℂ) :
    interbandPoleRegularFactor gap forward reverse (0, 0) =
      ((((gap : ℂ)⁻¹) ^ 2) * (forward - reverse)) := by
  unfold interbandPoleRegularFactor targetCenteredSourceCoefficient
    scalarResolventCoefficient spectralParameter spectralParameterOfRegulator
  simp [SpectralSide.regulator, mul_sub]

/-- The imaginary part at the pole is the antisymmetric current weight divided by the squared gap. -/
theorem interbandPoleRegularFactor_zero_im
    (gap : ℝ) (forward reverse : ℂ) :
    (interbandPoleRegularFactor gap forward reverse (0, 0)).im =
      (forward - reverse).im / gap ^ 2 := by
  rw [interbandPoleRegularFactor_zero, mul_comm, inv_pow, ← div_eq_mul_inv,
    ← Complex.ofReal_pow, Complex.div_ofReal_im]

/-- The regular interband factor is jointly continuous wherever the shifted real source denominator
does not vanish. -/
theorem continuousAt_interbandPoleRegularFactor_of_gap_add_offset_ne_zero
    (gap : ℝ) (forward reverse : ℂ) (p : ℝ × ℝ)
    (hshift : gap + p.1 ≠ 0) :
    ContinuousAt (interbandPoleRegularFactor gap forward reverse) p := by
  have hside : ∀ side : SpectralSide, ContinuousAt
      (fun q : ℝ × ℝ =>
        targetCenteredSourceCoefficient side gap q.1 q.2) p := by
    intro side
    have hparameter : ContinuousAt
        (fun q : ℝ × ℝ => spectralParameter side q.1 q.2) p := by
      unfold spectralParameter spectralParameterOfRegulator SpectralSide.regulator
      fun_prop
    have hden :
        spectralParameter side p.1 p.2 - ((-gap : ℝ) : ℂ) ≠ 0 := by
      intro hzero
      have hre : gap + p.1 = 0 := by
        simpa [spectralParameter, spectralParameterOfRegulator, add_comm] using
          congrArg Complex.re hzero
      exact hshift hre
    change ContinuousAt
      (fun q : ℝ × ℝ =>
        (spectralParameter side q.1 q.2 - ((-gap : ℝ) : ℂ))⁻¹) p
    exact (hparameter.sub continuousAt_const).inv₀ hden
  have hret := hside .retarded
  have hadv := hside .advanced
  have hforward := (hret.pow 2).mul
    (continuousAt_const : ContinuousAt (fun _ : ℝ × ℝ => forward) p)
  have hreverse := (hadv.pow 2).mul
    (continuousAt_const : ContinuousAt (fun _ : ℝ × ℝ => reverse) p)
  unfold interbandPoleRegularFactor
  dsimp
  exact hforward.sub hreverse

/-- Lorentzian-weighted fixed-window integral of the regular interband factor. -/
noncomputable def interbandPoleRegularFactorIntegral
    (gap : ℝ) (forward reverse : ℂ) (radius broadening : ℝ) : ℂ :=
  ∫ offset in -radius..radius,
    (Lorentzian.spectralKernel offset broadening : ℂ) *
      interbandPoleRegularFactor gap forward reverse (offset, broadening)

/-- On a positive fixed window narrower than `|gap|`, the regular interband factor is extracted at
the target pole by the Lorentzian approximate identity. -/
theorem tendsto_interbandPoleRegularFactorIntegral
    (gap : ℝ) (forward reverse : ℂ) (radius : ℝ)
    (hradiusPos : 0 < radius)
    (hradius : radius < |gap|) :
    Tendsto
      (fun broadening : ℝ =>
        interbandPoleRegularFactorIntegral
          gap forward reverse radius broadening)
      (nhdsWithin 0 (Set.Ioi 0))
      (nhds
        (Real.pi • interbandPoleRegularFactor gap forward reverse (0, 0))) := by
  let factor : ℝ × ℝ → ℂ := interbandPoleRegularFactor gap forward reverse
  have hrectangle : ∃ etaMax : ℝ, 0 < etaMax ∧
      ContinuousOn factor
        (Set.Icc (-radius) radius ×ˢ Set.Icc (0 : ℝ) etaMax) := by
    refine ⟨1, by norm_num, ?_⟩
    intro p hp
    have hshift : gap + p.1 ≠ 0 := by
      have hbound := abs_gap_sub_radius_le_abs_gap_add_offset
        gap p.1 radius (abs_le.mpr hp.1)
      exact abs_pos.mp (lt_of_lt_of_le (sub_pos.mpr hradius) hbound)
    exact
      (continuousAt_interbandPoleRegularFactor_of_gap_add_offset_ne_zero
        gap forward reverse p hshift).continuousWithinAt
  have hgeneric := Lorentzian.tendsto_integral_spectralKernel_mul
    factor radius hradiusPos hrectangle
  simpa [factor, interbandPoleRegularFactorIntegral] using hgeneric

/-- Canonical isolated interband Bastin pole integral after exact factorization of the target-band
retarded-minus-advanced coefficient. -/
noncomputable def interbandBastinPoleIntegral
    (gap : ℝ) (forward reverse : ℂ) (radius broadening : ℝ) : ℂ :=
  (-2 * Complex.I) *
    interbandPoleRegularFactorIntegral gap forward reverse radius broadening

/-- The isolated interband Bastin pole converges to `-2 i π` times its regular target-pole factor. -/
theorem tendsto_interbandBastinPoleIntegral
    (gap : ℝ) (forward reverse : ℂ) (radius : ℝ)
    (hradiusPos : 0 < radius)
    (hradius : radius < |gap|) :
    Tendsto
      (fun broadening : ℝ =>
        interbandBastinPoleIntegral gap forward reverse radius broadening)
      (nhdsWithin 0 (Set.Ioi 0))
      (nhds
        ((-2 * Complex.I) *
          (Real.pi • interbandPoleRegularFactor gap forward reverse (0, 0)))) := by
  have hpole :=
    tendsto_interbandPoleRegularFactorIntegral
      gap forward reverse radius hradiusPos hradius
  exact (tendsto_const_nhds.mul hpole)

/-- The real part of the isolated Bastin pole limit is `2π` times the imaginary part of the
regular target-pole factor. -/
theorem tendsto_interbandBastinPoleIntegral_re
    (gap : ℝ) (forward reverse : ℂ) (radius : ℝ)
    (hradiusPos : 0 < radius)
    (hradius : radius < |gap|) :
    Tendsto
      (fun broadening : ℝ =>
        (interbandBastinPoleIntegral gap forward reverse radius broadening).re)
      (nhdsWithin 0 (Set.Ioi 0))
      (nhds
        (2 * Real.pi *
          (interbandPoleRegularFactor gap forward reverse (0, 0)).im)) := by
  have h :=
    Complex.continuous_re.continuousAt.tendsto.comp
      (tendsto_interbandBastinPoleIntegral
        gap forward reverse radius hradiusPos hradius)
  have hlimit :
      (((-2 * Complex.I) *
        (Real.pi • interbandPoleRegularFactor gap forward reverse (0, 0))).re) =
        2 * Real.pi *
          (interbandPoleRegularFactor gap forward reverse (0, 0)).im := by
    rw [Complex.mul_re]
    simp
    ring
  rw [hlimit] at h
  exact h

/-- Transport a universal isolated-pole real-part limit to any pair representation that
agrees with it at positive broadening, after identifying the regular imaginary weight. -/
theorem tendsto_interbandBastinPoleIntegral_re_of_eq_on_pos
    (gap : ℝ) (forward reverse : ℂ) (radius weight : ℝ) (pair : ℝ → ℂ)
    (hradiusPos : 0 < radius) (hradius : radius < |gap|)
    (hpair : ∀ broadening : ℝ, 0 < broadening →
      pair broadening =
        interbandBastinPoleIntegral gap forward reverse radius broadening)
    (hIm : (interbandPoleRegularFactor gap forward reverse (0, 0)).im = -weight) :
    Tendsto
      (fun broadening : ℝ => (pair broadening).re)
      (nhdsWithin 0 (Set.Ioi 0))
      (nhds (-2 * Real.pi * weight)) := by
  have hgeneric :=
    tendsto_interbandBastinPoleIntegral_re gap forward reverse radius hradiusPos hradius
  rw [hIm] at hgeneric
  have hlimit : 2 * Real.pi * -weight = -2 * Real.pi * weight := by ring
  rw [hlimit] at hgeneric
  refine hgeneric.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with broadening hbroadening
  exact congrArg Complex.re (hpair broadening hbroadening).symm

end
end Transport
end QuantumTheory
