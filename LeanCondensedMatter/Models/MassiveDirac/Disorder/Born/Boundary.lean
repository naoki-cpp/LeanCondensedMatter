import LeanCondensedMatter.Models.MassiveDirac.TransportDomain
import LeanCondensedMatter.Models.MassiveDirac.Disorder.Born.Denominator

set_option linter.style.header false

/-!
# Complex positive-broadening boundary values for continuum Born transport

This module owns the finite-cutoff metallic `η → 0⁺` boundary values of the continuum Born radial
integrals. The common denominator boundary is packaged as a complex number with its finite real part
and side-indexed imaginary part kept together; the two surviving Born self-energy channels then
inherit one indexed complex boundary theorem before physical damping consumers project concrete
channels to their imaginary parts.

The complex denominator boundary limit is the canonical convergence API; its real and imaginary
coordinates are exposed through projection lemmas on the boundary value itself. No ultraviolet
removal, renormalization prescription, simultaneous limit, or exact disorder-average claim is
introduced here.
-/

namespace QuantumTheory.Models.MassiveDirac

noncomputable section

open Filter
open QuantumTheory.Transport

private theorem pauliGreenDenominator_zero_radial_re_pos
    (side : SpectralSide) (v m probeEnergy : ℝ) (hmetal : |m| < probeEnergy) :
    0 < (pauliGreenDenominator side v m 0 0 probeEnergy 0).re := by
  rw [pauliGreenDenominator_radial_re, ← sq_abs m]
  nlinarith [abs_nonneg m]

private theorem tendsto_pauliGreenDenominator_radial_broadening_zero
    (side : SpectralSide) (v m probeEnergy p : ℝ) :
    Tendsto
      (fun broadening : ℝ => pauliGreenDenominator side v m p 0 probeEnergy broadening)
      (nhdsWithin 0 (Set.Ioi 0))
      (nhds (pauliGreenDenominator side v m p 0 probeEnergy 0)) := by
  have hcontinuous :
      ContinuousAt
        (fun broadening : ℝ => pauliGreenDenominator side v m p 0 probeEnergy broadening) 0 := by
    unfold pauliGreenDenominator pauliGreenDenominatorOfRegulator energySq
      spectralParameterOfRegulator SpectralSide.regulator
    fun_prop
  exact hcontinuous.tendsto.mono_left inf_le_left

private theorem tendsto_arg_pauliGreenDenominator_zero_radial_broadening_zero
    (side : SpectralSide) (v m probeEnergy : ℝ)
    (hmetal : |m| < probeEnergy) :
    Tendsto
      (fun broadening : ℝ =>
        (pauliGreenDenominator side v m 0 0 probeEnergy broadening).arg)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
  have hre := pauliGreenDenominator_zero_radial_re_pos side v m probeEnergy hmetal
  have him : (pauliGreenDenominator side v m 0 0 probeEnergy 0).im = 0 := by
    simp [pauliGreenDenominator_radial_im]
  have hslit : pauliGreenDenominator side v m 0 0 probeEnergy 0 ∈ Complex.slitPlane := by
    rw [Complex.mem_slitPlane_iff]
    exact Or.inl hre
  have harg :=
    (Complex.continuousAt_arg hslit).tendsto.comp
      (tendsto_pauliGreenDenominator_radial_broadening_zero side v m probeEnergy 0)
  have hargZero : (pauliGreenDenominator side v m 0 0 probeEnergy 0).arg = 0 := by
    rw [Complex.arg_eq_zero_iff]
    exact ⟨hre.le, him⟩
  rw [hargZero] at harg
  exact harg

private theorem tendsto_arg_pauliGreenDenominator_cutoff_broadening_zero
    (side : SpectralSide) (v m probeEnergy pMax : ℝ)
    (hprobe : 0 < probeEnergy)
    (hcutoff : probeEnergy ^ 2 - m ^ 2 < v ^ 2 * pMax ^ 2) :
    Tendsto
      (fun broadening : ℝ =>
        (pauliGreenDenominator side v m pMax 0 probeEnergy broadening).arg)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (side.sign * Real.pi)) := by
  have hre : (pauliGreenDenominator side v m pMax 0 probeEnergy 0).re < 0 := by
    rw [pauliGreenDenominator_radial_re]
    nlinarith
  have him : (pauliGreenDenominator side v m pMax 0 probeEnergy 0).im = 0 := by
    simp [pauliGreenDenominator_radial_im]
  have hden := tendsto_pauliGreenDenominator_radial_broadening_zero
    side v m probeEnergy pMax
  cases side with
  | retarded =>
      have hwithin :
          Tendsto
            (fun broadening : ℝ =>
              pauliGreenDenominator .retarded v m pMax 0 probeEnergy broadening)
            (nhdsWithin 0 (Set.Ioi 0))
            (nhdsWithin
              (pauliGreenDenominator .retarded v m pMax 0 probeEnergy 0)
              {z : ℂ | 0 ≤ z.im}) := by
        rw [tendsto_nhdsWithin_iff]
        refine ⟨hden, ?_⟩
        filter_upwards [self_mem_nhdsWithin] with broadening hbroadening
        rw [pauliGreenDenominator_radial_im]
        simp only [SpectralSide.sign_retarded]
        nlinarith [mul_pos hprobe hbroadening]
      have harg :=
        (Complex.tendsto_arg_nhdsWithin_im_nonneg_of_re_neg_of_im_zero hre him).comp hwithin
      simpa [Function.comp_def, SpectralSide.sign] using harg
  | advanced =>
      have hwithin :
          Tendsto
            (fun broadening : ℝ =>
              pauliGreenDenominator .advanced v m pMax 0 probeEnergy broadening)
            (nhdsWithin 0 (Set.Ioi 0))
            (nhdsWithin
              (pauliGreenDenominator .advanced v m pMax 0 probeEnergy 0)
              {z : ℂ | z.im < 0}) := by
        rw [tendsto_nhdsWithin_iff]
        refine ⟨hden, ?_⟩
        filter_upwards [self_mem_nhdsWithin] with broadening hbroadening
        rw [pauliGreenDenominator_radial_im]
        simp only [SpectralSide.sign_advanced]
        nlinarith [mul_pos hprobe hbroadening]
      have harg :=
        (Complex.tendsto_arg_nhdsWithin_im_neg_of_re_neg_of_im_zero hre him).comp hwithin
      simpa [Function.comp_def, SpectralSide.sign] using harg

/-- At fixed finite cutoff beyond the on-shell circle, `Im J_s → -sπ/(2v²)` as `η → 0⁺`. -/
theorem tendsto_finiteCutoffContinuumBornDenominatorIntegral_im_broadening_zero
    (side : SpectralSide) (v m probeEnergy pMax : ℝ)
    (hmetal : |m| < probeEnergy)
    (hcutoff : probeEnergy ^ 2 - m ^ 2 < v ^ 2 * pMax ^ 2) :
    have hvelocity : v ≠ 0 := velocity_ne_zero_of_cutoff hmetal hcutoff
    Tendsto
      (fun broadening : ℝ =>
        (finiteCutoffContinuumBornDenominatorIntegral
          side v m probeEnergy broadening pMax).im)
      (nhdsWithin 0 (Set.Ioi 0))
      (nhds (-(((2 : ℝ) * v ^ 2)⁻¹) * (side.sign * Real.pi))) := by
  intro hvelocity
  have hprobe : 0 < probeEnergy := lt_of_le_of_lt (abs_nonneg m) hmetal
  have hprobeEnergy : probeEnergy ≠ 0 := ne_of_gt hprobe
  have hargCutoff := tendsto_arg_pauliGreenDenominator_cutoff_broadening_zero
    side v m probeEnergy pMax hprobe hcutoff
  have hargZero := tendsto_arg_pauliGreenDenominator_zero_radial_broadening_zero
    side v m probeEnergy hmetal
  have hdiff :
      Tendsto
        (fun broadening : ℝ =>
          (pauliGreenDenominator side v m pMax 0 probeEnergy broadening).arg -
            (pauliGreenDenominator side v m 0 0 probeEnergy broadening).arg)
        (nhdsWithin 0 (Set.Ioi 0)) (nhds (side.sign * Real.pi)) := by
    simpa using hargCutoff.sub hargZero
  refine (hdiff.const_mul (-(((2 : ℝ) * v ^ 2)⁻¹))).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with broadening hbroadening
  have hbroadening_ne : broadening ≠ 0 := ne_of_gt hbroadening
  exact (finiteCutoffContinuumBornDenominatorIntegral_im_eq
    side v m probeEnergy broadening pMax hvelocity hprobeEnergy hbroadening_ne).symm

private theorem cutoff_norm_pos (side : SpectralSide) (v m probeEnergy pMax : ℝ)
    (hcutoff : probeEnergy ^ 2 - m ^ 2 < v ^ 2 * pMax ^ 2) :
    0 < ‖pauliGreenDenominator side v m pMax 0 probeEnergy 0‖ := by
  apply norm_pos_iff.mpr
  intro h
  have hc := pauliGreenDenominator_radial_re side v m probeEnergy 0 pMax
  rw [h, Complex.zero_re] at hc
  nlinarith

private theorem origin_norm_pos (side : SpectralSide) (v m probeEnergy : ℝ)
    (hmetal : |m| < probeEnergy) :
    0 < ‖pauliGreenDenominator side v m 0 0 probeEnergy 0‖ := by
  apply norm_pos_iff.mpr
  intro h
  have hc := pauliGreenDenominator_zero_radial_re_pos side v m probeEnergy hmetal
  simp [h] at hc

private def bornBoundaryRealPart (v m probeEnergy pMax : ℝ)
    (hmetal : |m| < probeEnergy)
    (hcutoff : probeEnergy ^ 2 - m ^ 2 < v ^ 2 * pMax ^ 2) : ℝ :=
  have _hv : v ≠ 0 := velocity_ne_zero_of_cutoff hmetal hcutoff
  have _hp := cutoff_norm_pos .retarded v m probeEnergy pMax hcutoff
  have _h0 := origin_norm_pos .retarded v m probeEnergy hmetal
  (-(((2 : ℝ) * v ^ 2)⁻¹)) *
    (Real.log ‖pauliGreenDenominator .retarded v m pMax 0 probeEnergy 0‖ -
      Real.log ‖pauliGreenDenominator .retarded v m 0 0 probeEnergy 0‖)

/-- Complex finite-cutoff metallic boundary value of the common Born denominator integral.
The sign of the imaginary jump records the side of approach. The function is extended by
zero outside the metallic regime with the on-shell circle strictly inside the cutoff.
Only the metallic branch represents a boundary limit. -/
noncomputable def finiteCutoffContinuumBornDenominatorIntegralBoundaryValue
    (side : SpectralSide) (v m probeEnergy pMax : ℝ) : ℂ :=
  if h : |m| < probeEnergy ∧ probeEnergy ^ 2 - m ^ 2 < v ^ 2 * pMax ^ 2 then
    have _hv := velocity_ne_zero_of_cutoff h.1 h.2
    ⟨bornBoundaryRealPart v m probeEnergy pMax h.1 h.2,
      -(((2 : ℝ) * v ^ 2)⁻¹) * (side.sign * Real.pi)⟩
  else 0

theorem finiteCutoffContinuumBornDenominatorIntegralBoundaryValue_re
    (side : SpectralSide) (v m probeEnergy pMax : ℝ)
    (hmetal : |m| < probeEnergy)
    (hcutoff : probeEnergy ^ 2 - m ^ 2 < v ^ 2 * pMax ^ 2) :
    have hvelocity : v ≠ 0 := velocity_ne_zero_of_cutoff hmetal hcutoff
    have _hp := cutoff_norm_pos side v m probeEnergy pMax hcutoff
    have _h0 := origin_norm_pos side v m probeEnergy hmetal
    (finiteCutoffContinuumBornDenominatorIntegralBoundaryValue
      side v m probeEnergy pMax).re =
      -(((2 : ℝ) * v ^ 2)⁻¹) *
        (Real.log ‖pauliGreenDenominator side v m pMax 0 probeEnergy 0‖ -
          Real.log ‖pauliGreenDenominator side v m 0 0 probeEnergy 0‖) := by
  intro hvelocity
  intro hp h0
  have _hp := cutoff_norm_pos .retarded v m probeEnergy pMax hcutoff
  have _h0 := origin_norm_pos .retarded v m probeEnergy hmetal
  have he (p : ℝ) : pauliGreenDenominator side v m p 0 probeEnergy 0 =
      pauliGreenDenominator .retarded v m p 0 probeEnergy 0 := by
    simp [pauliGreenDenominator, SpectralSide.regulator]
  rw [finiteCutoffContinuumBornDenominatorIntegralBoundaryValue,
    dite_eq_left ⟨hmetal, hcutoff⟩, he, he]
  rfl

theorem finiteCutoffContinuumBornDenominatorIntegralBoundaryValue_im
    (side : SpectralSide) (v m probeEnergy pMax : ℝ)
    (hmetal : |m| < probeEnergy)
    (hcutoff : probeEnergy ^ 2 - m ^ 2 < v ^ 2 * pMax ^ 2) :
    have hvelocity : v ≠ 0 := velocity_ne_zero_of_cutoff hmetal hcutoff
    (finiteCutoffContinuumBornDenominatorIntegralBoundaryValue
      side v m probeEnergy pMax).im =
      -(((2 : ℝ) * v ^ 2)⁻¹) * (side.sign * Real.pi) := by
  intro hvelocity
  rw [finiteCutoffContinuumBornDenominatorIntegralBoundaryValue,
    dite_eq_left ⟨hmetal, hcutoff⟩]

/-- Complex conjugation exchanges the retarded/advanced finite-cutoff Born denominator boundary. -/
theorem star_finiteCutoffContinuumBornDenominatorIntegralBoundaryValue
    (side : SpectralSide) (v m probeEnergy pMax : ℝ) :
    star (finiteCutoffContinuumBornDenominatorIntegralBoundaryValue
      side v m probeEnergy pMax) =
      finiteCutoffContinuumBornDenominatorIntegralBoundaryValue
        side.opposite v m probeEnergy pMax := by
  unfold finiteCutoffContinuumBornDenominatorIntegralBoundaryValue
  split
  · rename_i h
    have _hv := h.1
    cases side <;> apply Complex.ext <;> simp [SpectralSide.opposite]
  · exact star_zero _

/-- The retarded/advanced finite-cutoff Born denominator boundary values differ only by the
orientation-sensitive imaginary jump. -/
theorem finiteCutoffContinuumBornDenominatorIntegralBoundaryValue_retarded_sub_advanced
    (v m probeEnergy pMax : ℝ) (hmetal : |m| < probeEnergy)
    (hcutoff : probeEnergy ^ 2 - m ^ 2 < v ^ 2 * pMax ^ 2) :
    have hvelocity : v ≠ 0 := velocity_ne_zero_of_cutoff hmetal hcutoff
    finiteCutoffContinuumBornDenominatorIntegralBoundaryValue
        .retarded v m probeEnergy pMax -
      finiteCutoffContinuumBornDenominatorIntegralBoundaryValue
        .advanced v m probeEnergy pMax =
      -Complex.I * (((Real.pi / v ^ 2 : ℝ) : ℂ)) := by
  intro hvelocity
  unfold finiteCutoffContinuumBornDenominatorIntegralBoundaryValue
  rw [dite_eq_left ⟨hmetal, hcutoff⟩, dite_eq_left ⟨hmetal, hcutoff⟩]
  have hnegIMul (r : ℝ) :
      -Complex.I * (r : ℂ) = (⟨0, -r⟩ : ℂ) := by
    apply Complex.ext <;> simp
  rw [hnegIMul]
  apply Complex.ext
  · simp
  · simp
    field_simp [hvelocity]
    norm_num

/-- At fixed finite cutoff beyond the on-shell circle, the full complex denominator integral has a
side-indexed metallic `η → 0⁺` boundary value. This is the complex owner of the paired finite real
part and damping-generating imaginary part. -/
theorem tendsto_finiteCutoffContinuumBornDenominatorIntegral_broadening_zero
    (side : SpectralSide) (v m probeEnergy pMax : ℝ)
    (hmetal : |m| < probeEnergy)
    (hcutoff : probeEnergy ^ 2 - m ^ 2 < v ^ 2 * pMax ^ 2) :
    Tendsto
      (fun broadening : ℝ =>
        finiteCutoffContinuumBornDenominatorIntegral
          side v m probeEnergy broadening pMax)
      (nhdsWithin 0 (Set.Ioi 0))
      (nhds
        (finiteCutoffContinuumBornDenominatorIntegralBoundaryValue
          side v m probeEnergy pMax)) := by
  have hvelocity : v ≠ 0 := velocity_ne_zero_of_cutoff hmetal hcutoff
  have _hp := cutoff_norm_pos side v m probeEnergy pMax hcutoff
  have _h0 := origin_norm_pos side v m probeEnergy hmetal
  have hre :
      Tendsto
        (fun broadening : ℝ =>
          (finiteCutoffContinuumBornDenominatorIntegral
            side v m probeEnergy broadening pMax).re)
        (nhdsWithin 0 (Set.Ioi 0))
        (nhds
          (finiteCutoffContinuumBornDenominatorIntegralBoundaryValue
            side v m probeEnergy pMax).re) := by
    rw [finiteCutoffContinuumBornDenominatorIntegralBoundaryValue_re
      side v m probeEnergy pMax hmetal hcutoff]
    have hprobe : 0 < probeEnergy := lt_of_le_of_lt (abs_nonneg m) hmetal
    have hprobeEnergy : probeEnergy ≠ 0 := ne_of_gt hprobe
    have _hn : ∀ᶠ x : ℝ in nhdsWithin 0 (Set.Ioi 0), ∀ p : ℝ,
        0 < ‖pauliGreenDenominator side v m p 0 probeEnergy x‖ := by
      filter_upwards [self_mem_nhdsWithin] with x hx p
      exact norm_pos_iff.mpr (pauliGreenDenominatorOfRegulator_ne_zero v m p 0 probeEnergy
        (side.regulator x) (side.regulator_ne_zero (show 0 < x from hx).ne'))
    have hlog (p : ℝ) (hp : 0 < ‖pauliGreenDenominator side v m p 0 probeEnergy 0‖) :=
      (tendsto_pauliGreenDenominator_radial_broadening_zero
        side v m probeEnergy p).norm.log hp.ne'
    have hdiff := (hlog pMax _hp).sub (hlog 0 _h0)
    refine (hdiff.const_mul (-(((2 : ℝ) * v ^ 2)⁻¹))).congr' ?_
    refine (_hn.and (self_mem_nhdsWithin : ∀ᶠ x : ℝ in nhdsWithin 0 (Set.Ioi 0),
      x ∈ Set.Ioi 0)).mono ?_
    intro broadening hbroadening
    have _hnorm := hbroadening.1
    have hbroadening_ne : broadening ≠ 0 := ne_of_gt hbroadening.2
    exact (finiteCutoffContinuumBornDenominatorIntegral_re_eq
      side v m probeEnergy broadening pMax hvelocity hprobeEnergy hbroadening_ne).symm
  have him :
      Tendsto
        (fun broadening : ℝ =>
          (finiteCutoffContinuumBornDenominatorIntegral
            side v m probeEnergy broadening pMax).im)
        (nhdsWithin 0 (Set.Ioi 0))
        (nhds
          (finiteCutoffContinuumBornDenominatorIntegralBoundaryValue
            side v m probeEnergy pMax).im) := by
    simpa only [finiteCutoffContinuumBornDenominatorIntegralBoundaryValue_im
        side v m probeEnergy pMax hmetal hcutoff] using
      (tendsto_finiteCutoffContinuumBornDenominatorIntegral_im_broadening_zero
        side v m probeEnergy pMax hmetal hcutoff)
  have hcomplex := hre.ofReal.add (him.ofReal.mul_const Complex.I)
  simpa only [Complex.re_add_im] using hcomplex

/-- At fixed finite cutoff beyond the on-shell circle, either surviving Born self-energy channel
converges to its zero-broadening numerator times the common complex denominator boundary value. -/
theorem tendsto_finiteCutoffContinuumBornIntegral_broadening_zero
    (channel : DiagonalPauliComponent) (side : SpectralSide)
    (v m probeEnergy pMax : ℝ)
    (hmetal : |m| < probeEnergy)
    (hcutoff : probeEnergy ^ 2 - m ^ 2 < v ^ 2 * pMax ^ 2) :
    Tendsto
      (fun broadening : ℝ =>
        finiteCutoffContinuumBornIntegral
          channel side v m probeEnergy broadening pMax)
      (nhdsWithin 0 (Set.Ioi 0))
      (nhds
        (bornSelfEnergyChannelWeight channel side m probeEnergy 0 *
          finiteCutoffContinuumBornDenominatorIntegralBoundaryValue
            side v m probeEnergy pMax)) := by
  have hJ :=
    tendsto_finiteCutoffContinuumBornDenominatorIntegral_broadening_zero
      side v m probeEnergy pMax hmetal hcutoff
  have hweight :
      Tendsto
        (fun broadening : ℝ =>
          bornSelfEnergyChannelWeight channel side m probeEnergy broadening)
        (nhdsWithin 0 (Set.Ioi 0))
        (nhds (bornSelfEnergyChannelWeight channel side m probeEnergy 0)) := by
    have hcontinuous : ContinuousAt
        (fun broadening : ℝ =>
          bornSelfEnergyChannelWeight channel side m probeEnergy broadening) 0 := by
      cases channel <;>
        (unfold bornSelfEnergyChannelWeight bornSelfEnergyChannelWeightOfRegulator
          spectralParameterOfRegulator SpectralSide.regulator
         fun_prop)
    exact hcontinuous.tendsto.mono_left inf_le_left
  refine (hweight.mul hJ).congr' ?_
  filter_upwards with broadening
  rw [finiteCutoffContinuumBornIntegral_eq_weight_mul_denominatorIntegral]

/-- The finite-cutoff coefficient of either surviving Born self-energy channel has the corresponding
metallic positive-broadening boundary value. -/
theorem tendsto_finiteCutoffContinuumBornSelfEnergyCoefficient_broadening_zero
    (channel : DiagonalPauliComponent) (side : SpectralSide)
    (v m probeEnergy disorderStrength hbar pMax : ℝ) [NeZero hbar]
    (hmetal : |m| < probeEnergy)
    (hcutoff : probeEnergy ^ 2 - m ^ 2 < v ^ 2 * pMax ^ 2) :
    Tendsto
      (fun broadening : ℝ =>
        finiteCutoffContinuumBornSelfEnergyCoefficient
          channel side v m probeEnergy broadening disorderStrength hbar pMax)
      (nhdsWithin 0 (Set.Ioi 0))
      (nhds
        (((disorderStrength * fullAngleMomentumMeasurePrefactor hbar : ℝ) : ℂ) *
          (bornSelfEnergyChannelWeight channel side m probeEnergy 0 *
            finiteCutoffContinuumBornDenominatorIntegralBoundaryValue
              side v m probeEnergy pMax))) := by
  have hchannel :=
    tendsto_finiteCutoffContinuumBornIntegral_broadening_zero
      channel side v m probeEnergy pMax hmetal hcutoff
  simpa only [finiteCutoffContinuumBornSelfEnergyCoefficient] using
    hchannel.const_mul ((disorderStrength * fullAngleMomentumMeasurePrefactor hbar : ℝ) : ℂ)

end

end QuantumTheory.Models.MassiveDirac
