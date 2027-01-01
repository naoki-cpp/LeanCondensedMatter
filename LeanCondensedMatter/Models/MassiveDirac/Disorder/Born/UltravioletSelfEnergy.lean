import LeanCondensedMatter.Math.Analysis.Fourier.RadialResolvent.Basic
import LeanCondensedMatter.Models.MassiveDirac.Disorder.Born.SelfEnergy
import LeanCondensedMatter.Models.MassiveDirac.Disorder.Propagator.BornDyson.Green.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

set_option linter.style.header false

/-!
# Ultraviolet behavior of the continuum Born self-energy

The real part of the normalized coefficient diverges at a fixed nonzero regulator.
This is the bare Born logarithm, not the running parameters obtained by also
renormalizing the disorder vertex in Ado et al., arXiv:1504.03658, Eqs. (5)–(7).
Convergence of a Fourier transform at a fixed spectral center does not justify
removing the cutoff from the Born–Dyson Green function with cutoff-dependent shifts.
-/

namespace QuantumTheory.Models.MassiveDirac

noncomputable section

open QuantumTheory.Transport
open Filter

/-- The real part of each channel coefficient, divided by its *nonzero*
physical disorder/measure/numerator factor, tends to negative infinity as
the momentum cutoff increases. This is the sharp obstruction to taking
an unrenormalized ultraviolet limit at fixed nonzero Born coupling. -/
theorem tendsto_finiteCutoffContinuumBornSelfEnergyCoefficient_normalized_re_atBot
    (channel : DiagonalPauliComponent) (side : SpectralSide)
    (v m probeEnergy broadening disorderStrength hbar : ℝ) [NeZero hbar]
    (hv : v ≠ 0) (henergy : probeEnergy ≠ 0) (hbroadening : broadening ≠ 0)
    (hfactor :
      ((disorderStrength * fullAngleMomentumMeasurePrefactor hbar : ℝ) : ℂ) *
        bornSelfEnergyChannelWeight channel side m probeEnergy broadening ≠ 0) :
    Tendsto
      (fun pMax : ℝ =>
        ((finiteCutoffContinuumBornSelfEnergyCoefficient channel side
          v m probeEnergy broadening disorderStrength hbar pMax /
          (((disorderStrength * fullAngleMomentumMeasurePrefactor hbar : ℝ) : ℂ) *
            bornSelfEnergyChannelWeight channel side m probeEnergy broadening)).re))
      atTop atBot := by
  let s := spectralParameter side probeEnergy broadening ^ 2 - (m : ℂ) ^ 2
  have hs : s.im ≠ 0 := by
    unfold s
    rw [Complex.sub_im, ← Complex.ofReal_pow, Complex.ofReal_im, sub_zero,
      pow_two, Complex.mul_im]
    rw [spectralParameter_re, spectralParameter_im, mul_comm (side.regulator broadening),
      ← two_mul]
    exact mul_ne_zero (by norm_num) (mul_ne_zero henergy (side.regulator_ne_zero hbroadening))
  have hden (p : ℝ) : s - ((v ^ 2 * p ^ 2 : ℝ) : ℂ) ≠ 0 :=
    RadialResolvent.sub_ofReal_ne_zero s hs _
  have hd : Continuous (fun p : ℝ => s - ((v ^ 2 * p ^ 2 : ℝ) : ℂ)) := by fun_prop
  have hc : Continuous (fun p : ℝ => (p : ℂ) * (s - ((v ^ 2 * p ^ 2 : ℝ) : ℂ))⁻¹) :=
    Complex.continuous_ofReal.mul (hd.inv₀ hden)
  have _hi (R : ℝ) := hc.intervalIntegrable (μ := MeasureTheory.volume) 0 R
  have hJ := RadialResolvent.tendsto_integral_re_atBot v s hv hs
  convert hJ using 1
  funext pMax
  rw [finiteCutoffContinuumBornSelfEnergyCoefficient_eq_denominatorIntegral,
    mul_div_cancel_left₀ _ hfactor,
    finiteCutoffContinuumBornDenominatorIntegral_eq_ofRegulator _ _ _ _ _ _ hbroadening]
  rfl

/-- The scalar Born shift of the Dyson effective energy inherits the
same divergent normalized real projection as the physical self-energy. -/
theorem tendsto_finiteCutoffContinuumBornEffectiveEnergy_shift_normalized_re_atBot
    (side : SpectralSide)
    (v m probeEnergy broadening disorderStrength hbar : ℝ) [NeZero hbar]
    (hv : v ≠ 0) (henergy : probeEnergy ≠ 0) (hbroadening : broadening ≠ 0)
    (hfactor :
      ((disorderStrength * fullAngleMomentumMeasurePrefactor hbar : ℝ) : ℂ) *
        bornSelfEnergyChannelWeight .scalar side m probeEnergy broadening ≠ 0) :
    Tendsto
      (fun pMax : ℝ =>
        ((spectralParameter side probeEnergy broadening -
          finiteCutoffContinuumBornEffectiveEnergy side
            v m probeEnergy broadening disorderStrength hbar pMax) /
          (((disorderStrength * fullAngleMomentumMeasurePrefactor hbar : ℝ) : ℂ) *
            bornSelfEnergyChannelWeight .scalar side m probeEnergy broadening)).re)
      atTop atBot := by
  simpa only [finiteCutoffContinuumBornEffectiveEnergy, sub_sub_cancel] using
    (tendsto_finiteCutoffContinuumBornSelfEnergyCoefficient_normalized_re_atBot
      .scalar side v m probeEnergy broadening disorderStrength hbar
      hv henergy hbroadening hfactor)

/-- The mass channel shifts the Dyson effective Dirac mass by the same
ultraviolet-divergent Born coefficient, with the channel factor removed. -/
theorem tendsto_finiteCutoffContinuumBornEffectiveMass_shift_normalized_re_atBot
    (side : SpectralSide)
    (v m probeEnergy broadening disorderStrength hbar : ℝ) [NeZero hbar]
    (hv : v ≠ 0) (henergy : probeEnergy ≠ 0) (hbroadening : broadening ≠ 0)
    (hfactor :
      ((disorderStrength * fullAngleMomentumMeasurePrefactor hbar : ℝ) : ℂ) *
        bornSelfEnergyChannelWeight .z side m probeEnergy broadening ≠ 0) :
    Tendsto
      (fun pMax : ℝ =>
        ((finiteCutoffContinuumBornEffectiveMass side
            v m probeEnergy broadening disorderStrength hbar pMax - (m : ℂ)) /
          (((disorderStrength * fullAngleMomentumMeasurePrefactor hbar : ℝ) : ℂ) *
            bornSelfEnergyChannelWeight .z side m probeEnergy broadening)).re)
      atTop atBot := by
  simpa only [finiteCutoffContinuumBornEffectiveMass, add_sub_cancel_left] using
    (tendsto_finiteCutoffContinuumBornSelfEnergyCoefficient_normalized_re_atBot
      .z side v m probeEnergy broadening disorderStrength hbar
      hv henergy hbroadening hfactor)

private theorem bornScalarNormalization_ne_zero
    (side : SpectralSide) (m probeEnergy broadening disorderStrength hbar : ℝ)
    (hbroadening : broadening ≠ 0) (hdisorder : 0 < disorderStrength) (hhbar : 0 < hbar) :
    letI : NeZero hbar := ⟨hhbar.ne'⟩
    ((disorderStrength * fullAngleMomentumMeasurePrefactor hbar : ℝ) : ℂ) *
      bornSelfEnergyChannelWeight .scalar side m probeEnergy broadening ≠ 0 := by
  letI : NeZero hbar := ⟨hhbar.ne'⟩
  refine mul_ne_zero (Complex.ofReal_ne_zero.mpr (mul_pos hdisorder
    (fullAngleMomentumMeasurePrefactor_pos hbar)).ne') ?_
  simpa only [bornSelfEnergyChannelWeight, bornSelfEnergyChannelWeightOfRegulator,
    Complex.ofReal_zero, sub_zero] using
    spectralParameterOfRegulator_sub_real_ne_zero probeEnergy (side.regulator broadening) 0
      (side.regulator_ne_zero hbroadening)

/-- In the physical regime of positive disorder strength and Planck
constant, the scalar Born self-energy has an ultraviolet-divergent
normalized real projection without any additional prefactor hypothesis.
The nonzero broadening guarantees its scalar spectral numerator is nonzero. -/
theorem tendsto_finiteCutoffContinuumBornSelfEnergyCoefficient_scalar_normalized_re_atBot
    (side : SpectralSide)
    (v m probeEnergy broadening disorderStrength hbar : ℝ)
    (hv : v ≠ 0) (henergy : probeEnergy ≠ 0)
    (hbroadening : broadening ≠ 0) (hdisorder : 0 < disorderStrength)
    (hhbar : 0 < hbar) :
    letI : NeZero hbar := ⟨hhbar.ne'⟩
    Tendsto
      (fun pMax : ℝ =>
        ((finiteCutoffContinuumBornSelfEnergyCoefficient .scalar side
          v m probeEnergy broadening disorderStrength hbar pMax /
          (((disorderStrength * fullAngleMomentumMeasurePrefactor hbar : ℝ) : ℂ) *
            bornSelfEnergyChannelWeight .scalar side m probeEnergy broadening)).re))
      atTop atBot := by
  letI : NeZero hbar := ⟨hhbar.ne'⟩
  apply tendsto_finiteCutoffContinuumBornSelfEnergyCoefficient_normalized_re_atBot
    .scalar side v m probeEnergy broadening disorderStrength hbar hv henergy hbroadening
  exact bornScalarNormalization_ne_zero side m probeEnergy broadening disorderStrength hbar
    hbroadening hdisorder hhbar

private theorem bornMassNormalization_ne_zero
    (side : SpectralSide) (m probeEnergy broadening disorderStrength hbar : ℝ)
    (hm : m ≠ 0) (hdisorder : 0 < disorderStrength) (hhbar : 0 < hbar) :
    letI : NeZero hbar := ⟨hhbar.ne'⟩
    ((disorderStrength * fullAngleMomentumMeasurePrefactor hbar : ℝ) : ℂ) *
      bornSelfEnergyChannelWeight .z side m probeEnergy broadening ≠ 0 := by
  letI : NeZero hbar := ⟨hhbar.ne'⟩
  exact mul_ne_zero (Complex.ofReal_ne_zero.mpr (mul_pos hdisorder
    (fullAngleMomentumMeasurePrefactor_pos hbar)).ne') (Complex.ofReal_ne_zero.mpr hm)

/-- The z-Pauli Born coefficient also has a divergent normalized real
projection when the bare mass is nonzero. -/
theorem tendsto_finiteCutoffContinuumBornSelfEnergyCoefficient_z_normalized_re_atBot
    (side : SpectralSide)
    (v m probeEnergy broadening disorderStrength hbar : ℝ)
    (hv : v ≠ 0) (hm : m ≠ 0) (henergy : probeEnergy ≠ 0)
    (hbroadening : broadening ≠ 0) (hdisorder : 0 < disorderStrength)
    (hhbar : 0 < hbar) :
    letI : NeZero hbar := ⟨hhbar.ne'⟩
    Tendsto
      (fun pMax : ℝ =>
        ((finiteCutoffContinuumBornSelfEnergyCoefficient .z side
          v m probeEnergy broadening disorderStrength hbar pMax /
          (((disorderStrength * fullAngleMomentumMeasurePrefactor hbar : ℝ) : ℂ) *
            bornSelfEnergyChannelWeight .z side m probeEnergy broadening)).re))
      atTop atBot := by
  letI : NeZero hbar := ⟨hhbar.ne'⟩
  apply tendsto_finiteCutoffContinuumBornSelfEnergyCoefficient_normalized_re_atBot
    .z side v m probeEnergy broadening disorderStrength hbar hv henergy hbroadening
  exact bornMassNormalization_ne_zero side m probeEnergy broadening disorderStrength hbar
    hm hdisorder hhbar

/-- At fixed nonzero normalization, no complex finite ultraviolet limit
exists for a channel's continuum Born self-energy coefficient. The proof
reduces a hypothetical finite complex limit to a finite limit of the
normalized real projection, contradicting its proved `atBot` behavior. -/
theorem finiteCutoffContinuumBornSelfEnergyCoefficient_no_finite_uv_limit
    (channel : DiagonalPauliComponent) (side : SpectralSide)
    (v m probeEnergy broadening disorderStrength hbar : ℝ) [NeZero hbar]
    (hv : v ≠ 0) (henergy : probeEnergy ≠ 0) (hbroadening : broadening ≠ 0)
    (hfactor :
      ((disorderStrength * fullAngleMomentumMeasurePrefactor hbar : ℝ) : ℂ) *
        bornSelfEnergyChannelWeight channel side m probeEnergy broadening ≠ 0) :
    ¬ ∃ limit : ℂ, Tendsto
      (fun pMax : ℝ =>
        finiteCutoffContinuumBornSelfEnergyCoefficient channel side
          v m probeEnergy broadening disorderStrength hbar pMax)
      atTop (nhds limit) := by
  let factor : ℂ :=
    ((disorderStrength * fullAngleMomentumMeasurePrefactor hbar : ℝ) : ℂ) *
      bornSelfEnergyChannelWeight channel side m probeEnergy broadening
  rintro ⟨limit, hlimit⟩
  have hdiv := tendsto_finiteCutoffContinuumBornSelfEnergyCoefficient_normalized_re_atBot
    channel side v m probeEnergy broadening disorderStrength hbar hv henergy hbroadening hfactor
  exact not_tendsto_nhds_of_tendsto_atBot hdiv (limit / factor).re
    ((Complex.continuous_re.tendsto (limit / factor)).comp (hlimit.div_const factor))

end

end QuantumTheory.Models.MassiveDirac
