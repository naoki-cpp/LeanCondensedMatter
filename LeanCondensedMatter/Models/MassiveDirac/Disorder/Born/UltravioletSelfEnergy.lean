import LeanCondensedMatter.Models.MassiveDirac.Disorder.Born.Denominator
import LeanCondensedMatter.Models.MassiveDirac.Disorder.Propagator.BornDyson.Green.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

set_option linter.style.header false

/-!
# Ultraviolet behavior of the continuum Born self-energy

The common radial Born denominator has an existing logarithmic ultraviolet
divergence of its real part. This file transports that analytic result to
the actual channel-wise continuum Born self-energy coefficients, keeping
the physical disorder and momentum-measure normalization explicit.

An ultraviolet limit of the *fixed spectral center* Fourier transform does
not imply an unrenormalized infinite-cutoff limit for the corresponding
Born-Dyson Green function: its effective spectral energy and mass inherit
the ultraviolet self-energy shift.
-/

namespace QuantumTheory.Models.MassiveDirac

noncomputable section

open QuantumTheory.Transport
open Filter

/-- Both surviving Born channels use the same finite-cutoff denominator
integral; the only channel dependence is the fixed complex numerator.
The continuum disorder and momentum-measure factor occurs exactly once. -/
theorem finiteCutoffContinuumBornSelfEnergyCoefficient_eq_denominatorIntegral
    (channel : BornSelfEnergyChannel) (side : SpectralSide)
    (v m probeEnergy broadening disorderStrength hbar pMax : ℝ) :
    finiteCutoffContinuumBornSelfEnergyCoefficient channel side
      v m probeEnergy broadening disorderStrength hbar pMax =
    ((disorderStrength * fullAngleMomentumMeasurePrefactor hbar : ℝ) : ℂ) *
      bornSelfEnergyChannelWeight channel side m probeEnergy broadening *
      finiteCutoffContinuumBornDenominatorIntegral
        side v m probeEnergy broadening pMax := by
  unfold finiteCutoffContinuumBornSelfEnergyCoefficient
    finiteCutoffContinuumBornSelfEnergyCoefficientOfRegulator
  rw [show finiteCutoffContinuumBornIntegralOfRegulator channel v m probeEnergy
      (side.regulator broadening) pMax =
      bornSelfEnergyChannelWeight channel side m probeEnergy broadening *
        finiteCutoffContinuumBornDenominatorIntegral
          side v m probeEnergy broadening pMax from by
    simpa only [finiteCutoffContinuumBornIntegral,
      finiteCutoffContinuumBornSelfEnergyCoefficient,
      bornSelfEnergyChannelWeight, finiteCutoffContinuumBornDenominatorIntegral]
      using finiteCutoffContinuumBornIntegral_eq_weight_mul_denominatorIntegral
        channel side v m probeEnergy broadening pMax]
  ring

/-- The real part of each channel coefficient, divided by its *nonzero*
physical disorder/measure/numerator factor, tends to negative infinity as
the momentum cutoff increases. This is the sharp obstruction to taking
an unrenormalized ultraviolet limit at fixed nonzero Born coupling. -/
theorem tendsto_finiteCutoffContinuumBornSelfEnergyCoefficient_normalized_re_atBot
    (channel : BornSelfEnergyChannel) (side : SpectralSide)
    (v m probeEnergy broadening disorderStrength hbar : ℝ)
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
  have hJ :=
    tendsto_finiteCutoffContinuumBornDenominatorIntegralOfRegulator_re_atTop
      v m probeEnergy (side.regulator broadening)
      hv henergy (side.regulator_ne_zero hbroadening)
  convert hJ using 1
  funext pMax
  rw [finiteCutoffContinuumBornSelfEnergyCoefficient_eq_denominatorIntegral,
    mul_div_cancel_left₀ _ hfactor]
  rfl

/-- The scalar Born shift of the Dyson effective energy inherits the
same divergent normalized real projection as the physical self-energy. -/
theorem tendsto_finiteCutoffContinuumBornEffectiveEnergy_shift_normalized_re_atBot
    (side : SpectralSide)
    (v m probeEnergy broadening disorderStrength hbar : ℝ)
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
  simpa [finiteCutoffContinuumBornEffectiveEnergy] using
    (tendsto_finiteCutoffContinuumBornSelfEnergyCoefficient_normalized_re_atBot
      .scalar side v m probeEnergy broadening disorderStrength hbar
      hv henergy hbroadening hfactor)

/-- The mass channel shifts the Dyson effective Dirac mass by the same
ultraviolet-divergent Born coefficient, with the channel factor removed. -/
theorem tendsto_finiteCutoffContinuumBornEffectiveMass_shift_normalized_re_atBot
    (side : SpectralSide)
    (v m probeEnergy broadening disorderStrength hbar : ℝ)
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
  simpa [finiteCutoffContinuumBornEffectiveMass] using
    (tendsto_finiteCutoffContinuumBornSelfEnergyCoefficient_normalized_re_atBot
      .z side v m probeEnergy broadening disorderStrength hbar
      hv henergy hbroadening hfactor)

/-- The scalar and z components of the finite-cutoff Born self-energy
have exactly the same radial logarithm. Their numerators are therefore
proportional, even before taking any ultraviolet or regulator limit. -/
theorem finiteCutoffContinuumBornSelfEnergyCoefficient_scalar_z_balance
    (side : SpectralSide)
    (v m probeEnergy broadening disorderStrength hbar pMax : ℝ) :
    (m : ℂ) *
        finiteCutoffContinuumBornSelfEnergyCoefficient .scalar
          side v m probeEnergy broadening disorderStrength hbar pMax =
      spectralParameter side probeEnergy broadening *
        finiteCutoffContinuumBornSelfEnergyCoefficient .z
          side v m probeEnergy broadening disorderStrength hbar pMax := by
  rw [finiteCutoffContinuumBornSelfEnergyCoefficient_eq_denominatorIntegral,
    finiteCutoffContinuumBornSelfEnergyCoefficient_eq_denominatorIntegral]
  simp only [bornSelfEnergyChannelWeight, bornSelfEnergyChannelWeightOfRegulator,
    spectralParameter]
  ring

/-- Although the two Born-Dyson spectral parameters may each acquire
a logarithmically divergent correction, this combination is exactly
cutoff-independent. It is an algebraic identity, not a renormalized
infinite-cutoff Green function or a Ward identity. -/
theorem finiteCutoffContinuumBornEffectiveEnergyMass_cutoff_invariant
    (side : SpectralSide)
    (v m probeEnergy broadening disorderStrength hbar pMax : ℝ) :
    (m : ℂ) *
        finiteCutoffContinuumBornEffectiveEnergy
          side v m probeEnergy broadening disorderStrength hbar pMax +
      spectralParameter side probeEnergy broadening *
        finiteCutoffContinuumBornEffectiveMass
          side v m probeEnergy broadening disorderStrength hbar pMax =
      2 * (m : ℂ) * spectralParameter side probeEnergy broadening := by
  have hbalance := finiteCutoffContinuumBornSelfEnergyCoefficient_scalar_z_balance
    side v m probeEnergy broadening disorderStrength hbar pMax
  unfold finiteCutoffContinuumBornEffectiveEnergy
    finiteCutoffContinuumBornEffectiveMass
  linear_combination -hbalance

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
    Tendsto
      (fun pMax : ℝ =>
        ((finiteCutoffContinuumBornSelfEnergyCoefficient .scalar side
          v m probeEnergy broadening disorderStrength hbar pMax /
          (((disorderStrength * fullAngleMomentumMeasurePrefactor hbar : ℝ) : ℂ) *
            bornSelfEnergyChannelWeight .scalar side m probeEnergy broadening)).re))
      atTop atBot := by
  apply tendsto_finiteCutoffContinuumBornSelfEnergyCoefficient_normalized_re_atBot
    .scalar side v m probeEnergy broadening disorderStrength hbar hv henergy hbroadening
  refine mul_ne_zero (Complex.ofReal_ne_zero.mpr (mul_pos hdisorder
    (fullAngleMomentumMeasurePrefactor_pos hbar hhbar.ne')).ne') ?_
  simpa only [bornSelfEnergyChannelWeight, bornSelfEnergyChannelWeightOfRegulator,
    Complex.ofReal_zero, sub_zero] using
    spectralParameterOfRegulator_sub_real_ne_zero probeEnergy (side.regulator broadening) 0
      (side.regulator_ne_zero hbroadening)

/-- The z-Pauli Born coefficient also has a divergent normalized real
projection when the bare mass is nonzero. -/
theorem tendsto_finiteCutoffContinuumBornSelfEnergyCoefficient_z_normalized_re_atBot
    (side : SpectralSide)
    (v m probeEnergy broadening disorderStrength hbar : ℝ)
    (hv : v ≠ 0) (hm : m ≠ 0) (henergy : probeEnergy ≠ 0)
    (hbroadening : broadening ≠ 0) (hdisorder : 0 < disorderStrength)
    (hhbar : 0 < hbar) :
    Tendsto
      (fun pMax : ℝ =>
        ((finiteCutoffContinuumBornSelfEnergyCoefficient .z side
          v m probeEnergy broadening disorderStrength hbar pMax /
          (((disorderStrength * fullAngleMomentumMeasurePrefactor hbar : ℝ) : ℂ) *
            bornSelfEnergyChannelWeight .z side m probeEnergy broadening)).re))
      atTop atBot := by
  apply tendsto_finiteCutoffContinuumBornSelfEnergyCoefficient_normalized_re_atBot
    .z side v m probeEnergy broadening disorderStrength hbar hv henergy hbroadening
  exact mul_ne_zero (Complex.ofReal_ne_zero.mpr (mul_pos hdisorder
    (fullAngleMomentumMeasurePrefactor_pos hbar hhbar.ne')).ne') (Complex.ofReal_ne_zero.mpr hm)

/-- At fixed nonzero normalization, no complex finite ultraviolet limit
exists for a channel's continuum Born self-energy coefficient. The proof
reduces a hypothetical finite complex limit to a finite limit of the
normalized real projection, contradicting its proved `atBot` behavior. -/
theorem finiteCutoffContinuumBornSelfEnergyCoefficient_no_finite_uv_limit
    (channel : BornSelfEnergyChannel) (side : SpectralSide)
    (v m probeEnergy broadening disorderStrength hbar : ℝ)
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

/-- In the massless Dirac model the Born z-Pauli self-energy is identically
zero at every finite momentum cutoff and for either causal spectral side.
This follows from the *actual physical Born integral*, not from a
weak-disorder or zero-broadening approximation. -/
@[simp] theorem finiteCutoffContinuumBornSelfEnergyCoefficient_z_zero_mass
    (side : SpectralSide)
    (v probeEnergy broadening disorderStrength hbar pMax : ℝ) :
    finiteCutoffContinuumBornSelfEnergyCoefficient
      .z side v 0 probeEnergy broadening disorderStrength hbar pMax = 0 := by
  rw [finiteCutoffContinuumBornSelfEnergyCoefficient_eq_denominatorIntegral]
  simp [bornSelfEnergyChannelWeight, bornSelfEnergyChannelWeightOfRegulator]

/-- Consequently no `σ_z` mass is generated by scalar Born disorder in the
massless sector, at any finite cutoff. -/
@[simp] theorem finiteCutoffContinuumBornEffectiveMass_zero_mass
    (side : SpectralSide)
    (v probeEnergy broadening disorderStrength hbar pMax : ℝ) :
    finiteCutoffContinuumBornEffectiveMass
      side v 0 probeEnergy broadening disorderStrength hbar pMax = 0 := by
  simp [finiteCutoffContinuumBornEffectiveMass]

end

end QuantumTheory.Models.MassiveDirac
