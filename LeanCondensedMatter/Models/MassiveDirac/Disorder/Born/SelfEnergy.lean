import LeanCondensedMatter.Transport.Analysis.ContinuumMeasure
import LeanCondensedMatter.Models.MassiveDirac.Propagator.AngularReduction
import LeanCondensedMatter.Models.MassiveDirac.Disorder.Born.RadialKernel
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Topology.Algebra.Module.Star
import Mathlib.Tactic.Ring

set_option linter.style.header false

/-!
# Finite-cutoff continuum Born self-energy

A signed regulator `γ` specializes to either spectral side via `side.regulator η`.

The radial integral keeps the `p dp` Jacobian explicit, and the continuum prefactor keeps the
physical-momentum measure `d²p/(2πℏ)²`. The two surviving isotropic Pauli channels are represented
by one indexed API. Both use the same radial integral, with the angular factor `2π`
included exactly once in the measure.

No ultraviolet limit, zero-broadening limit, exact disorder average, SCBA closure, scattering-rate
identification, or current-vertex resummation is claimed here.
-/

namespace QuantumTheory.Models.MassiveDirac

noncomputable section

open MeasureTheory
open QuantumTheory.Transport
open scoped Interval

/-- The two isotropic Pauli channels that survive angular reduction of the momentum-independent scalar
disorder: `I` and `σ_z`. For correlated disorder the vector channel can survive; see Ado et al.,
arXiv:1710.09354, Eqs. (4)–(6), where the extra term is proportional to `α₁`. -/
inductive BornSelfEnergyChannel where
  | scalar
  | z
  deriving DecidableEq

/-- Multiplicative numerator carried by a Born self-energy channel at arbitrary signed regulator. -/
def bornSelfEnergyChannelWeightOfRegulator
    (channel : BornSelfEnergyChannel) (m probeEnergy regulator : ℝ) : ℂ :=
  match channel with
  | .scalar => spectralParameterOfRegulator probeEnergy regulator
  | .z => (m : ℂ)

/-- Physical-side specialization of the Born self-energy channel numerator. -/
def bornSelfEnergyChannelWeight
    (channel : BornSelfEnergyChannel) (side : SpectralSide)
    (m probeEnergy broadening : ℝ) : ℂ :=
  bornSelfEnergyChannelWeightOfRegulator
    channel m probeEnergy (side.regulator broadening)

/-- Radial Born integrand for either surviving isotropic self-energy channel at an arbitrary signed
regulator, including the `p dp` Jacobian. -/
noncomputable def continuumBornRadialIntegrandOfRegulator
    (channel : BornSelfEnergyChannel)
    (v m probeEnergy regulator p : ℝ) : ℂ :=
  (p : ℂ) * ((pauliGreenDenominatorOfRegulator v m p 0 probeEnergy regulator)⁻¹ *
    bornSelfEnergyChannelWeightOfRegulator channel m probeEnergy regulator)

/-- Operator-valued radial Green kernel at an arbitrary signed regulator before continuum disorder
and measure prefactors are applied. -/
noncomputable def continuumBornRadialGreenKernelOfRegulator
    (v m probeEnergy regulator p : ℝ) : DiracHilbert →L[ℂ] DiracHilbert :=
  (p : ℂ) • inversionSymmetrizedPauliGreenOperatorOfRegulator
    v m p 0 probeEnergy regulator

/-- Radial kernel decomposition into the two surviving Pauli channels. -/
private theorem continuumBornRadialGreenKernelOfRegulator_eq
    (v m probeEnergy regulator : ℝ) :
    continuumBornRadialGreenKernelOfRegulator v m probeEnergy regulator =
      fun p : ℝ =>
        continuumBornRadialIntegrandOfRegulator .scalar v m probeEnergy regulator p •
            (1 : DiracHilbert →L[ℂ] DiracHilbert) +
          continuumBornRadialIntegrandOfRegulator .z v m probeEnergy regulator p •
            (Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ)) sigmaZ := by
  funext p
  rw [continuumBornRadialGreenKernelOfRegulator,
    inversionSymmetrizedPauliGreenOperatorOfRegulator_eq_evenChannels]
  rw [smul_add, smul_smul, smul_smul]
  rfl

private theorem star_continuumBornRadialGreenKernelOfRegulator
    (v m probeEnergy regulator p : ℝ) (hregulator : regulator ≠ 0) :
    star (continuumBornRadialGreenKernelOfRegulator v m probeEnergy regulator p) =
      continuumBornRadialGreenKernelOfRegulator v m probeEnergy (-regulator) p := by
  unfold continuumBornRadialGreenKernelOfRegulator
    inversionSymmetrizedPauliGreenOperatorOfRegulator
  simp [star_pauliGreenOperatorOfRegulator, hregulator]

/-- Every surviving Born self-energy radial channel is continuous away from zero regulator. -/
theorem continuous_continuumBornRadialIntegrandOfRegulator
    (channel : BornSelfEnergyChannel)
    (v m probeEnergy regulator : ℝ) (hregulator : regulator ≠ 0) :
    Continuous (continuumBornRadialIntegrandOfRegulator
      channel v m probeEnergy regulator) := by
  exact (Complex.continuous_ofReal.comp continuous_id).mul
    ((continuous_inv_pauliGreenDenominatorOfRegulator_radial
      v m probeEnergy regulator hregulator).mul continuous_const)

/-- The operator-valued radial Born Green kernel is continuous away from zero regulator. -/
theorem continuous_continuumBornRadialGreenKernelOfRegulator
    (v m probeEnergy regulator : ℝ) (hregulator : regulator ≠ 0) :
    Continuous (continuumBornRadialGreenKernelOfRegulator v m probeEnergy regulator) := by
  rw [continuumBornRadialGreenKernelOfRegulator_eq]
  exact
    ((continuous_continuumBornRadialIntegrandOfRegulator
      .scalar v m probeEnergy regulator hregulator).smul continuous_const).add
      ((continuous_continuumBornRadialIntegrandOfRegulator
        .z v m probeEnergy regulator hregulator).smul continuous_const)

/-- Finite-cutoff radial integral of either surviving Born self-energy channel at an arbitrary
signed regulator. -/
noncomputable def finiteCutoffContinuumBornIntegralOfRegulator
    (channel : BornSelfEnergyChannel)
    (v m probeEnergy regulator pMax : ℝ) : ℂ :=
  ∫ p in (0 : ℝ)..pMax,
    continuumBornRadialIntegrandOfRegulator channel v m probeEnergy regulator p

/-- Finite-cutoff operator-valued radial Green integral at an arbitrary signed regulator before
continuum disorder and measure prefactors. -/
noncomputable def finiteCutoffContinuumBornGreenIntegralOfRegulator
    (v m probeEnergy regulator pMax : ℝ) : DiracHilbert →L[ℂ] DiracHilbert :=
  ∫ p in (0 : ℝ)..pMax,
    continuumBornRadialGreenKernelOfRegulator v m probeEnergy regulator p

/-- Physical-side finite-cutoff radial integral of either surviving Born self-energy channel. -/
noncomputable def finiteCutoffContinuumBornIntegral
    (channel : BornSelfEnergyChannel) (side : SpectralSide)
    (v m probeEnergy broadening pMax : ℝ) : ℂ :=
  finiteCutoffContinuumBornIntegralOfRegulator
    channel v m probeEnergy (side.regulator broadening) pMax

/-- The arbitrary-regulator finite-cutoff operator integral has exactly the `I + σ_z` structure. -/
theorem finiteCutoffContinuumBornGreenIntegralOfRegulator_eq
    (v m probeEnergy regulator pMax : ℝ) (hregulator : regulator ≠ 0) :
    finiteCutoffContinuumBornGreenIntegralOfRegulator v m probeEnergy regulator pMax =
      finiteCutoffContinuumBornIntegralOfRegulator .scalar
          v m probeEnergy regulator pMax • 1 +
        finiteCutoffContinuumBornIntegralOfRegulator .z
          v m probeEnergy regulator pMax • (Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ)) sigmaZ := by
  have hchannelOp (channel : BornSelfEnergyChannel)
      (op : DiracHilbert →L[ℂ] DiracHilbert) :
      IntervalIntegrable
        (fun p : ℝ => continuumBornRadialIntegrandOfRegulator
          channel v m probeEnergy regulator p • op) volume 0 pMax :=
    ((continuous_continuumBornRadialIntegrandOfRegulator
      channel v m probeEnergy regulator hregulator).smul continuous_const).intervalIntegrable
        0 pMax
  unfold finiteCutoffContinuumBornGreenIntegralOfRegulator
  rw [continuumBornRadialGreenKernelOfRegulator_eq]
  rw [intervalIntegral.integral_add (hchannelOp .scalar 1)
    (hchannelOp .z ((Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ)) sigmaZ))]
  rw [intervalIntegral.integral_smul_const, intervalIntegral.integral_smul_const]
  rfl

private theorem star_finiteCutoffContinuumBornGreenIntegralOfRegulator
    (v m probeEnergy regulator pMax : ℝ) (hregulator : regulator ≠ 0) :
    star (finiteCutoffContinuumBornGreenIntegralOfRegulator
      v m probeEnergy regulator pMax) =
      finiteCutoffContinuumBornGreenIntegralOfRegulator
        v m probeEnergy (-regulator) pMax := by
  let adjointL :
      (DiracHilbert →L[ℂ] DiracHilbert) →L[ℝ]
        (DiracHilbert →L[ℂ] DiracHilbert) :=
    (starL' ℝ).toContinuousLinearMap
  have hint := (continuous_continuumBornRadialGreenKernelOfRegulator
    v m probeEnergy regulator hregulator).intervalIntegrable (μ := volume) 0 pMax
  unfold finiteCutoffContinuumBornGreenIntegralOfRegulator
  simpa [adjointL, star_continuumBornRadialGreenKernelOfRegulator, hregulator] using
    (adjointL.intervalIntegral_comp_comm hint).symm

/-- Finite-cutoff coefficient of either surviving Born self-energy channel at arbitrary signed
regulator. -/
noncomputable def finiteCutoffContinuumBornSelfEnergyCoefficientOfRegulator
    (channel : BornSelfEnergyChannel)
    (v m probeEnergy regulator disorderStrength hbar pMax : ℝ) : ℂ :=
  (((disorderStrength * fullAngleMomentumMeasurePrefactor hbar : ℝ) : ℂ) *
    finiteCutoffContinuumBornIntegralOfRegulator
      channel v m probeEnergy regulator pMax)

/-- Physical-side finite-cutoff coefficient of either surviving Born self-energy channel. -/
noncomputable def finiteCutoffContinuumBornSelfEnergyCoefficient
    (channel : BornSelfEnergyChannel) (side : SpectralSide)
    (v m probeEnergy broadening disorderStrength hbar pMax : ℝ) : ℂ :=
  finiteCutoffContinuumBornSelfEnergyCoefficientOfRegulator
    channel v m probeEnergy (side.regulator broadening) disorderStrength hbar pMax

@[simp] theorem finiteCutoffContinuumBornSelfEnergyCoefficient_zero_disorder
    (channel : BornSelfEnergyChannel) (side : SpectralSide)
    (v m probeEnergy broadening hbar pMax : ℝ) :
    finiteCutoffContinuumBornSelfEnergyCoefficient
      channel side v m probeEnergy broadening 0 hbar pMax = 0 := by
  simp [finiteCutoffContinuumBornSelfEnergyCoefficient,
    finiteCutoffContinuumBornSelfEnergyCoefficientOfRegulator]

/-- Finite-cutoff continuum scalar-disorder Born self-energy at an arbitrary signed regulator.

`disorderStrength` is a continuum coupling parameter. It is intentionally not identified with the
finite-ensemble `scalarSecondMomentStrength` from `Transport.Disorder.Moments`. -/
noncomputable def finiteCutoffContinuumBornSelfEnergyOfRegulator
    (v m probeEnergy regulator disorderStrength hbar pMax : ℝ) :
    DiracHilbert →L[ℂ] DiracHilbert :=
  ((disorderStrength * fullAngleMomentumMeasurePrefactor hbar : ℝ) : ℂ) •
    finiteCutoffContinuumBornGreenIntegralOfRegulator v m probeEnergy regulator pMax

/-- Physical-side specialization of the finite-cutoff continuum Born self-energy. -/
noncomputable def finiteCutoffContinuumBornSelfEnergy
    (side : SpectralSide) (v m probeEnergy broadening disorderStrength hbar pMax : ℝ) :
    DiracHilbert →L[ℂ] DiracHilbert :=
  finiteCutoffContinuumBornSelfEnergyOfRegulator
    v m probeEnergy (side.regulator broadening) disorderStrength hbar pMax

/-- Physical-side channel decomposition, retained because it is consumed by downstream transport
calculations. -/
theorem finiteCutoffContinuumBornSelfEnergy_eq
    (side : SpectralSide) (v m probeEnergy broadening disorderStrength hbar pMax : ℝ)
    (hbroadening : broadening ≠ 0) :
    finiteCutoffContinuumBornSelfEnergy
        side v m probeEnergy broadening disorderStrength hbar pMax =
      finiteCutoffContinuumBornSelfEnergyCoefficient .scalar
          side v m probeEnergy broadening disorderStrength hbar pMax • 1 +
        finiteCutoffContinuumBornSelfEnergyCoefficient .z
          side v m probeEnergy broadening disorderStrength hbar pMax • (Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ)) sigmaZ := by
  unfold finiteCutoffContinuumBornSelfEnergy finiteCutoffContinuumBornSelfEnergyOfRegulator
  rw [finiteCutoffContinuumBornGreenIntegralOfRegulator_eq
    v m probeEnergy _ pMax (side.regulator_ne_zero hbroadening), smul_add, smul_smul, smul_smul]
  rfl

/-- Physical-side adjunction, retained for downstream Born-Dyson consumers. -/
theorem star_finiteCutoffContinuumBornSelfEnergy
    (side : SpectralSide)
    (v m probeEnergy broadening disorderStrength hbar pMax : ℝ)
    (hbroadening : broadening ≠ 0) :
    star (finiteCutoffContinuumBornSelfEnergy
      side v m probeEnergy broadening disorderStrength hbar pMax) =
      finiteCutoffContinuumBornSelfEnergy
        side.opposite v m probeEnergy broadening disorderStrength hbar pMax := by
  unfold finiteCutoffContinuumBornSelfEnergy finiteCutoffContinuumBornSelfEnergyOfRegulator
  rw [star_smul, star_finiteCutoffContinuumBornGreenIntegralOfRegulator
    v m probeEnergy _ pMax (side.regulator_ne_zero hbroadening)]
  simp


/-- Explicit full-angle reduction produces exactly the factor `2π` in the finite radial
Born Green integral, before applying the continuum measure and disorder prefactors. -/
theorem finiteCutoffContinuumBornPolarGreenIntegralOfRegulator_eq
    (v m probeEnergy regulator pMax : ℝ) :
    (∫ p in (0 : ℝ)..pMax,
      p • continuumAngularGreenIntegralOfRegulator v m p probeEnergy regulator) =
      (2 * Real.pi) •
        finiteCutoffContinuumBornGreenIntegralOfRegulator
          v m probeEnergy regulator pMax := by
  have hkernel (p : ℝ) :
      p • continuumAngularGreenIntegralOfRegulator v m p probeEnergy regulator =
        (2 * Real.pi) •
          continuumBornRadialGreenKernelOfRegulator v m probeEnergy regulator p := by
    rw [continuumAngularGreenIntegralOfRegulator_eq]
    unfold continuumBornRadialGreenKernelOfRegulator
    module
  unfold finiteCutoffContinuumBornGreenIntegralOfRegulator
  simp_rw [hkernel]
  rw [intervalIntegral.integral_smul]

/-- Common radial denominator integrand at an arbitrary signed regulator, including the polar
Jacobian `p`. -/
noncomputable def continuumBornRadialDenominatorIntegrandOfRegulator
    (v m probeEnergy regulator p : ℝ) : ℂ :=
  massiveDiracRadialDenominatorKernel v p
    (spectralParameterOfRegulator probeEnergy regulator) (m : ℂ)

/-- Finite-cutoff interval integral of the common radial denominator integrand at an arbitrary
signed regulator. -/
noncomputable def finiteCutoffContinuumBornDenominatorIntegralOfRegulator
    (v m probeEnergy regulator pMax : ℝ) : ℂ :=
  ∫ p in (0 : ℝ)..pMax,
    continuumBornRadialDenominatorIntegrandOfRegulator
      v m probeEnergy regulator p

/-- Physical-side common denominator integral. -/
noncomputable def finiteCutoffContinuumBornDenominatorIntegral
    (side : SpectralSide) (v m probeEnergy broadening pMax : ℝ) : ℂ :=
  finiteCutoffContinuumBornDenominatorIntegralOfRegulator
    v m probeEnergy (side.regulator broadening) pMax

/-- Physical-side factorization of either surviving Born self-energy channel. -/
theorem finiteCutoffContinuumBornIntegral_eq_weight_mul_denominatorIntegral
    (channel : BornSelfEnergyChannel) (side : SpectralSide)
    (v m probeEnergy broadening pMax : ℝ) :
    finiteCutoffContinuumBornIntegral channel side v m probeEnergy broadening pMax =
      bornSelfEnergyChannelWeight channel side m probeEnergy broadening *
        finiteCutoffContinuumBornDenominatorIntegral
          side v m probeEnergy broadening pMax := by
  unfold finiteCutoffContinuumBornIntegral finiteCutoffContinuumBornIntegralOfRegulator
    finiteCutoffContinuumBornDenominatorIntegral
    finiteCutoffContinuumBornDenominatorIntegralOfRegulator bornSelfEnergyChannelWeight
  rw [← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro p _
  simp [continuumBornRadialIntegrandOfRegulator, continuumBornRadialDenominatorIntegrandOfRegulator,
    massiveDiracRadialDenominatorKernel, massiveDiracRadialDenominator,
    pauliGreenDenominatorOfRegulator, energySq]
  ring

/-- Channel dependence enters only through the numerator; the measure occurs once. -/
theorem finiteCutoffContinuumBornSelfEnergyCoefficient_eq_denominatorIntegral
    (channel : BornSelfEnergyChannel) (side : SpectralSide)
    (v m probeEnergy broadening disorderStrength hbar pMax : ℝ) :
    finiteCutoffContinuumBornSelfEnergyCoefficient channel side
      v m probeEnergy broadening disorderStrength hbar pMax =
    ((disorderStrength * fullAngleMomentumMeasurePrefactor hbar : ℝ) : ℂ) *
      bornSelfEnergyChannelWeight channel side m probeEnergy broadening *
      finiteCutoffContinuumBornDenominatorIntegral
        side v m probeEnergy broadening pMax := by
  rw [mul_assoc, ← finiteCutoffContinuumBornIntegral_eq_weight_mul_denominatorIntegral]
  rfl

/-- The scalar and z channels share one radial integral, even before taking limits. -/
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

/-- Scalar Born disorder cannot generate a mass term at zero bare mass. -/
@[simp] theorem finiteCutoffContinuumBornSelfEnergyCoefficient_z_zero_mass
    (side : SpectralSide)
    (v probeEnergy broadening disorderStrength hbar pMax : ℝ) :
    finiteCutoffContinuumBornSelfEnergyCoefficient
      .z side v 0 probeEnergy broadening disorderStrength hbar pMax = 0 := by
  rw [finiteCutoffContinuumBornSelfEnergyCoefficient_eq_denominatorIntegral]
  simp [bornSelfEnergyChannelWeight, bornSelfEnergyChannelWeightOfRegulator]

end

end QuantumTheory.Models.MassiveDirac
