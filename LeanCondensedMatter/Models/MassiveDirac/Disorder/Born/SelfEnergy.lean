import LeanCondensedMatter.Transport.Analysis.ContinuumMeasure
import LeanCondensedMatter.Models.MassiveDirac.Propagator.AngularReduction
import LeanCondensedMatter.Models.MassiveDirac.Disorder.Born.RadialKernel
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.CStarAlgebra.Basic
import Mathlib.Tactic.Ring

set_option linter.style.header false

/-!
# Finite-cutoff continuum Born self-energy

The signed Green kernels and their integrals require `γ ≠ 0`. At nonzero broadening
`η`, the physical channel formulas agree with those integrals at `γ = side.regulator η`.
The physical-side channel formulas extend by zero at `η = 0` for use in one-sided limits.
The boundary values are defined separately.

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

/-- Radial Born integrand for either surviving isotropic self-energy channel at a nonzero signed
regulator, including the `p dp` Jacobian. -/
noncomputable def continuumBornRadialIntegrandOfRegulator
    (channel : BornSelfEnergyChannel)
    (v m probeEnergy regulator : ℝ) (hregulator : regulator ≠ 0) (p : ℝ) : ℂ :=
  have _hden := pauliGreenDenominatorOfRegulator_ne_zero v m p 0 probeEnergy regulator hregulator
  (p : ℂ) * ((pauliGreenDenominatorOfRegulator v m p 0 probeEnergy regulator)⁻¹ *
    bornSelfEnergyChannelWeightOfRegulator channel m probeEnergy regulator)

/-- Operator-valued radial Green kernel at a nonzero signed regulator before continuum disorder
and measure prefactors are applied. -/
noncomputable def continuumBornRadialGreenKernelOfRegulator
    (v m probeEnergy regulator : ℝ) (hregulator : regulator ≠ 0) (p : ℝ) : DiracHilbert →L[ℂ] DiracHilbert :=
  (p : ℂ) • inversionSymmetrizedPauliGreenOperatorOfRegulator
    v m p 0 probeEnergy regulator hregulator

/-- Radial kernel decomposition into the two surviving Pauli channels. -/
private theorem continuumBornRadialGreenKernelOfRegulator_eq
    (v m probeEnergy regulator : ℝ) (hregulator : regulator ≠ 0) :
    continuumBornRadialGreenKernelOfRegulator v m probeEnergy regulator hregulator =
      fun p : ℝ =>
        continuumBornRadialIntegrandOfRegulator .scalar v m probeEnergy regulator hregulator p •
            (1 : DiracHilbert →L[ℂ] DiracHilbert) +
          continuumBornRadialIntegrandOfRegulator .z v m probeEnergy regulator hregulator p •
            (Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ)) InternalSpace.pauliZ := by
  funext p
  rw [continuumBornRadialGreenKernelOfRegulator,
    inversionSymmetrizedPauliGreenOperatorOfRegulator_eq_evenChannels]
  rw [smul_add, smul_smul, smul_smul]
  rfl

/-- Every surviving Born self-energy radial channel is continuous away from zero regulator. -/
theorem continuous_continuumBornRadialIntegrandOfRegulator
    (channel : BornSelfEnergyChannel)
    (v m probeEnergy regulator : ℝ) (hregulator : regulator ≠ 0) :
    Continuous (continuumBornRadialIntegrandOfRegulator
      channel v m probeEnergy regulator hregulator) := by
  have _hn (p : ℝ) := pauliGreenDenominatorOfRegulator_ne_zero v m p 0 probeEnergy regulator hregulator
  exact (Complex.continuous_ofReal.comp continuous_id).mul
    ((continuous_inv_pauliGreenDenominatorOfRegulator_radial
      v m probeEnergy regulator hregulator).mul continuous_const)

/-- The operator-valued radial Born Green kernel is continuous away from zero regulator. -/
theorem continuous_continuumBornRadialGreenKernelOfRegulator
    (v m probeEnergy regulator : ℝ) (hregulator : regulator ≠ 0) :
    Continuous (continuumBornRadialGreenKernelOfRegulator v m probeEnergy regulator hregulator) := by
  rw [continuumBornRadialGreenKernelOfRegulator_eq]
  exact
    ((continuous_continuumBornRadialIntegrandOfRegulator
      .scalar v m probeEnergy regulator hregulator).smul continuous_const).add
      ((continuous_continuumBornRadialIntegrandOfRegulator
        .z v m probeEnergy regulator hregulator).smul continuous_const)

/-- Finite-cutoff radial integral of either surviving Born self-energy channel at a nonzero
signed regulator. -/
noncomputable def finiteCutoffContinuumBornIntegralOfRegulator
    (channel : BornSelfEnergyChannel)
    (v m probeEnergy regulator pMax : ℝ) (hregulator : regulator ≠ 0) : ℂ :=
  have _hi := (continuous_continuumBornRadialIntegrandOfRegulator channel v m probeEnergy regulator
    hregulator).intervalIntegrable (μ := volume) 0 pMax
  ∫ p in (0 : ℝ)..pMax,
    continuumBornRadialIntegrandOfRegulator channel v m probeEnergy regulator hregulator p

/-- Finite-cutoff operator-valued radial Green integral at a nonzero signed regulator before
continuum disorder and measure prefactors. -/
noncomputable def finiteCutoffContinuumBornGreenIntegralOfRegulator
    (v m probeEnergy regulator pMax : ℝ) (hregulator : regulator ≠ 0) :
    DiracHilbert →L[ℂ] DiracHilbert :=
  have _hi := (continuous_continuumBornRadialGreenKernelOfRegulator v m probeEnergy regulator
    hregulator).intervalIntegrable (μ := volume) 0 pMax
  ∫ p in (0 : ℝ)..pMax,
    continuumBornRadialGreenKernelOfRegulator v m probeEnergy regulator hregulator p

/-- The radial denominator is the Cartesian Pauli determinant on the momentum axis. -/
theorem massiveDiracRadialDenominator_eq_pauliGreenDenominatorOfRegulator
    (v m probeEnergy regulator p : ℝ) :
    massiveDiracRadialDenominator v p (spectralParameterOfRegulator probeEnergy regulator) (m : ℂ) =
      pauliGreenDenominatorOfRegulator v m p 0 probeEnergy regulator := by
  simp [massiveDiracRadialDenominator, pauliGreenDenominatorOfRegulator, energySq]
  ring

/-- Radial denominator integrand at a nonzero signed regulator, including the polar Jacobian. -/
noncomputable def continuumBornRadialDenominatorIntegrandOfRegulator
    (v m probeEnergy regulator : ℝ) (hregulator : regulator ≠ 0) (p : ℝ) : ℂ :=
  have _hn := ne_of_eq_of_ne
    (massiveDiracRadialDenominator_eq_pauliGreenDenominatorOfRegulator v m probeEnergy regulator p)
    (pauliGreenDenominatorOfRegulator_ne_zero v m p 0 probeEnergy regulator hregulator)
  (p : ℂ) * (massiveDiracRadialDenominator v p
    (spectralParameterOfRegulator probeEnergy regulator) (m : ℂ))⁻¹

private theorem continuumBornRadialDenominatorIntegrandOfRegulator_eq
    (v m probeEnergy regulator p : ℝ) (hregulator : regulator ≠ 0) :
    have _hn := pauliGreenDenominatorOfRegulator_ne_zero v m p 0 probeEnergy regulator hregulator
    continuumBornRadialDenominatorIntegrandOfRegulator v m probeEnergy regulator hregulator p =
      (p : ℂ) * (pauliGreenDenominatorOfRegulator v m p 0 probeEnergy regulator)⁻¹ := by
  intro hn
  have _hd := ne_of_eq_of_ne
    (massiveDiracRadialDenominator_eq_pauliGreenDenominatorOfRegulator v m probeEnergy regulator p) hn
  simp only [continuumBornRadialDenominatorIntegrandOfRegulator,
    massiveDiracRadialDenominator_eq_pauliGreenDenominatorOfRegulator]

/-- For a nonzero regulator the denominator integrand is a continuous radial resolvent. -/
theorem continuous_continuumBornRadialDenominatorIntegrandOfRegulator
    (v m probeEnergy regulator : ℝ) (hregulator : regulator ≠ 0) :
    Continuous (continuumBornRadialDenominatorIntegrandOfRegulator
      v m probeEnergy regulator hregulator) := by
  have _hn (p : ℝ) := pauliGreenDenominatorOfRegulator_ne_zero v m p 0 probeEnergy regulator hregulator
  exact (Complex.continuous_ofReal.mul
    (continuous_inv_pauliGreenDenominatorOfRegulator_radial v m probeEnergy regulator hregulator)).congr
      (fun p => (continuumBornRadialDenominatorIntegrandOfRegulator_eq v m probeEnergy regulator p hregulator).symm)

/-- Finite-cutoff common radial denominator integral at a nonzero signed regulator. -/
noncomputable def finiteCutoffContinuumBornDenominatorIntegralOfRegulator
    (v m probeEnergy regulator pMax : ℝ) (hregulator : regulator ≠ 0) : ℂ :=
  have _hi := (continuous_continuumBornRadialDenominatorIntegrandOfRegulator
    v m probeEnergy regulator hregulator).intervalIntegrable (μ := volume) 0 pMax
  ∫ p in (0 : ℝ)..pMax,
    continuumBornRadialDenominatorIntegrandOfRegulator v m probeEnergy regulator hregulator p

/-- The physical-side denominator integral is extended by zero at zero broadening.
Its one-sided limit only uses the nonzero branch. -/
noncomputable def finiteCutoffContinuumBornDenominatorIntegral
    (side : SpectralSide) (v m probeEnergy broadening pMax : ℝ) : ℂ :=
  if h : broadening ≠ 0 then
    finiteCutoffContinuumBornDenominatorIntegralOfRegulator
      v m probeEnergy (side.regulator broadening) pMax (side.regulator_ne_zero h)
  else 0

/-- For nonzero broadening the side selects the sign of the regulator. -/
theorem finiteCutoffContinuumBornDenominatorIntegral_eq_ofRegulator
    (side : SpectralSide) (v m probeEnergy broadening pMax : ℝ)
    (hbroadening : broadening ≠ 0) :
    finiteCutoffContinuumBornDenominatorIntegral side v m probeEnergy broadening pMax =
      finiteCutoffContinuumBornDenominatorIntegralOfRegulator
        v m probeEnergy (side.regulator broadening) pMax (side.regulator_ne_zero hbroadening) := by
  rw [finiteCutoffContinuumBornDenominatorIntegral, dite_eq_left hbroadening]

/-- Channel numerator times the common radial denominator integral. At nonzero broadening
`finiteCutoffContinuumBornIntegral_eq_ofRegulator` identifies this product with the convergent
integral of the signed channel kernel. -/
noncomputable def finiteCutoffContinuumBornIntegral
    (channel : BornSelfEnergyChannel) (side : SpectralSide)
    (v m probeEnergy broadening pMax : ℝ) : ℂ :=
  bornSelfEnergyChannelWeight channel side m probeEnergy broadening *
    finiteCutoffContinuumBornDenominatorIntegral side v m probeEnergy broadening pMax

/-- At nonzero broadening the channel factorization agrees with the ordinary convergent integral. -/
theorem finiteCutoffContinuumBornIntegral_eq_ofRegulator
    (channel : BornSelfEnergyChannel) (side : SpectralSide)
    (v m probeEnergy broadening pMax : ℝ) (hbroadening : broadening ≠ 0) :
    finiteCutoffContinuumBornIntegral channel side v m probeEnergy broadening pMax =
      finiteCutoffContinuumBornIntegralOfRegulator channel v m probeEnergy
        (side.regulator broadening) pMax (side.regulator_ne_zero hbroadening) := by
  have hreg := side.regulator_ne_zero hbroadening
  have _hn (p : ℝ) := pauliGreenDenominatorOfRegulator_ne_zero v m p 0 probeEnergy _ hreg
  have _hi := (continuous_continuumBornRadialDenominatorIntegrandOfRegulator v m probeEnergy _ hreg
    ).intervalIntegrable (μ := volume) 0 pMax
  have _hc := (continuous_continuumBornRadialIntegrandOfRegulator channel v m probeEnergy _ hreg
    ).intervalIntegrable (μ := volume) 0 pMax
  unfold finiteCutoffContinuumBornIntegral finiteCutoffContinuumBornIntegralOfRegulator
    bornSelfEnergyChannelWeight
  rw [finiteCutoffContinuumBornDenominatorIntegral_eq_ofRegulator _ _ _ _ _ _ hbroadening]
  unfold finiteCutoffContinuumBornDenominatorIntegralOfRegulator
  dsimp only
  rw [← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro p _
  dsimp only
  rw [continuumBornRadialDenominatorIntegrandOfRegulator_eq v m probeEnergy _ p hreg]
  unfold continuumBornRadialIntegrandOfRegulator
  ring

/-- The nonzero-regulator finite-cutoff operator integral has exactly the `I + σ_z` structure. -/
theorem finiteCutoffContinuumBornGreenIntegralOfRegulator_eq
    (v m probeEnergy regulator pMax : ℝ) (hregulator : regulator ≠ 0) :
    finiteCutoffContinuumBornGreenIntegralOfRegulator v m probeEnergy regulator pMax hregulator =
      finiteCutoffContinuumBornIntegralOfRegulator .scalar
          v m probeEnergy regulator pMax hregulator • 1 +
        finiteCutoffContinuumBornIntegralOfRegulator .z
          v m probeEnergy regulator pMax hregulator • (Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ)) InternalSpace.pauliZ := by
  have hchannelOp (channel : BornSelfEnergyChannel)
      (op : DiracHilbert →L[ℂ] DiracHilbert) :
      IntervalIntegrable
        (fun p : ℝ => continuumBornRadialIntegrandOfRegulator
          channel v m probeEnergy regulator hregulator p • op) volume 0 pMax :=
    ((continuous_continuumBornRadialIntegrandOfRegulator
      channel v m probeEnergy regulator hregulator).smul continuous_const).intervalIntegrable
        0 pMax
  have _hsum := (hchannelOp .scalar 1).add
    (hchannelOp .z ((Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ)) InternalSpace.pauliZ))
  have _hi := (continuous_continuumBornRadialGreenKernelOfRegulator v m probeEnergy regulator
    hregulator).intervalIntegrable (μ := volume) 0 pMax
  unfold finiteCutoffContinuumBornGreenIntegralOfRegulator
  dsimp only
  rw [continuumBornRadialGreenKernelOfRegulator_eq]
  rw [intervalIntegral.integral_add (hchannelOp .scalar 1)
    (hchannelOp .z ((Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ)) InternalSpace.pauliZ))]
  rw [intervalIntegral.integral_smul_const, intervalIntegral.integral_smul_const]
  rfl

private theorem star_finiteCutoffContinuumBornGreenIntegralOfRegulator
    (v m probeEnergy regulator pMax : ℝ) (hregulator : regulator ≠ 0) :
    star (finiteCutoffContinuumBornGreenIntegralOfRegulator
      v m probeEnergy regulator pMax hregulator) =
      finiteCutoffContinuumBornGreenIntegralOfRegulator
        v m probeEnergy (-regulator) pMax (neg_ne_zero.mpr hregulator) := by
  have _hi := (continuous_continuumBornRadialGreenKernelOfRegulator v m probeEnergy regulator
    hregulator).intervalIntegrable (μ := volume) 0 pMax
  have _hneg := (continuous_continuumBornRadialGreenKernelOfRegulator v m probeEnergy (-regulator)
    (neg_ne_zero.mpr hregulator)).intervalIntegrable (μ := volume) 0 pMax
  have hstar : Continuous (fun p : ℝ => (starₗᵢ ℝ).toLinearIsometry
      (continuumBornRadialGreenKernelOfRegulator v m probeEnergy regulator hregulator p)) :=
    (continuous_continuumBornRadialGreenKernelOfRegulator v m probeEnergy regulator hregulator).star
  have _hsi := hstar.intervalIntegrable (μ := volume) 0 pMax
  unfold finiteCutoffContinuumBornGreenIntegralOfRegulator
  refine ((starₗᵢ ℝ).toLinearIsometry.intervalIntegral_comp_comm
    (continuumBornRadialGreenKernelOfRegulator v m probeEnergy regulator hregulator)).symm.trans ?_
  apply intervalIntegral.integral_congr
  intro p _
  change star (continuumBornRadialGreenKernelOfRegulator v m probeEnergy regulator hregulator p) = _
  simp [continuumBornRadialGreenKernelOfRegulator, inversionSymmetrizedPauliGreenOperatorOfRegulator,
    star_pauliGreenOperatorOfRegulator]

/-- Finite-cutoff coefficient of either surviving Born self-energy channel at nonzero signed
regulator. -/
noncomputable def finiteCutoffContinuumBornSelfEnergyCoefficientOfRegulator
    (channel : BornSelfEnergyChannel)
    (v m probeEnergy regulator disorderStrength hbar pMax : ℝ) [NeZero hbar]
    (hregulator : regulator ≠ 0) : ℂ :=
  (((disorderStrength * fullAngleMomentumMeasurePrefactor hbar : ℝ) : ℂ) *
    finiteCutoffContinuumBornIntegralOfRegulator
      channel v m probeEnergy regulator pMax hregulator)

/-- Physical-side finite-cutoff coefficient of either surviving Born self-energy channel. -/
noncomputable def finiteCutoffContinuumBornSelfEnergyCoefficient
    (channel : BornSelfEnergyChannel) (side : SpectralSide)
    (v m probeEnergy broadening disorderStrength hbar pMax : ℝ) [NeZero hbar] : ℂ :=
  ((disorderStrength * fullAngleMomentumMeasurePrefactor hbar : ℝ) : ℂ) *
    finiteCutoffContinuumBornIntegral channel side v m probeEnergy broadening pMax

@[simp] theorem finiteCutoffContinuumBornSelfEnergyCoefficient_zero_disorder
    (channel : BornSelfEnergyChannel) (side : SpectralSide)
    (v m probeEnergy broadening hbar pMax : ℝ) [NeZero hbar] :
    finiteCutoffContinuumBornSelfEnergyCoefficient
      channel side v m probeEnergy broadening 0 hbar pMax = 0 := by
  simp [finiteCutoffContinuumBornSelfEnergyCoefficient]

/-- Finite-cutoff continuum scalar-disorder Born self-energy at a nonzero signed regulator.

`disorderStrength` is a continuum coupling parameter. It is intentionally not identified with the
finite-ensemble `scalarSecondMomentStrength` from `Transport.Disorder.Finite`. -/
noncomputable def finiteCutoffContinuumBornSelfEnergyOfRegulator
    (v m probeEnergy regulator disorderStrength hbar pMax : ℝ) [NeZero hbar]
    (hregulator : regulator ≠ 0) :
    DiracHilbert →L[ℂ] DiracHilbert :=
  ((disorderStrength * fullAngleMomentumMeasurePrefactor hbar : ℝ) : ℂ) •
    finiteCutoffContinuumBornGreenIntegralOfRegulator v m probeEnergy regulator pMax hregulator

/-- Physical-side self-energy assembled from the two isotropic channels.
The next theorem identifies it with the signed operator integral for `η ≠ 0`. -/
noncomputable def finiteCutoffContinuumBornSelfEnergy
    (side : SpectralSide) (v m probeEnergy broadening disorderStrength hbar pMax : ℝ) [NeZero hbar] :
    DiracHilbert →L[ℂ] DiracHilbert :=
  finiteCutoffContinuumBornSelfEnergyCoefficient .scalar
      side v m probeEnergy broadening disorderStrength hbar pMax • 1 +
    finiteCutoffContinuumBornSelfEnergyCoefficient .z
      side v m probeEnergy broadening disorderStrength hbar pMax •
        (Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ)) InternalSpace.pauliZ

/-- At nonzero broadening the physical self-energy equals the integral of the signed Green kernel. -/
theorem finiteCutoffContinuumBornSelfEnergy_eq_ofRegulator
    (side : SpectralSide) (v m probeEnergy broadening disorderStrength hbar pMax : ℝ) [NeZero hbar]
    (hbroadening : broadening ≠ 0) :
    finiteCutoffContinuumBornSelfEnergy side v m probeEnergy broadening disorderStrength hbar pMax =
      finiteCutoffContinuumBornSelfEnergyOfRegulator v m probeEnergy (side.regulator broadening)
        disorderStrength hbar pMax (side.regulator_ne_zero hbroadening) := by
  unfold finiteCutoffContinuumBornSelfEnergy finiteCutoffContinuumBornSelfEnergyOfRegulator
    finiteCutoffContinuumBornSelfEnergyCoefficient
  rw [finiteCutoffContinuumBornGreenIntegralOfRegulator_eq, smul_add, smul_smul, smul_smul,
    finiteCutoffContinuumBornIntegral_eq_ofRegulator .scalar side v m probeEnergy broadening pMax hbroadening,
    finiteCutoffContinuumBornIntegral_eq_ofRegulator .z side v m probeEnergy broadening pMax hbroadening]

/-- Physical-side channel decomposition, retained because it is consumed by downstream transport
calculations. -/
theorem finiteCutoffContinuumBornSelfEnergy_eq
    (side : SpectralSide) (v m probeEnergy broadening disorderStrength hbar pMax : ℝ) [NeZero hbar]
    (_hbroadening : broadening ≠ 0) :
    finiteCutoffContinuumBornSelfEnergy
        side v m probeEnergy broadening disorderStrength hbar pMax =
      finiteCutoffContinuumBornSelfEnergyCoefficient .scalar
          side v m probeEnergy broadening disorderStrength hbar pMax • 1 +
        finiteCutoffContinuumBornSelfEnergyCoefficient .z
          side v m probeEnergy broadening disorderStrength hbar pMax • (Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ)) InternalSpace.pauliZ := by
  rfl

/-- Physical-side adjunction, retained for downstream Born-Dyson consumers. -/
theorem star_finiteCutoffContinuumBornSelfEnergy
    (side : SpectralSide)
    (v m probeEnergy broadening disorderStrength hbar pMax : ℝ) [NeZero hbar]
    (hbroadening : broadening ≠ 0) :
    star (finiteCutoffContinuumBornSelfEnergy
      side v m probeEnergy broadening disorderStrength hbar pMax) =
      finiteCutoffContinuumBornSelfEnergy
        side.opposite v m probeEnergy broadening disorderStrength hbar pMax := by
  rw [finiteCutoffContinuumBornSelfEnergy_eq_ofRegulator
        side v m probeEnergy broadening disorderStrength hbar pMax hbroadening,
      finiteCutoffContinuumBornSelfEnergy_eq_ofRegulator
        side.opposite v m probeEnergy broadening disorderStrength hbar pMax hbroadening]
  unfold finiteCutoffContinuumBornSelfEnergyOfRegulator
  rw [star_smul, star_finiteCutoffContinuumBornGreenIntegralOfRegulator
    v m probeEnergy _ pMax (side.regulator_ne_zero hbroadening)]
  simp


/-- Explicit full-angle reduction produces exactly the factor `2π` in the finite radial
Born Green integral, before applying the continuum measure and disorder prefactors. -/
theorem finiteCutoffContinuumBornPolarGreenIntegralOfRegulator_eq
    (v m probeEnergy regulator pMax : ℝ) (hregulator : regulator ≠ 0) :
    have hkernel (p : ℝ) :
        p • continuumAngularGreenIntegralOfRegulator v m p probeEnergy regulator hregulator =
          (2 * Real.pi) •
            continuumBornRadialGreenKernelOfRegulator v m probeEnergy regulator hregulator p := by
      rw [continuumAngularGreenIntegralOfRegulator_eq]
      unfold continuumBornRadialGreenKernelOfRegulator
      module
    have _hi : IntervalIntegrable
        (fun p : ℝ => p • continuumAngularGreenIntegralOfRegulator v m p probeEnergy regulator hregulator)
        volume 0 pMax := by
      simp_rw [hkernel]
      exact ((continuous_continuumBornRadialGreenKernelOfRegulator v m probeEnergy regulator
        hregulator).const_smul (2 * Real.pi)).intervalIntegrable _ _
    (∫ p in (0 : ℝ)..pMax,
      p • continuumAngularGreenIntegralOfRegulator v m p probeEnergy regulator hregulator) =
      (2 * Real.pi) •
        finiteCutoffContinuumBornGreenIntegralOfRegulator
          v m probeEnergy regulator pMax hregulator := by
  intro hkernel hint
  have hc := continuous_continuumBornRadialGreenKernelOfRegulator v m probeEnergy regulator hregulator
  have _hi := hc.intervalIntegrable (μ := volume) 0 pMax
  have _hsi := (hc.const_smul (2 * Real.pi)).intervalIntegrable (μ := volume) 0 pMax
  unfold finiteCutoffContinuumBornGreenIntegralOfRegulator
  simp_rw [hkernel]
  rw [intervalIntegral.integral_smul]

/-- Physical-side factorization of either surviving Born self-energy channel. -/
theorem finiteCutoffContinuumBornIntegral_eq_weight_mul_denominatorIntegral
    (channel : BornSelfEnergyChannel) (side : SpectralSide)
    (v m probeEnergy broadening pMax : ℝ) :
    finiteCutoffContinuumBornIntegral channel side v m probeEnergy broadening pMax =
      bornSelfEnergyChannelWeight channel side m probeEnergy broadening *
        finiteCutoffContinuumBornDenominatorIntegral
          side v m probeEnergy broadening pMax := by
  rfl

/-- Channel dependence enters only through the numerator; the measure occurs once. -/
theorem finiteCutoffContinuumBornSelfEnergyCoefficient_eq_denominatorIntegral
    (channel : BornSelfEnergyChannel) (side : SpectralSide)
    (v m probeEnergy broadening disorderStrength hbar pMax : ℝ) [NeZero hbar] :
    finiteCutoffContinuumBornSelfEnergyCoefficient channel side
      v m probeEnergy broadening disorderStrength hbar pMax =
    ((disorderStrength * fullAngleMomentumMeasurePrefactor hbar : ℝ) : ℂ) *
      bornSelfEnergyChannelWeight channel side m probeEnergy broadening *
      finiteCutoffContinuumBornDenominatorIntegral
        side v m probeEnergy broadening pMax := by
  rw [mul_assoc]
  rfl

/-- The scalar and z channels share one radial integral, even before taking limits. -/
theorem finiteCutoffContinuumBornSelfEnergyCoefficient_scalar_z_balance
    (side : SpectralSide)
    (v m probeEnergy broadening disorderStrength hbar pMax : ℝ) [NeZero hbar] :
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
    (v probeEnergy broadening disorderStrength hbar pMax : ℝ) [NeZero hbar] :
    finiteCutoffContinuumBornSelfEnergyCoefficient
      .z side v 0 probeEnergy broadening disorderStrength hbar pMax = 0 := by
  rw [finiteCutoffContinuumBornSelfEnergyCoefficient_eq_denominatorIntegral]
  simp [bornSelfEnergyChannelWeight, bornSelfEnergyChannelWeightOfRegulator]

end

end QuantumTheory.Models.MassiveDirac
