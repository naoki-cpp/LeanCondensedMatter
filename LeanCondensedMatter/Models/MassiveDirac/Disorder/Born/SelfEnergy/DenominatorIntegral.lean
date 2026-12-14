import LeanCondensedMatter.Models.MassiveDirac.Disorder.Born.SelfEnergy.Core

/-!
# Common radial denominator integral for continuum Born self-energy

Factorization of the two isotropic Born self-energy channels through a common scalar radial
denominator integral at the signed regulator selected by the spectral side.
-/

set_option linter.style.header false

namespace QuantumTheory.Models.MassiveDirac

noncomputable section

open MeasureTheory
open QuantumTheory.Transport
open scoped Interval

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
  cases channel <;>
    simp [continuumBornRadialIntegrandOfRegulator,
      bornSelfEnergyChannelWeightOfRegulator,
      continuumBornRadialDenominatorIntegrandOfRegulator,
      massiveDiracRadialDenominatorKernel, massiveDiracRadialDenominator,
      pauliGreenScalarCoefficientOfRegulator,
      pauliGreenPauliCoefficientOfRegulator, pauliGreenDenominatorOfRegulator,
      energySq, InternalSpace.pauliAxisComponent] <;>
    ring

end

end QuantumTheory.Models.MassiveDirac
