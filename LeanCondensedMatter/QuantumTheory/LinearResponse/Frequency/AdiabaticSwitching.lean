import LeanCondensedMatter.QuantumTheory.LinearResponse.Response.RetardedSusceptibility

set_option linter.style.header false

/-!
# Fourier–Laplace susceptibility and adiabatic switching

For complex frequency `z = ω + i η`, represented by its two real coordinates, the phase is
`exp (i z τ) = exp ((i ω - η) τ)`. The susceptibility is the single transform

`χᴿ_AB(ω, η) = ∫ τ : ℝ, exp ((i ω - η) τ) χᴿ_AB(τ)`.

The causal kernel vanishes for negative lag. The transform at `η = 0` is the unswitched
Fourier integral, while `η > 0` supplies exponential damping at positive lag.
The integral is totalized; `AdiabaticIntegrable` requires both positive rate and integrability.
No equality between evaluation at zero rate and the limit `η → 0⁺` is assumed.
The real cosine and sine drives are the real and imaginary parts at lag `T - s`.
Mathlib's `Complex.exp_re` and `Complex.exp_im` give their damped trigonometric forms.

See Tokmakoff, *Time-Dependent Quantum Mechanics and Spectroscopy*, §14.1,
for the one-sided transform and Allen, arXiv:cond-mat/0407777, Eq. (5), for its damping.
Fixing the source time to zero does not impose stationarity on a two-time response.
-/

namespace QuantumTheory
namespace LinearResponse

noncomputable section

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

variable (U : Multiplicative ℝ →* unitary (H →L[ℂ] H)) (hbar : ℝ)

/-- The complex-frequency phase `exp ((i ω - η) τ)`; zero rate is allowed. -/
noncomputable def adiabaticFrequencyPhase (ω η τ : ℝ) : ℂ :=
  Complex.exp ((Complex.I * (ω : ℂ) - (η : ℂ)) * (τ : ℂ))

@[simp]
theorem adiabaticFrequencyPhase_zero_time (ω η : ℝ) :
    adiabaticFrequencyPhase ω η 0 = 1 := by
  simp [adiabaticFrequencyPhase]

@[simp]
theorem adiabaticFrequencyPhase_zero_frequency (η τ : ℝ) :
    adiabaticFrequencyPhase 0 η τ =
      Complex.exp (-(η : ℂ) * (τ : ℂ)) := by
  simp [adiabaticFrequencyPhase]

/-- Cosine quadrature of the normalized drive at source time `s` and observation time `T`. -/
def adiabaticCosineSource (ω η T s : ℝ) : ℝ :=
  (adiabaticFrequencyPhase ω η (T - s)).re

/-- Sine quadrature of the same drive. The lag `T - s` fixes its relative sign. -/
def adiabaticSineSource (ω η T s : ℝ) : ℝ :=
  (adiabaticFrequencyPhase ω η (T - s)).im

@[simp]
theorem adiabaticCosineSource_at_observation (ω η T : ℝ) :
    adiabaticCosineSource ω η T T = 1 := by
  simp [adiabaticCosineSource]

@[simp]
theorem adiabaticSineSource_at_observation (ω η T : ℝ) :
    adiabaticSineSource ω η T T = 0 := by
  simp [adiabaticSineSource]

variable (expectation : NormalizedFunctional (H →L[ℂ] H)) (A B : H →L[ℂ] H)

/-- The switched oscillatory integrand `exp ((i ω - η) τ) χᴿ_AB(τ)`. -/
noncomputable def adiabaticFrequencySusceptibilityIntegrand (ω η τ : ℝ) : ℂ :=
  adiabaticFrequencyPhase ω η τ *
    retardedSusceptibility U hbar expectation A B τ 0

@[simp]
theorem adiabaticFrequencySusceptibilityIntegrand_eq_zero_of_neg (ω η : ℝ) {τ : ℝ} (hτ : τ < 0) :
    adiabaticFrequencySusceptibilityIntegrand U hbar expectation A B ω η τ = 0 := by
  simp [adiabaticFrequencySusceptibilityIntegrand, hτ]

@[simp]
theorem adiabaticFrequencySusceptibilityIntegrand_zero_frequency (η τ : ℝ) :
    adiabaticFrequencySusceptibilityIntegrand U hbar expectation A B 0 η τ =
      Complex.exp (-(η : ℂ) * (τ : ℂ)) *
        retardedSusceptibility U hbar expectation A B τ 0 := by
  simp [adiabaticFrequencySusceptibilityIntegrand]

/-- Explicit assumptions for a physically adiabatic fixed-rate transform. -/
def AdiabaticIntegrable (ω η : ℝ) : Prop :=
  0 < η ∧ MeasureTheory.Integrable
    (adiabaticFrequencySusceptibilityIntegrand U hbar expectation A B ω η)

/-- Integrability of the switched kernel carried by `AdiabaticIntegrable`. -/
theorem AdiabaticIntegrable.integrable
    {expectation : NormalizedFunctional (H →L[ℂ] H)}
    {A B : H →L[ℂ] H} {ω η : ℝ}
    (hInt : AdiabaticIntegrable U hbar expectation A B ω η) :
    MeasureTheory.Integrable
      (adiabaticFrequencySusceptibilityIntegrand U hbar expectation A B ω η) :=
  hInt.2

/-- A zero switching rate is not an adiabatic rate. -/
theorem not_adiabaticIntegrable_zero_rate (ω : ℝ) :
    ¬ AdiabaticIntegrable U hbar expectation A B ω 0 := by
  simp [AdiabaticIntegrable]

/-- Totalized Fourier–Laplace susceptibility, including the unswitched case at zero rate.
Theorems using adiabatic convergence carry `AdiabaticIntegrable` explicitly. -/
noncomputable def adiabaticFrequencyDomainSusceptibility (ω η : ℝ) : ℂ :=
  ∫ τ : ℝ,
    adiabaticFrequencySusceptibilityIntegrand U hbar expectation A B ω η τ

/-- At zero frequency, only the exponential damping remains. -/
theorem adiabaticFrequencyDomainSusceptibility_zero_frequency (η : ℝ) :
    adiabaticFrequencyDomainSusceptibility U hbar expectation A B 0 η =
      ∫ τ : ℝ,
        Complex.exp (-(η : ℂ) * (τ : ℂ)) *
          retardedSusceptibility U hbar expectation A B τ 0 := by
  simp only [adiabaticFrequencyDomainSusceptibility,
    adiabaticFrequencySusceptibilityIntegrand_zero_frequency]

end
end LinearResponse
end QuantumTheory
