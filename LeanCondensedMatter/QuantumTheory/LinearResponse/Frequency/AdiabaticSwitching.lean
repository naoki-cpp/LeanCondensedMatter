import LeanCondensedMatter.QuantumTheory.LinearResponse.Frequency.Susceptibility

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
Real cosine and sine source profiles are the quadratures of the same complex phase.

See Tokmakoff, *Time-Dependent Quantum Mechanics and Spectroscopy*, §14.1,
for the Fourier–Laplace representation of the causal response function.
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

/-!
### Real harmonic quadratures of the adiabatic phase

At observation time `T`, the complex phase separates into real cosine and sine source
profiles. These representation-independent definitions also fix their observation-time values.
-/

/-- Real cosine quadrature of the normalized adiabatic harmonic source. -/
def adiabaticCosineSource (ω η T s : ℝ) : ℝ :=
  Real.exp (-η * (T - s)) * Real.cos (ω * (T - s))

/-- Real sine quadrature of the normalized adiabatic harmonic source. -/
def adiabaticSineSource (ω η T s : ℝ) : ℝ :=
  Real.exp (-η * (T - s)) * Real.sin (ω * (T - s))

/-- The canonical complex adiabatic phase is the complexification of its two real quadratures. -/
theorem adiabaticFrequencyPhase_eq_cosine_add_I_sine
    (ω η T s : ℝ) :
    adiabaticFrequencyPhase ω η (T - s) =
      (adiabaticCosineSource ω η T s : ℂ) +
        Complex.I * (adiabaticSineSource ω η T s : ℂ) := by
  let τ : ℝ := T - s
  unfold adiabaticFrequencyPhase
  rw [show
    (Complex.I * (ω : ℂ) - (η : ℂ)) * (τ : ℂ) =
      ((-η * τ : ℝ) : ℂ) + ((ω * τ : ℝ) : ℂ) * Complex.I by
        push_cast
        ring]
  rw [Complex.exp_add, ← Complex.ofReal_exp, ← Complex.cos_add_sin_I]
  simp [adiabaticCosineSource, adiabaticSineSource, τ]
  ring

@[simp]
theorem adiabaticCosineSource_at_observation (ω η T : ℝ) :
    adiabaticCosineSource ω η T T = 1 := by
  simp [adiabaticCosineSource]

@[simp]
theorem adiabaticSineSource_at_observation (ω η T : ℝ) :
    adiabaticSineSource ω η T T = 0 := by
  simp [adiabaticSineSource]

/-- The switched oscillatory integrand `exp ((i ω - η) τ) χᴿ_AB(τ)`. -/
noncomputable def adiabaticFrequencySusceptibilityIntegrand
    (expectation : NormalizedFunctional (H →L[ℂ] H))
    (A B : H →L[ℂ] H) (ω η τ : ℝ) : ℂ :=
  adiabaticFrequencyPhase ω η τ *
    retardedTimeDifferenceKernel U hbar expectation A B τ

@[simp]
theorem adiabaticFrequencySusceptibilityIntegrand_eq_zero_of_neg
    (expectation : NormalizedFunctional (H →L[ℂ] H))
    (A B : H →L[ℂ] H) (ω η : ℝ) {τ : ℝ} (hτ : τ < 0) :
    adiabaticFrequencySusceptibilityIntegrand U hbar expectation A B ω η τ = 0 := by
  simp [adiabaticFrequencySusceptibilityIntegrand,
    retardedTimeDifferenceKernel_eq_zero_of_neg U hbar expectation A B hτ]

@[simp]
theorem adiabaticFrequencySusceptibilityIntegrand_zero_frequency
    (expectation : NormalizedFunctional (H →L[ℂ] H))
    (A B : H →L[ℂ] H) (η τ : ℝ) :
    adiabaticFrequencySusceptibilityIntegrand U hbar expectation A B 0 η τ =
      Complex.exp (-(η : ℂ) * (τ : ℂ)) *
        retardedTimeDifferenceKernel U hbar expectation A B τ := by
  simp [adiabaticFrequencySusceptibilityIntegrand]

/-- Explicit assumptions for a physically adiabatic fixed-rate transform. -/
def AdiabaticIntegrable
    (expectation : NormalizedFunctional (H →L[ℂ] H))
    (A B : H →L[ℂ] H) (ω η : ℝ) : Prop :=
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
theorem not_adiabaticIntegrable_zero_rate
    (expectation : NormalizedFunctional (H →L[ℂ] H))
    (A B : H →L[ℂ] H) (ω : ℝ) :
    ¬ AdiabaticIntegrable U hbar expectation A B ω 0 := by
  simp [AdiabaticIntegrable]

/-- Totalized Fourier–Laplace susceptibility, including the unswitched case at zero rate.
Theorems using adiabatic convergence carry `AdiabaticIntegrable` explicitly. -/
noncomputable def adiabaticFrequencyDomainSusceptibility
    (expectation : NormalizedFunctional (H →L[ℂ] H))
    (A B : H →L[ℂ] H) (ω η : ℝ) : ℂ :=
  ∫ τ : ℝ,
    adiabaticFrequencySusceptibilityIntegrand U hbar expectation A B ω η τ

/-- At zero frequency, only the exponential damping remains. -/
theorem adiabaticFrequencyDomainSusceptibility_zero_frequency
    (expectation : NormalizedFunctional (H →L[ℂ] H))
    (A B : H →L[ℂ] H) (η : ℝ) :
    adiabaticFrequencyDomainSusceptibility U hbar expectation A B 0 η =
      ∫ τ : ℝ,
        Complex.exp (-(η : ℂ) * (τ : ℂ)) *
          retardedTimeDifferenceKernel U hbar expectation A B τ := by
  simp [adiabaticFrequencyDomainSusceptibility,
    adiabaticFrequencySusceptibilityIntegrand]

end
end LinearResponse
end QuantumTheory
