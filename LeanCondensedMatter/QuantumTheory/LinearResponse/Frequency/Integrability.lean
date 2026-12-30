import LeanCondensedMatter.QuantumTheory.Dynamics.Free
import LeanCondensedMatter.QuantumTheory.LinearResponse.Frequency.AdiabaticSwitching
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

set_option linter.style.header false

/-!
# Automatic integrability of fixed-rate adiabatic response

For bounded observables, unitary Heisenberg evolution gives a uniform commutator bound.
At fixed `η > 0`, the causal product with `exp ((i ω - η) τ)` is Bochner integrable exactly
when the commutator kernel is almost everywhere strongly measurable on positive lags.
Unitarity alone does not give measurability. Neither a bounded generator nor operator-norm
continuity of observable orbits is assumed.

The limit `η → 0⁺` remains a separate question and is not formed in this module.
-/

namespace QuantumTheory
namespace LinearResponse

open Set MeasureTheory

noncomputable section

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

variable (U : Multiplicative ℝ →* unitary (H →L[ℂ] H)) (hbar : ℝ) [NeZero hbar]

/-- The exponentially damped complex phase is integrable on every right half-line when `η > 0`. -/
theorem integrableOn_adiabaticFrequencyPhase_Ioi
    (ω η c : ℝ) (hη : 0 < η) :
    IntegrableOn (adiabaticFrequencyPhase ω η) (Ioi c) volume :=
  integrableOn_exp_mul_complex_Ioi
    (a := Complex.I * (ω : ℂ) - (η : ℂ)) (by simpa using hη) c

/-- At positive lags the causal factor is one; no stationarity is needed. -/
theorem adiabaticFrequencySusceptibilityIntegrand_eqOn_Ioi
    (expectation : (H →L[ℂ] H) →L[ℂ] ℂ) (A B : H →L[ℂ] H) (ω η : ℝ) :
    EqOn (adiabaticFrequencySusceptibilityIntegrand U hbar expectation A B ω η)
      (fun τ => adiabaticFrequencyPhase ω η τ * commutatorSusceptibility U hbar expectation A B τ 0)
      (Ioi (0 : ℝ)) := by
  intro τ hτ
  rw [adiabaticFrequencySusceptibilityIntegrand,
    retardedSusceptibility_eq_commutatorSusceptibility_of_le
      U hbar expectation A B (le_of_lt hτ)]

/-- At fixed positive switching rate, integrability is equivalent to almost everywhere
strong measurability on positive lags. The exponential never vanishes, so its reciprocal
recovers measurability, not an undamped integrability estimate. See Rostami et al.,
arXiv:2102.04425, Eqs. (12) and (15) for the causal support and Fourier phase. -/
theorem adiabaticIntegrable_iff
    (expectation : (H →L[ℂ] H) →L[ℂ] ℂ) (A B : H →L[ℂ] H) (ω η : ℝ) :
    AdiabaticIntegrable U hbar expectation A B ω η ↔ 0 < η ∧
      AEStronglyMeasurable (fun τ => commutatorSusceptibility U hbar expectation A B τ 0)
        (volume.restrict (Ioi (0 : ℝ))) := by
  have hs : Function.support (adiabaticFrequencySusceptibilityIntegrand U hbar expectation A B ω η)
      ⊆ Ici (0 : ℝ) := fun _ h => le_of_not_gt fun ht =>
    h (adiabaticFrequencySusceptibilityIntegrand_eq_zero_of_neg U hbar expectation A B ω η ht)
  rw [AdiabaticIntegrable, ← integrableOn_iff_integrable_of_support_subset hs,
    integrableOn_Ici_iff_integrableOn_Ioi, integrableOn_congr_fun
      (adiabaticFrequencySusceptibilityIntegrand_eqOn_Ioi U hbar expectation A B ω η)
      measurableSet_Ioi]
  refine and_congr_right fun hη => ⟨fun hf => ?_, fun hm => ?_⟩
  · have hc : Continuous (adiabaticFrequencyPhase ω η) := by unfold adiabaticFrequencyPhase; fun_prop
    have hi := hc.inv₀ (fun _ => Complex.exp_ne_zero _)
    refine (hi.aestronglyMeasurable.mul hf.aestronglyMeasurable).congr ?_
    exact Filter.Eventually.of_forall fun τ => inv_mul_cancel_left₀ (Complex.exp_ne_zero _) _
  · exact (integrableOn_adiabaticFrequencyPhase_Ioi ω η 0 hη).mul_bdd hm
      (Filter.Eventually.of_forall fun τ =>
        norm_commutatorSusceptibility_le U hbar expectation A B τ 0)

/-- At positive switching rate, bounded free dynamics give an integrable
whole-line retarded integrand, without a separate measurability hypothesis. -/
theorem adiabaticIntegrable_of_bounded_pos
    (system : BoundedFreeSystem H) (expectation : (H →L[ℂ] H) →L[ℂ] ℂ)
    (A B : H →L[ℂ] H) (ω η : ℝ) (hη : 0 < η) :
    AdiabaticIntegrable (freePropagatorGroup system) system.hbar expectation A B ω η :=
  (adiabaticIntegrable_iff _ _ _ _ _ _ _).mpr ⟨hη,
    (continuous_commutatorSusceptibility _ _ (t := id) (s := fun _ : ℝ => 0) expectation A B
      (continuous_heisenbergEvolution system A) continuous_const).aestronglyMeasurable⟩

/-- Causality reduces the fixed-rate frequency integrand to the open positive half-line. -/
theorem integral_adiabaticFrequencySusceptibilityIntegrand_eq_Ioi_zero
    (expectation : (H →L[ℂ] H) →L[ℂ] ℂ)
    (A B : H →L[ℂ] H) (omega eta : ℝ)
    (hInt : Integrable (adiabaticFrequencySusceptibilityIntegrand U hbar expectation A B omega eta)) :
    (∫ τ : ℝ,
        adiabaticFrequencySusceptibilityIntegrand U hbar expectation A B omega eta τ) =
      ∫ τ : ℝ in Ioi 0,
        adiabaticFrequencySusceptibilityIntegrand U hbar expectation A B omega eta τ := by
  have hOpen := hInt.integrableOn (s := Ioi 0)
  have hClosed := hInt.integrableOn (s := Ici 0)
  rw [← integral_Ici_eq_integral_Ioi]
  exact (setIntegral_eq_integral_of_forall_compl_eq_zero fun _ h =>
    adiabaticFrequencySusceptibilityIntegrand_eq_zero_of_neg
      U hbar expectation A B omega eta (lt_of_not_ge h)).symm

end
end LinearResponse
end QuantumTheory
