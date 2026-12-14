import LeanCondensedMatter.QuantumTheory.LinearResponse.Frequency.AdiabaticSwitching
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

set_option linter.style.header false

/-!
# Automatic integrability of fixed-rate adiabatic response

For bounded observables, free Heisenberg evolution is isometric because it is conjugation by a
unitary propagator. Consequently the retarded commutator kernel is uniformly bounded. Combining
that bound with the exponential factor `exp ((i ω - η) τ)` proves Bochner integrability at every
strictly positive switching rate, provided the scalar causal kernel is measurable. No bounded
generator or operator-norm continuity of observable orbits is assumed. The measurable-kernel
hypothesis is separate from the uniform bound and is not supplied by unitarity alone.

The limit `η → 0⁺` remains a separate question and is not formed in this module.
-/

namespace QuantumTheory
namespace LinearResponse

open Set MeasureTheory

noncomputable section

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

variable (U : Multiplicative ℝ →* unitary (H →L[ℂ] H)) (hbar : ℝ)

private theorem retardedTimeDifferenceKernel_eq_indicator
    (expectation : NormalizedFunctional (H →L[ℂ] H)) (A B : H →L[ℂ] H) :
    retardedTimeDifferenceKernel U hbar expectation A B =
      (Ici (0 : ℝ)).indicator (fun τ => commutatorSusceptibility U hbar expectation A B τ 0) := by
  funext τ
  simp only [indicator, mem_Ici, retardedTimeDifferenceKernel, retardedSusceptibility]

/-- The causal extension of a measurable scalar commutator kernel is measurable. -/
theorem measurable_retardedTimeDifferenceKernel
    (expectation : NormalizedFunctional (H →L[ℂ] H))
    (A B : H →L[ℂ] H)
    (hcomm : Measurable (fun τ : ℝ =>
      commutatorSusceptibility U hbar expectation A B τ 0)) :
    Measurable (retardedTimeDifferenceKernel U hbar expectation A B) := by
  rw [retardedTimeDifferenceKernel_eq_indicator]
  exact hcomm.indicator measurableSet_Ici

/-- A uniform scalar bound for the causal bounded-operator kernel. -/
noncomputable def retardedTimeDifferenceKernelNormBound
    (expectation : NormalizedFunctional (H →L[ℂ] H))
    (A B : H →L[ℂ] H) : ℝ :=
  ‖Complex.I / (hbar : ℂ)‖ *
    ‖expectation.toContinuousLinearMap‖ *
      (2 * ‖A‖ * ‖B‖)

/-- Uniform norm control of the causal retarded kernel. -/
theorem norm_retardedTimeDifferenceKernel_le
    (expectation : NormalizedFunctional (H →L[ℂ] H))
    (A B : H →L[ℂ] H) (τ : ℝ) :
    ‖retardedTimeDifferenceKernel U hbar expectation A B τ‖ ≤
      retardedTimeDifferenceKernelNormBound hbar expectation A B := by
  rw [retardedTimeDifferenceKernel_eq_indicator]
  exact (norm_indicator_le_norm_self _ _).trans
    (norm_commutatorSusceptibility_le U hbar expectation A B τ 0)

/-- The exponentially damped complex phase is integrable on every right half-line when `η > 0`. -/
theorem integrableOn_adiabaticFrequencyPhase_Ioi
    (ω η c : ℝ) (hη : 0 < η) :
    IntegrableOn (adiabaticFrequencyPhase ω η) (Ioi c) volume :=
  integrableOn_exp_mul_complex_Ioi
    (a := Complex.I * (ω : ℂ) - (η : ℂ)) (by simpa using hη) c

private theorem adiabaticFrequencySusceptibilityIntegrand_eq_indicator
    (expectation : NormalizedFunctional (H →L[ℂ] H))
    (A B : H →L[ℂ] H) (omega eta : ℝ) :
    adiabaticFrequencySusceptibilityIntegrand U hbar expectation A B omega eta =
      (Ici (0 : ℝ)).indicator
        (adiabaticFrequencySusceptibilityIntegrand U hbar expectation A B omega eta) := by
  symm
  apply Set.indicator_eq_self.mpr
  intro τ hτ
  by_contra hneg
  exact hτ (adiabaticFrequencySusceptibilityIntegrand_eq_zero_of_neg
    U hbar expectation A B omega eta (lt_of_not_ge hneg))

/-- A measurable scalar kernel of bounded observables is integrable at positive switching rate. -/
theorem adiabaticIntegrable_of_pos
    (expectation : NormalizedFunctional (H →L[ℂ] H))
    (A B : H →L[ℂ] H) (ω η : ℝ) (hη : 0 < η)
    (hMeas : Measurable (retardedTimeDifferenceKernel U hbar expectation A B)) :
    AdiabaticIntegrable U hbar expectation A B ω η := by
  refine ⟨hη, ?_⟩
  rw [adiabaticFrequencySusceptibilityIntegrand_eq_indicator,
    integrable_indicator_iff measurableSet_Ici, integrableOn_Ici_iff_integrableOn_Ioi]
  exact (integrableOn_adiabaticFrequencyPhase_Ioi ω η 0 hη).mul_bdd hMeas.aestronglyMeasurable
    (Filter.Eventually.of_forall (norm_retardedTimeDifferenceKernel_le U hbar expectation A B))

/-- Causality reduces the fixed-rate frequency integrand to the open positive half-line. -/
theorem integral_adiabaticFrequencySusceptibilityIntegrand_eq_Ioi_zero
    (expectation : NormalizedFunctional (H →L[ℂ] H))
    (A B : H →L[ℂ] H) (omega eta : ℝ) :
    (∫ τ : ℝ,
        adiabaticFrequencySusceptibilityIntegrand U hbar expectation A B omega eta τ) =
      ∫ τ : ℝ in Ioi 0,
        adiabaticFrequencySusceptibilityIntegrand U hbar expectation A B omega eta τ := by
  rw [← integral_Ici_eq_integral_Ioi, ← integral_indicator measurableSet_Ici,
    ← adiabaticFrequencySusceptibilityIntegrand_eq_indicator U hbar expectation A B omega eta]

end
end LinearResponse
end QuantumTheory
