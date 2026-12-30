import LeanCondensedMatter.QuantumMechanics.SingleParticle.Continuum.Probability.Basic1D
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

set_option linter.style.header false

/-!
# Integrated probability quantities in one dimension

This module owns the probability- and charge-density integrals used by both the continuity-equation
and operator-theoretic developments. The definitions depend only on the pointwise probability
foundation, not on Schrödinger dynamics, dominated differentiation, or any particular conservation
theorem.
-/

namespace QuantumMechanics
namespace SingleParticle
namespace Continuum

noncomputable section

open MeasureTheory
open scoped Interval

/-- Probability density smeared against a real spatial test function on an interval. -/
def intervalSmearedProbabilityDensity1D
    (a b : ℝ) (test : ℝ → ℝ) (ψ : ℝ → ℂ)
    (_hi : IntervalIntegrable (fun x => test x * probabilityDensityValue (ψ x)) volume a b) : ℝ :=
  ∫ x in a..b, test x * probabilityDensityValue (ψ x)

/-- Probability density smeared against a real spatial test function over all of one-dimensional
space. -/
def wholeSpaceSmearedProbabilityDensity1D
    (test : ℝ → ℝ) (ψ : ℝ → ℂ)
    (_hi : Integrable (fun x => test x * probabilityDensityValue (ψ x))) : ℝ :=
  ∫ x, test x * probabilityDensityValue (ψ x)

/-- Charge density smeared against a real spatial test function over all of one-dimensional space. -/
def wholeSpaceSmearedChargeDensity1D
    (q : ℝ) (test : ℝ → ℝ) (ψ : ℝ → ℂ)
    (_hi : Integrable (fun x => test x * chargeDensityValue q (ψ x))) : ℝ :=
  ∫ x, test x * chargeDensityValue q (ψ x)

/-- Smearing a probability density with an integrable weight also yields a
well-defined smeared charge density. -/
theorem integrable_test_mul_chargeDensityValue (q : ℝ) {test : ℝ → ℝ} {ψ : ℝ → ℂ}
    (hi : Integrable (fun x => test x * probabilityDensityValue (ψ x))) :
    Integrable (fun x => test x * chargeDensityValue q (ψ x)) := by
  simpa only [chargeDensityValue, mul_left_comm _ q] using hi.const_mul q

/-- Smeared charge density is the particle charge times smeared probability density. -/
theorem wholeSpaceSmearedChargeDensity1D_eq_charge_mul_probability
    (q : ℝ) (test : ℝ → ℝ) (ψ : ℝ → ℂ)
    (hi : Integrable (fun x => test x * probabilityDensityValue (ψ x))) :
    wholeSpaceSmearedChargeDensity1D q test ψ (integrable_test_mul_chargeDensityValue q hi) =
      q * wholeSpaceSmearedProbabilityDensity1D test ψ hi := by
  have _hq := hi.const_mul q
  simp only [wholeSpaceSmearedChargeDensity1D, wholeSpaceSmearedProbabilityDensity1D,
    chargeDensityValue, mul_left_comm _ q, integral_const_mul]

/-- Square integrability of a wavefunction gives an integrable Born density. -/
theorem integrable_probabilityDensityValue {ψ : ℝ → ℂ} (hψ : MemLp ψ 2 volume) :
    Integrable (fun x => probabilityDensityValue (ψ x)) := by
  simpa only [probabilityDensityValue_eq_norm_sq] using
    (memLp_two_iff_integrable_sq_norm hψ.aestronglyMeasurable).mp hψ

/-- Total probability for a wavefunction with integrable Born density. -/
def totalProbability1D (ψ : ℝ → ℂ) (_hi : Integrable (fun x => probabilityDensityValue (ψ x))) : ℝ :=
  ∫ x, probabilityDensityValue (ψ x)

end
end Continuum
end SingleParticle
end QuantumMechanics
