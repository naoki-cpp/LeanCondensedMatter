import LeanCondensedMatter.QuantumMechanics.SingleParticle.Continuum.Continuity.Weak1D
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Distribution.SchwartzSpace.Deriv
import Mathlib.Tactic.Module

set_option linter.style.header false

/-!
# Schrödinger continuity for Schwartz spatial wavefunctions

This module specializes the one-dimensional continuum continuity kernel to spatial Schwartz
wavefunctions. The first and second spatial derivatives remain in Schwartz space, which
supplies the spatial differentiability hypotheses of the pointwise and interval-weak continuity
theorems.

Time differentiability and the pointwise Schrödinger equation remain explicit. This keeps the
continuity argument independent of any self-adjoint unbounded-Hamiltonian construction on `L²`.
-/

namespace QuantumMechanics
namespace SingleParticle
namespace Continuum

noncomputable section

open MeasureTheory
open scoped Interval

/-- Pointwise Schrödinger continuity with all spatial differentiability supplied by a Schwartz
wavefunction. Only the time-slice differentiability and pointwise equation of motion remain
explicit. -/
theorem oneDimensional_schrodinger_continuity_of_schwartz
    (ℏ κ potential : ℝ) (hℏ : ℏ ≠ 0)
    {ψTime : ℝ → ℂ} (ψSpace : SchwartzMap ℝ ℂ) {ψt : ℂ} {t x : ℝ}
    (hsame : ψTime t = ψSpace x)
    (htime : HasDerivAt ψTime ψt t)
    (hschrodinger :
      Complex.I * (ℏ : ℂ) * ψt =
        -(κ : ℂ) * SchwartzMap.derivCLM ℂ ℂ (SchwartzMap.derivCLM ℂ ℂ ψSpace) x +
          (potential : ℂ) * ψSpace x) :
    deriv (fun s => probabilityDensityValue (ψTime s)) t +
      deriv (fun y => probabilityCurrentValue1D ℏ κ hℏ (ψSpace y)
        (SchwartzMap.derivCLM ℂ ℂ ψSpace y)) x = 0 := by
  have _hρ := (hasDerivAt_probabilityDensityValue htime).differentiableAt
  have _hj := (hasDerivAt_probabilityCurrentValue1D ℏ κ hℏ
    (SchwartzMap.hasDerivAt ψSpace x)
    (SchwartzMap.hasDerivAt (SchwartzMap.derivCLM ℂ ℂ ψSpace) x)).differentiableAt
  exact oneDimensional_schrodinger_continuity ℏ κ potential hℏ hsame
    htime
    (SchwartzMap.hasDerivAt ψSpace x)
    (SchwartzMap.hasDerivAt (SchwartzMap.derivCLM ℂ ℂ ψSpace) x)
    hschrodinger

/-- Interval weak Schrödinger continuity with all spatial differentiability supplied by a Schwartz
wavefunction. The current-divergence integrability hypothesis remains explicit. -/
theorem schrodinger_weak_continuity_interval_of_schwartz
    (a b ℏ κ : ℝ) (hℏ : ℏ ≠ 0)
    {test testDerivative : ℝ → ℝ}
    (ψ : SchwartzMap ℝ ℂ) {ψt : ℝ → ℂ} {potential : ℝ → ℝ}
    (htest : ∀ x ∈ Set.uIcc a b, HasDerivAt test (testDerivative x) x)
    (hschrodinger : ∀ x ∈ [[a, b]],
      Complex.I * (ℏ : ℂ) * ψt x =
        -(κ : ℂ) * SchwartzMap.derivCLM ℂ ℂ (SchwartzMap.derivCLM ℂ ℂ ψ) x +
          (potential x : ℂ) * ψ x)
    (htestIntegrable : IntervalIntegrable testDerivative volume a b)
    (hcurrentIntegrable : IntervalIntegrable
      (fun x => probabilityCurrentDivergenceValue1D ℏ κ hℏ (ψ x)
        (SchwartzMap.derivCLM ℂ ℂ (SchwartzMap.derivCLM ℂ ℂ ψ) x)) volume a b) :
    (∫ x in a..b, test x * probabilityDensityDirectionalDerivativeValue (ψ x) (ψt x)) =
      ConservationLaw.intervalWeakFlux (ContinuousLinearMap.mul ℝ ℝ) a b test testDerivative
        (fun x => probabilityCurrentValue1D ℏ κ hℏ (ψ x) (SchwartzMap.derivCLM ℂ ℂ ψ x))
        (intervalIntegrable_probabilityFlux1D a b ℏ κ hℏ (fun x _ => SchwartzMap.hasDerivAt ψ x)
          (fun x _ => SchwartzMap.hasDerivAt (SchwartzMap.derivCLM ℂ ℂ ψ) x)
          htestIntegrable) := by
  have _hi := intervalIntegrable_test_mul_rate (fun x hx =>
    probability_continuity_balance_of_schrodinger ℏ κ (potential x) (ψ x) (ψt x)
      (SchwartzMap.derivCLM ℂ ℂ (SchwartzMap.derivCLM ℂ ℂ ψ) x) hℏ (hschrodinger x hx))
    hcurrentIntegrable (HasDerivAt.continuousOn htest)
  exact schrodinger_weak_continuity_interval a b ℏ κ hℏ htest
    (fun x _ => SchwartzMap.hasDerivAt ψ x)
    (fun x _ => SchwartzMap.hasDerivAt (SchwartzMap.derivCLM ℂ ℂ ψ) x)
    hschrodinger htestIntegrable hcurrentIntegrable

end
end Continuum
end SingleParticle
end QuantumMechanics
