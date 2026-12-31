import LeanCondensedMatter.QuantumMechanics.SingleParticle.Continuum.Continuity.Smeared1D
import LeanCondensedMatter.Math.Analysis.Calculus.CompactSupportInterval
import LeanCondensedMatter.Math.Analysis.ConservationLaw.WeakConservation1D
import LeanCondensedMatter.QuantumMechanics.SingleParticle.Continuum.Probability.Integral1D
import Mathlib.Analysis.Calculus.Deriv.Support
import Mathlib.Tactic.Module

set_option linter.style.header false

/-!
# Compactly supported whole-space Schrödinger continuity in one dimension

This module turns the interval weak and smeared continuity theorems into whole-space statements for
a test function whose topological support lies strictly inside a finite interval. The strict support
window makes both endpoint values vanish and lets Mathlib's interval-integral support theorem identify
the interval pairings with their integrals over all of `ℝ`. Interval integrability of each
weighted density and flux gives integrability on the line by the same support condition.

The time-differentiation hypotheses remain the explicit dominated-convergence assumptions from the
preceding smeared layer. No `L²` Hamiltonian or unbounded-operator claim is introduced here.
-/

namespace QuantumMechanics
namespace SingleParticle
namespace Continuum

noncomputable section

open MeasureTheory Set
open scoped Interval

/-- The scalar-potential Schrödinger equation gives the whole-space weak continuity identity against
a differentiable compactly supported test function. -/
theorem schrodinger_weak_continuity_wholeSpace
    (a b ℏ κ : ℝ) (hℏ : ℏ ≠ 0)
    {test : ℝ → ℝ} {ψ ψx ψt ψxx : ℝ → ℂ} {potential : ℝ → ℝ}
    (htestSupport : tsupport test ⊆ Ioo a b)
    (htestDifferentiable : Differentiable ℝ test)
    (hψ : ∀ x ∈ [[a, b]], HasDerivAt ψ (ψx x) x)
    (hψx : ∀ x ∈ [[a, b]], HasDerivAt ψx (ψxx x) x)
    (hschrodinger : ∀ x ∈ [[a, b]],
      Complex.I * (ℏ : ℂ) * ψt x =
        -(κ : ℂ) * ψxx x + (potential x : ℂ) * ψ x)
    (htestDerivIntegrable : IntervalIntegrable (deriv test) volume a b)
    (hcurrentIntegrable : IntervalIntegrable
      (fun x => probabilityCurrentDivergenceValue1D ℏ κ hℏ (ψ x) (ψxx x)) volume a b) :
    (∫ x, test x * probabilityDensityDirectionalDerivativeValue (ψ x) (ψt x)) =
      (∫ x, deriv test x * probabilityCurrentValue1D ℏ κ hℏ (ψ x) (ψx x)) := by
  have hInterval := schrodinger_weak_continuity_interval
    a b ℏ κ hℏ (fun x _ => (htestDifferentiable x).hasDerivAt)
      hψ hψx hschrodinger htestDerivIntegrable hcurrentIntegrable
  have hdensity := intervalIntegrable_test_mul_rate (fun x hx =>
    probability_continuity_balance_of_schrodinger
      ℏ κ (potential x) (ψ x) (ψt x) (ψxx x) hℏ (hschrodinger x hx))
    hcurrentIntegrable htestDifferentiable.continuous.continuousOn
  have hflux := intervalIntegrable_probabilityFlux1D a b ℏ κ hℏ hψ hψx htestDerivIntegrable
  have _hρ := integrable_test_mul_of_support htestSupport hdensity
  have _hj := integrable_test_mul_of_support (tsupport_deriv_subset.trans htestSupport) hflux
  exact ConservationLaw.weak_continuity_wholeSpace_of_interval
    (ContinuousLinearMap.mul ℝ ℝ) a b htestSupport htestDifferentiable hdensity hflux hInterval

/-- Under the explicit dominated time-differentiation hypotheses, the scalar-potential Schrödinger
equation gives the derivative of the whole-space compactly supported smeared density:

`d/dt ∫ test * ρ = ∫ (deriv test) * j`.

The support condition is stated as `tsupport test ⊆ Ioo a b`, making the compact support window and
the disappearance of the boundary current explicit at the theorem boundary. -/
theorem hasDerivAt_wholeSpaceSmearedProbabilityDensity1D_of_schrodinger
    (a b t ℏ κ : ℝ) (hℏ : ℏ ≠ 0)
    {s : Set ℝ} {bound test : ℝ → ℝ}
    {ψ ψt : ℝ → ℝ → ℂ} {ψx ψxx : ℝ → ℂ} {potential : ℝ → ℝ}
    (htestSupport : tsupport test ⊆ Ioo a b)
    (htestDifferentiable : Differentiable ℝ test)
    (hs : s ∈ nhds t)
    (hDensityIntegrable : ∀ τ, IntervalIntegrable
      (fun x => test x * probabilityDensityValue (ψ τ x)) volume a b)
    (hDensityRateMeas : AEStronglyMeasurable
      (fun x => test x * probabilityDensityDirectionalDerivativeValue (ψ t x) (ψt t x))
      (volume.restrict (uIoc a b)))
    (hBound : ∀ x ∈ uIoc a b, ∀ τ ∈ s,
      ‖test x * probabilityDensityDirectionalDerivativeValue (ψ τ x) (ψt τ x)‖ ≤ bound x)
    (hBoundIntegrable : IntervalIntegrable bound volume a b)
    (htime : ∀ x ∈ uIoc a b, ∀ τ ∈ s,
      HasDerivAt (fun u => ψ u x) (ψt τ x) τ)
    (hψ : ∀ x ∈ [[a, b]], HasDerivAt (ψ t) (ψx x) x)
    (hψx : ∀ x ∈ [[a, b]], HasDerivAt ψx (ψxx x) x)
    (hschrodinger : ∀ x ∈ [[a, b]],
      Complex.I * (ℏ : ℂ) * ψt t x =
        -(κ : ℂ) * ψxx x + (potential x : ℂ) * ψ t x)
    (htestDerivIntegrable : IntervalIntegrable (deriv test) volume a b)
    (hcurrentIntegrable : IntervalIntegrable
      (fun x => probabilityCurrentDivergenceValue1D ℏ κ hℏ (ψ t x) (ψxx x)) volume a b) :
    HasDerivAt
      (fun τ => wholeSpaceSmearedProbabilityDensity1D test (ψ τ)
        (integrable_test_mul_of_support htestSupport (hDensityIntegrable τ)))
      ((∫ x, deriv test x * probabilityCurrentValue1D ℏ κ hℏ (ψ t x) (ψx x))) t := by
  have hInterval := hasDerivAt_intervalSmearedProbabilityDensity1D_of_schrodinger
    a b t ℏ κ hℏ hs hDensityIntegrable hDensityRateMeas hBound
      hBoundIntegrable htime (fun x _ => (htestDifferentiable x).hasDerivAt)
      hψ hψx hschrodinger htestDerivIntegrable hcurrentIntegrable
  have hflux := intervalIntegrable_probabilityFlux1D a b ℏ κ hℏ hψ hψx htestDerivIntegrable
  have _hj := integrable_test_mul_of_support (tsupport_deriv_subset.trans htestSupport) hflux
  exact ConservationLaw.hasDerivAt_weak_continuity_wholeSpace_of_interval
    (ContinuousLinearMap.mul ℝ ℝ) a b t
    (density := fun τ x => probabilityDensityValue (ψ τ x))
    htestSupport htestDifferentiable hDensityIntegrable hflux hInterval

end
end Continuum
end SingleParticle
end QuantumMechanics
