import LeanCondensedMatter.QuantumMechanics.SingleParticle.Continuum.Continuity.Weak1D
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral

set_option linter.style.header false

/-!
# Time-dependent smeared one-dimensional Schrödinger continuity

Under explicit local dominated-derivative hypotheses, the time derivative can be passed through the
spatial interval integral defining a smeared probability density. Combining this differentiation
result with the weak one-dimensional Schrödinger continuity equation yields a genuine
time-derivative identity for the smeared density.

The domination, measurability, and interval-integrability assumptions remain explicit. No `L²`
Hamiltonian, Sobolev-domain, or unbounded-operator assertion is introduced here.
-/

namespace QuantumMechanics
namespace SingleParticle
namespace Continuum

noncomputable section

open MeasureTheory Set
open scoped Interval

/-- Differentiate a spatially smeared probability density with respect to time.

The time-dependent wavefunction is `ψ : ℝ → ℝ → ℂ`, with `ψt` supplying its pointwise time
derivative. Every time slice has an integrable weighted density so the curve is defined for
all times. The derivative bound is needed only on a neighborhood of the evaluation time. -/
theorem hasDerivAt_intervalSmearedProbabilityDensity1D
    (a b t : ℝ)
    {s : Set ℝ} {bound test : ℝ → ℝ}
    {ψ ψt : ℝ → ℝ → ℂ}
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
      HasDerivAt (fun u => ψ u x) (ψt τ x) τ) :
    HasDerivAt
      (fun τ => intervalSmearedProbabilityDensity1D a b test (ψ τ) (hDensityIntegrable τ))
      ((∫ x in a..b, test x * probabilityDensityDirectionalDerivativeValue (ψ t x) (ψt t x))) t := by
  have h := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun τ x => test x * probabilityDensityValue (ψ τ x))
    (F' := fun τ x => test x * probabilityDensityDirectionalDerivativeValue (ψ τ x) (ψt τ x))
    hs (Filter.Eventually.of_forall fun τ =>
      (hDensityIntegrable τ).aestronglyMeasurable_restrict_uIoc)
    (hDensityIntegrable t) hDensityRateMeas
    (Filter.Eventually.of_forall hBound) hBoundIntegrable
    (Filter.Eventually.of_forall fun x hx τ hτ =>
      (hasDerivAt_probabilityDensityValue (htime x hx τ hτ)).const_mul (test x))
  have _hi := h.1
  exact h.2

/-- The scalar-potential Schrödinger equation gives the time derivative of the spatially smeared
probability density.

The conclusion is

`d/dt ∫ test * ρ = ∫ test' * j - (test(b)j(b) - test(a)j(a))`.

Time differentiation under the integral uses the explicit dominated-derivative hypotheses;
the spatial current term follows from the interval weak continuity theorem. -/
theorem hasDerivAt_intervalSmearedProbabilityDensity1D_of_schrodinger
    (a b t ℏ κ : ℝ) (hℏ : ℏ ≠ 0)
    {s : Set ℝ} {bound test testDerivative : ℝ → ℝ}
    {ψ ψt : ℝ → ℝ → ℂ} {ψx ψxx : ℝ → ℂ} {potential : ℝ → ℝ}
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
    (htest : ∀ x ∈ [[a, b]], HasDerivAt test (testDerivative x) x)
    (hψ : ∀ x ∈ [[a, b]], HasDerivAt (ψ t) (ψx x) x)
    (hψx : ∀ x ∈ [[a, b]], HasDerivAt ψx (ψxx x) x)
    (hschrodinger : ∀ x ∈ [[a, b]],
      Complex.I * (ℏ : ℂ) * ψt t x =
        -(κ : ℂ) * ψxx x + (potential x : ℂ) * ψ t x)
    (htestIntegrable : IntervalIntegrable testDerivative volume a b)
    (hcurrentIntegrable : IntervalIntegrable
      (fun x => probabilityCurrentDivergenceValue1D ℏ κ hℏ (ψ t x) (ψxx x)) volume a b) :
    HasDerivAt
      (fun τ => intervalSmearedProbabilityDensity1D a b test (ψ τ) (hDensityIntegrable τ))
      (ConservationLaw.intervalWeakFlux (ContinuousLinearMap.mul ℝ ℝ) a b test testDerivative
        (fun x => probabilityCurrentValue1D ℏ κ hℏ (ψ t x) (ψx x))
        (intervalIntegrable_probabilityFlux1D a b ℏ κ hℏ hψ hψx htestIntegrable)) t := by
  have _hi := intervalIntegrable_test_mul_rate (fun x hx =>
    probability_continuity_balance_of_schrodinger
      ℏ κ (potential x) (ψ t x) (ψt t x) (ψxx x) hℏ (hschrodinger x hx))
    hcurrentIntegrable (HasDerivAt.continuousOn htest)
  have hdensity := hasDerivAt_intervalSmearedProbabilityDensity1D
    a b t hs hDensityIntegrable hDensityRateMeas hBound hBoundIntegrable
      htime
  have hweak := schrodinger_weak_continuity_interval
    a b ℏ κ hℏ htest hψ hψx hschrodinger
      htestIntegrable hcurrentIntegrable
  rw [hweak] at hdensity
  exact hdensity

end
end Continuum
end SingleParticle
end QuantumMechanics
