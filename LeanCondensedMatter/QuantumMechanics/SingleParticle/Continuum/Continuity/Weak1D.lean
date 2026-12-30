import LeanCondensedMatter.Math.Analysis.ConservationLaw.WeakConservation1D
import LeanCondensedMatter.QuantumMechanics.SingleParticle.Continuum.Probability.Integral1D
import LeanCondensedMatter.QuantumMechanics.SingleParticle.Continuum.Continuity.Scalar1D

set_option linter.style.header false

/-!
# Weak one-dimensional Schrödinger continuity equation

This module supplies the probability-density/current specializations of the generic
one-dimensional weak conservation-law kernel.  The integration-by-parts theorem itself lives under
`Analysis.ConservationLaw.WeakConservation1D` and is independent of quantum mechanics.
-/

namespace QuantumMechanics
namespace SingleParticle
namespace Continuum

noncomputable section

open MeasureTheory Set
open scoped Interval

/-- A test function times a conserved density rate is integrable on the interval
when the test is continuous and the current divergence is integrable. -/
theorem intervalIntegrable_test_mul_rate {a b : ℝ} {test rate divergence : ℝ → ℝ}
    (h : ∀ x ∈ [[a, b]], rate x + divergence x = 0)
    (hi : IntervalIntegrable divergence volume a b)
    (htest : ContinuousOn test [[a, b]]) :
    IntervalIntegrable (fun x => test x * rate x) volume a b :=
  ConservationLaw.intervalIntegrable_density_of_balance
    (ContinuousLinearMap.mul ℝ ℝ) (test := test) h (hi.continuousOn_mul htest)

/-- A supported test localizes the integrability requirement for a weighted density. -/
theorem integrable_test_mul_of_support {a b : ℝ} {test f : ℝ → ℝ}
    (hs : tsupport test ⊆ Ioo a b)
    (hi : IntervalIntegrable (fun x => test x * f x) volume a b) :
    Integrable (fun x => test x * f x) :=
  ConservationLaw.integrable_supported_pair (g := f) (· * ·) zero_mul hs hi

/-- Differentiability of the wavefunction and its spatial derivative ensures
continuity of the probability current on the integration window. -/
theorem intervalIntegrable_probabilityFlux1D (a b ℏ κ : ℝ) (hℏ : ℏ ≠ 0)
    {testDerivative : ℝ → ℝ} {ψ ψx ψxx : ℝ → ℂ}
    (hψ : ∀ x ∈ [[a, b]], HasDerivAt ψ (ψx x) x)
    (hψx : ∀ x ∈ [[a, b]], HasDerivAt ψx (ψxx x) x)
    (hi : IntervalIntegrable testDerivative volume a b) :
    IntervalIntegrable
      (fun x => testDerivative x * probabilityCurrentValue1D ℏ κ hℏ (ψ x) (ψx x)) volume a b :=
  hi.mul_continuousOn (HasDerivAt.continuousOn fun x hx =>
    hasDerivAt_probabilityCurrentValue1D ℏ κ hℏ (hψ x hx) (hψx x hx))

/-- The scalar-potential Schrödinger equation gives the one-dimensional interval weak balance.

The wavefunction derivative hypotheses are stated for complex-valued functions of a real variable. `hcurrentIntegrable` is the remaining spatial integrability assumption needed for
integration by parts.
-/
theorem schrodinger_weak_continuity_interval
    (a b ℏ κ : ℝ) (hℏ : ℏ ≠ 0)
    {test testDerivative : ℝ → ℝ}
    {ψ ψt ψx ψxx : ℝ → ℂ} {potential : ℝ → ℝ}
    (htest : ∀ x ∈ [[a, b]], HasDerivAt test (testDerivative x) x)
    (hψ : ∀ x ∈ [[a, b]],
      HasDerivAt ψ (ψx x) x)
    (hψx : ∀ x ∈ [[a, b]],
      HasDerivAt ψx (ψxx x) x)
    (hschrodinger : ∀ x ∈ [[a, b]],
      Complex.I * (ℏ : ℂ) * ψt x =
        -(κ : ℂ) * ψxx x + (potential x : ℂ) * ψ x)
    (htestIntegrable : IntervalIntegrable testDerivative volume a b)
    (hcurrentIntegrable : IntervalIntegrable
      (fun x => probabilityCurrentDivergenceValue1D ℏ κ hℏ (ψ x) (ψxx x)) volume a b) :
    (∫ x in a..b, test x * probabilityDensityDirectionalDerivativeValue (ψ x) (ψt x)) =
      ConservationLaw.intervalWeakFlux (ContinuousLinearMap.mul ℝ ℝ) a b test testDerivative
        (fun x => probabilityCurrentValue1D ℏ κ hℏ (ψ x) (ψx x))
        (intervalIntegrable_probabilityFlux1D a b ℏ κ hℏ hψ hψx htestIntegrable) := by
  have hbalance (x : ℝ) (hx : x ∈ [[a, b]]) :=
    probability_continuity_balance_of_schrodinger
      ℏ κ (potential x) (ψ x) (ψt x) (ψxx x) hℏ (hschrodinger x hx)
  have _hi := intervalIntegrable_test_mul_rate hbalance hcurrentIntegrable
    (HasDerivAt.continuousOn htest)
  have hcurrent (x : ℝ) (hx : x ∈ [[a, b]]) :=
    hasDerivAt_probabilityCurrentValue1D ℏ κ hℏ (hψ x hx) (hψx x hx)
  exact ConservationLaw.weak_continuity_interval_of_pointwise
    (ContinuousLinearMap.mul ℝ ℝ) (a := a) (b := b)
    (densityTimeDerivative := fun x => probabilityDensityDirectionalDerivativeValue (ψ x) (ψt x))
    hbalance htest hcurrent
    (htestIntegrable.mul_continuousOn (HasDerivAt.continuousOn hcurrent))
    (hcurrentIntegrable.continuousOn_mul (HasDerivAt.continuousOn htest))

end
end Continuum
end SingleParticle
end QuantumMechanics
