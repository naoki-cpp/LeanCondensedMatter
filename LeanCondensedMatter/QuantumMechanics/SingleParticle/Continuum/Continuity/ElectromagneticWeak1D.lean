import LeanCondensedMatter.QuantumMechanics.SingleParticle.Continuum.Continuity.Electromagnetic1D
import LeanCondensedMatter.QuantumMechanics.SingleParticle.Continuum.Continuity.CompactSupport1D
import LeanCondensedMatter.Math.Analysis.ConservationLaw.WeakConservation1D
import Mathlib.Tactic.Module

set_option linter.style.header false

/-!
# Weak and smeared gauge-covariant Schrödinger continuity in one dimension

This module connects the pointwise electromagnetic continuity equation to the generic weak,
time-smeared, and compact-support whole-space machinery developed for the scalar-potential theory.
The vector potential and its spatial derivative remain explicit inputs, so no smoothness assumption is
hidden in the current notation. The equation of motion is needed only on the integration window.
The physical local balance and minimally coupled probability current are Eqs. (21.8), (21.11)–(21.12)
in [Feynman, Leighton and Sands, Vol. III, §21–2](https://www.feynmanlectures.caltech.edu/III_21.html#Ch21-S2).
-/

namespace QuantumMechanics
namespace SingleParticle
namespace Continuum

noncomputable section

open MeasureTheory Set
open scoped Interval

/-- The minimally coupled probability current is continuous on the integration
window, so pairing it with the integrable test derivative gives an integrable flux. -/
theorem intervalIntegrable_electromagneticProbabilityFlux1D
    (a b q ℏ mass : ℝ) (hℏ : ℏ ≠ 0) (hmass : mass ≠ 0)
    {testDerivative vectorPotential vectorPotentialDerivative : ℝ → ℝ}
    {ψ ψx ψxx : ℝ → ℂ}
    (hA : ∀ x ∈ [[a, b]], HasDerivAt vectorPotential (vectorPotentialDerivative x) x)
    (hψ : ∀ x ∈ [[a, b]], HasDerivAt ψ (ψx x) x)
    (hψx : ∀ x ∈ [[a, b]], HasDerivAt ψx (ψxx x) x)
    (hi : IntervalIntegrable testDerivative volume a b) :
    IntervalIntegrable (fun x => testDerivative x * electromagneticProbabilityCurrentValue1D
      q ℏ mass hℏ hmass (vectorPotential x) (ψ x) (ψx x)) volume a b :=
  hi.mul_continuousOn (HasDerivAt.continuousOn fun x hx =>
    hasDerivAt_electromagneticProbabilityCurrentValue1D
      q ℏ mass hℏ hmass (hA x hx) (hψ x hx) (hψx x hx))

/-- The minimally coupled Schrödinger equation gives the interval weak probability balance. -/
theorem electromagnetic_schrodinger_weak_continuity_interval
    (a b q ℏ mass : ℝ) (hℏ : ℏ ≠ 0) (hmass : mass ≠ 0)
    {test testDerivative vectorPotential vectorPotentialDerivative : ℝ → ℝ}
    {ψ ψx ψt ψxx : ℝ → ℂ} {scalarPotential : ℝ → ℝ}
    (htest : ∀ x ∈ [[a, b]], HasDerivAt test (testDerivative x) x)
    (hA : ∀ x ∈ [[a, b]],
      HasDerivAt vectorPotential (vectorPotentialDerivative x) x)
    (hψ : ∀ x ∈ [[a, b]], HasDerivAt ψ (ψx x) x)
    (hψx : ∀ x ∈ [[a, b]], HasDerivAt ψx (ψxx x) x)
    (hschrodinger : ∀ x ∈ [[a, b]],
      Complex.I * (ℏ : ℂ) * ψt x =
        minimallyCoupledSchrodingerRhsValue1D
          q ℏ mass hmass (vectorPotential x) (vectorPotentialDerivative x) (scalarPotential x)
          (ψ x) (ψx x) (ψxx x))
    (htestIntegrable : IntervalIntegrable testDerivative volume a b)
    (hcurrentIntegrable : IntervalIntegrable
      (fun x => electromagneticProbabilityCurrentDivergenceValue1D
        q ℏ mass hmass (vectorPotential x) (vectorPotentialDerivative x)
        (ψ x) (ψx x) (ψxx x)) volume a b) :
    (∫ x in a..b, test x * probabilityDensityDirectionalDerivativeValue (ψ x) (ψt x)) =
      ConservationLaw.intervalWeakFlux (ContinuousLinearMap.mul ℝ ℝ) a b test testDerivative
        (fun x => electromagneticProbabilityCurrentValue1D
          q ℏ mass hℏ hmass (vectorPotential x) (ψ x) (ψx x))
        (intervalIntegrable_electromagneticProbabilityFlux1D
          a b q ℏ mass hℏ hmass hA hψ hψx htestIntegrable) := by
  have hbalance (x : ℝ) (hx : x ∈ [[a, b]]) :=
    electromagnetic_probability_continuity_balance_of_schrodinger
      q ℏ mass (vectorPotential x) (vectorPotentialDerivative x) (scalarPotential x)
      (ψ x) (ψt x) (ψx x) (ψxx x) hℏ hmass (hschrodinger x hx)
  have _hi := intervalIntegrable_test_mul_rate hbalance hcurrentIntegrable
    (HasDerivAt.continuousOn htest)
  have hcurrent (x : ℝ) (hx : x ∈ [[a, b]]) :=
    hasDerivAt_electromagneticProbabilityCurrentValue1D
      q ℏ mass hℏ hmass (hA x hx) (hψ x hx) (hψx x hx)
  exact ConservationLaw.weak_continuity_interval_of_pointwise
    (ContinuousLinearMap.mul ℝ ℝ) (a := a) (b := b)
    (densityTimeDerivative := fun x => probabilityDensityDirectionalDerivativeValue (ψ x) (ψt x))
    hbalance htest hcurrent
    (htestIntegrable.mul_continuousOn (HasDerivAt.continuousOn hcurrent))
    (hcurrentIntegrable.continuousOn_mul (HasDerivAt.continuousOn htest))

/-- Each time slice defines a smeared probability density. Local domination and the
electromagnetic Schrödinger equation give its derivative at the evaluation time. -/
theorem hasDerivAt_intervalSmearedProbabilityDensity1D_of_electromagnetic_schrodinger
    (a b t q ℏ mass : ℝ) (hℏ : ℏ ≠ 0) (hmass : mass ≠ 0)
    {s : Set ℝ} {bound test testDerivative vectorPotential vectorPotentialDerivative : ℝ → ℝ}
    {ψ ψt : ℝ → ℝ → ℂ} {ψx ψxx : ℝ → ℂ} {scalarPotential : ℝ → ℝ}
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
    (hA : ∀ x ∈ [[a, b]],
      HasDerivAt vectorPotential (vectorPotentialDerivative x) x)
    (hψ : ∀ x ∈ [[a, b]], HasDerivAt (ψ t) (ψx x) x)
    (hψx : ∀ x ∈ [[a, b]], HasDerivAt ψx (ψxx x) x)
    (hschrodinger : ∀ x ∈ [[a, b]],
      Complex.I * (ℏ : ℂ) * ψt t x =
        minimallyCoupledSchrodingerRhsValue1D
          q ℏ mass hmass (vectorPotential x) (vectorPotentialDerivative x) (scalarPotential x)
          (ψ t x) (ψx x) (ψxx x))
    (htestIntegrable : IntervalIntegrable testDerivative volume a b)
    (hcurrentIntegrable : IntervalIntegrable
      (fun x => electromagneticProbabilityCurrentDivergenceValue1D
        q ℏ mass hmass (vectorPotential x) (vectorPotentialDerivative x)
        (ψ t x) (ψx x) (ψxx x)) volume a b) :
    HasDerivAt
      (fun τ => intervalSmearedProbabilityDensity1D a b test (ψ τ) (hDensityIntegrable τ))
      (ConservationLaw.intervalWeakFlux (ContinuousLinearMap.mul ℝ ℝ) a b test testDerivative
        (fun x => electromagneticProbabilityCurrentValue1D
          q ℏ mass hℏ hmass (vectorPotential x) (ψ t x) (ψx x))
        (intervalIntegrable_electromagneticProbabilityFlux1D
          a b q ℏ mass hℏ hmass hA hψ hψx htestIntegrable)) t := by
  have _hi := intervalIntegrable_test_mul_rate (fun x hx =>
    electromagnetic_probability_continuity_balance_of_schrodinger
      q ℏ mass (vectorPotential x) (vectorPotentialDerivative x) (scalarPotential x)
      (ψ t x) (ψt t x) (ψx x) (ψxx x) hℏ hmass (hschrodinger x hx))
    hcurrentIntegrable (HasDerivAt.continuousOn htest)
  have hdensity := hasDerivAt_intervalSmearedProbabilityDensity1D
    a b t hs hDensityIntegrable hDensityRateMeas hBound hBoundIntegrable
      htime
  have hweak := electromagnetic_schrodinger_weak_continuity_interval
    a b q ℏ mass hℏ hmass htest hA hψ hψx hschrodinger
      htestIntegrable hcurrentIntegrable
  rw [hweak] at hdensity
  exact hdensity

/-- The electromagnetic Schrödinger equation gives whole-space weak continuity against a compactly
supported differentiable test function. -/
theorem electromagnetic_schrodinger_weak_continuity_wholeSpace
    (a b q ℏ mass : ℝ) (hℏ : ℏ ≠ 0) (hmass : mass ≠ 0)
    {test vectorPotential vectorPotentialDerivative : ℝ → ℝ}
    {ψ ψx ψt ψxx : ℝ → ℂ} {scalarPotential : ℝ → ℝ}
    (htestSupport : tsupport test ⊆ Ioo a b)
    (htestDifferentiable : Differentiable ℝ test)
    (hA : ∀ x ∈ [[a, b]],
      HasDerivAt vectorPotential (vectorPotentialDerivative x) x)
    (hψ : ∀ x ∈ [[a, b]], HasDerivAt ψ (ψx x) x)
    (hψx : ∀ x ∈ [[a, b]], HasDerivAt ψx (ψxx x) x)
    (hschrodinger : ∀ x ∈ [[a, b]],
      Complex.I * (ℏ : ℂ) * ψt x =
        minimallyCoupledSchrodingerRhsValue1D
          q ℏ mass hmass (vectorPotential x) (vectorPotentialDerivative x) (scalarPotential x)
          (ψ x) (ψx x) (ψxx x))
    (htestDerivIntegrable : IntervalIntegrable (deriv test) volume a b)
    (hcurrentIntegrable : IntervalIntegrable
      (fun x => electromagneticProbabilityCurrentDivergenceValue1D
        q ℏ mass hmass (vectorPotential x) (vectorPotentialDerivative x)
        (ψ x) (ψx x) (ψxx x)) volume a b) :
    (∫ x, test x * probabilityDensityDirectionalDerivativeValue (ψ x) (ψt x)) =
    (∫ x, deriv test x * electromagneticProbabilityCurrentValue1D
          q ℏ mass hℏ hmass (vectorPotential x) (ψ x) (ψx x)) := by
  have hInterval := electromagnetic_schrodinger_weak_continuity_interval
    a b q ℏ mass hℏ hmass (fun x _ => (htestDifferentiable x).hasDerivAt)
      hA hψ hψx hschrodinger htestDerivIntegrable hcurrentIntegrable
  have hdensity := intervalIntegrable_test_mul_rate (fun x hx =>
    electromagnetic_probability_continuity_balance_of_schrodinger
      q ℏ mass (vectorPotential x) (vectorPotentialDerivative x) (scalarPotential x)
      (ψ x) (ψt x) (ψx x) (ψxx x) hℏ hmass (hschrodinger x hx))
    hcurrentIntegrable htestDifferentiable.continuous.continuousOn
  have hflux := intervalIntegrable_electromagneticProbabilityFlux1D
    a b q ℏ mass hℏ hmass hA hψ hψx htestDerivIntegrable
  have _hρ := integrable_test_mul_of_support htestSupport hdensity
  have _hj := integrable_test_mul_of_support (tsupport_deriv_subset.trans htestSupport) hflux
  exact ConservationLaw.weak_continuity_wholeSpace_of_interval
    (ContinuousLinearMap.mul ℝ ℝ) a b htestSupport htestDifferentiable hdensity hflux hInterval

/-- Under the existing dominated time-differentiation hypotheses, the electromagnetic equation gives
`d/dt ∫ test ρ = ∫ test' j` for a compactly supported spatial test function. -/
theorem hasDerivAt_wholeSpaceSmearedProbabilityDensity1D_of_electromagnetic_schrodinger
    (a b t q ℏ mass : ℝ) (hℏ : ℏ ≠ 0) (hmass : mass ≠ 0)
    {s : Set ℝ} {bound test vectorPotential vectorPotentialDerivative : ℝ → ℝ}
    {ψ ψt : ℝ → ℝ → ℂ} {ψx ψxx : ℝ → ℂ} {scalarPotential : ℝ → ℝ}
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
    (hA : ∀ x ∈ [[a, b]],
      HasDerivAt vectorPotential (vectorPotentialDerivative x) x)
    (hψ : ∀ x ∈ [[a, b]], HasDerivAt (ψ t) (ψx x) x)
    (hψx : ∀ x ∈ [[a, b]], HasDerivAt ψx (ψxx x) x)
    (hschrodinger : ∀ x ∈ [[a, b]],
      Complex.I * (ℏ : ℂ) * ψt t x =
        minimallyCoupledSchrodingerRhsValue1D
          q ℏ mass hmass (vectorPotential x) (vectorPotentialDerivative x) (scalarPotential x)
          (ψ t x) (ψx x) (ψxx x))
    (htestDerivIntegrable : IntervalIntegrable (deriv test) volume a b)
    (hcurrentIntegrable : IntervalIntegrable
      (fun x => electromagneticProbabilityCurrentDivergenceValue1D
        q ℏ mass hmass (vectorPotential x) (vectorPotentialDerivative x)
        (ψ t x) (ψx x) (ψxx x)) volume a b) :
    HasDerivAt
      (fun τ => wholeSpaceSmearedProbabilityDensity1D test (ψ τ)
        (integrable_test_mul_of_support htestSupport (hDensityIntegrable τ)))
      ((∫ x, deriv test x * electromagneticProbabilityCurrentValue1D
          q ℏ mass hℏ hmass (vectorPotential x) (ψ t x) (ψx x))) t := by
  have hInterval :=
    hasDerivAt_intervalSmearedProbabilityDensity1D_of_electromagnetic_schrodinger
      a b t q ℏ mass hℏ hmass hs hDensityIntegrable hDensityRateMeas
      hBound hBoundIntegrable htime
      (fun x _ => (htestDifferentiable x).hasDerivAt)
      hA hψ hψx hschrodinger htestDerivIntegrable hcurrentIntegrable
  have hflux := intervalIntegrable_electromagneticProbabilityFlux1D
    a b q ℏ mass hℏ hmass hA hψ hψx htestDerivIntegrable
  have _hj := integrable_test_mul_of_support (tsupport_deriv_subset.trans htestSupport) hflux
  exact ConservationLaw.hasDerivAt_weak_continuity_wholeSpace_of_interval
    (ContinuousLinearMap.mul ℝ ℝ) a b t
    (density := fun τ x => probabilityDensityValue (ψ τ x))
    htestSupport htestDifferentiable hDensityIntegrable hflux hInterval

end
end Continuum
end SingleParticle
end QuantumMechanics
