import LeanCondensedMatter.QuantumMechanics.SingleParticle.Continuum.SchwartzSchrodinger1D
import LeanCondensedMatter.QuantumMechanics.SingleParticle.Continuum.Hamiltonian.Basic1D
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import LeanCondensedMatter.QuantumMechanics.SingleParticle.Continuum.Continuity.Schwartz1D
import Mathlib.Tactic.FieldSimp
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring

set_option linter.style.header false

/-!
# Local current representations for one-dimensional Schwartz wavefunctions

For a wavefunction and an operator image in Schwartz space, the local real expectation
density is `Re (star ψ * χ)`. In particular, the probability current is the real local
expectation density of the Schrödinger velocity; its charge multiple and usual differential
formula follow from this definition. Real Schwartz densities pair with real test functions by
integration. The weak continuity identity and the vanishing integrated divergence use
Schwartz integration by parts.
-/

namespace QuantumMechanics
namespace SingleParticle
namespace Continuum

noncomputable section

open MeasureTheory
open scoped ENNReal MeasureTheory InnerProductSpace

/-- The standard probability current is integrable for any two square-integrable representatives
of a wavefunction and its first derivative, by the Hilbert-space Hölder estimate. -/
theorem integrable_probabilityCurrentValue1D_of_l2
    (ℏ κ : ℝ) (ψ χ : ContinuumL2Wavefunction1D) :
    Integrable (fun x => probabilityCurrentValue1D ℏ κ (ψ x) (χ x)) volume := by
  have h := Complex.imCLM.integrable_comp (MeasureTheory.L2.integrable_inner (𝕜 := ℂ) ψ χ)
  simpa only [probabilityCurrentValue1D, probabilityCurrentPairingValue, RCLike.inner_apply,
    Complex.imCLM_apply, Complex.star_def] using h.const_mul (2 * κ / ℏ)

/-- A Sobolev wavefunction of order one has an integrable probability current, with its unique
weak derivative as the second argument of the existing pointwise current. -/
theorem integrable_probabilityCurrentValue1D_of_H1
    (ℏ κ : ℝ) (ψ : continuumSobolevDomain1D 1) :
    Integrable (fun x => probabilityCurrentValue1D ℏ κ
      (ψ.val x) (continuumH1Derivative1D ψ x)) volume :=
  integrable_probabilityCurrentValue1D_of_l2 ℏ κ ψ.val (continuumH1Derivative1D ψ)

/-- Real local expectation density `Re (star ψ * χ)` of two complex Schwartz functions. -/
noncomputable def schwartzRealInnerProductDensity1D
    (ψ χ : SchwartzMap ℝ ℂ) : SchwartzMap ℝ ℝ :=
  (SchwartzMap.pairing (ContinuousLinearMap.mul ℝ ℂ)
    (ψ.postcompCLM (Complex.conjCLE : ℂ →L[ℝ] ℂ)) χ).postcompCLM Complex.reCLM

@[simp]
theorem schwartzRealInnerProductDensity1D_apply
    (ψ χ : SchwartzMap ℝ ℂ) (x : ℝ) :
    schwartzRealInnerProductDensity1D ψ χ x = (star (ψ x) * χ x).re :=
  rfl

private theorem velocityScalar_eq
    (ℏ κ : ℝ) (hℏ : ℏ ≠ 0) :
    (2 : ℂ) * (Complex.I / (ℏ : ℂ)) * (-(κ : ℂ)) =
      ((-(2 * κ / ℏ) : ℝ) : ℂ) * Complex.I := by
  simp [div_eq_mul_inv]
  field_simp [hℏ]

/-- The pointwise Schrödinger probability current is the real local expectation of the velocity
operator. -/
theorem probabilityCurrentValue1D_eq_velocityExpectation
    (ℏ κ : ℝ) (ψ ψx : ℂ) :
    probabilityCurrentValue1D ℏ κ ψ ψx =
      (star ψ *
        (((2 : ℂ) * (Complex.I / (ℏ : ℂ)) * (-(κ : ℂ))) * ψx)).re := by
  by_cases hℏ : ℏ = 0
  · subst ℏ
    simp [probabilityCurrentValue1D]
  · rw [velocityScalar_eq ℏ κ hℏ]
    rw [probabilityCurrentValue1D_eq_coordinates]
    simp [Complex.mul_re, Complex.mul_im]
    ring

/-- The probability current is the local real expectation density of the velocity. -/
noncomputable def schwartzProbabilityCurrent1D
    (ℏ κ : ℝ) (ψ : SchwartzMap ℝ ℂ) : SchwartzMap ℝ ℝ :=
  schwartzRealInnerProductDensity1D ψ (SchwartzSchrodinger1D.velocityOperator ℏ κ ψ)

@[simp]
theorem schwartzProbabilityCurrent1D_apply
    (ℏ κ : ℝ) (ψ : SchwartzMap ℝ ℂ) (x : ℝ) :
    schwartzProbabilityCurrent1D ℏ κ ψ x =
      probabilityCurrentValue1D ℏ κ (ψ x) (schwartzSpatialDerivative1D ψ x) := by
  rw [schwartzProbabilityCurrent1D, schwartzRealInnerProductDensity1D_apply]
  simp only [SchwartzSchrodinger1D.velocityOperator, LinearMap.smul_apply]
  exact (probabilityCurrentValue1D_eq_velocityExpectation ℏ κ
    (ψ x) (schwartzSpatialDerivative1D ψ x)).symm

/-- Charge current obtained by scaling the bundled Schwartz probability current by `q`. -/
noncomputable def schwartzChargeCurrent1D
    (q ℏ κ : ℝ) (ψ : SchwartzMap ℝ ℂ) : SchwartzMap ℝ ℝ :=
  q • schwartzProbabilityCurrent1D ℏ κ ψ

@[simp]
theorem schwartzChargeCurrent1D_apply
    (q ℏ κ : ℝ) (ψ : SchwartzMap ℝ ℂ) (x : ℝ) :
    schwartzChargeCurrent1D q ℏ κ ψ x =
      chargeCurrentValue1D q ℏ κ (ψ x) (schwartzSpatialDerivative1D ψ x) := by
  change q * schwartzProbabilityCurrent1D ℏ κ ψ x = _
  exact congrArg (fun j : ℝ => q * j) (schwartzProbabilityCurrent1D_apply ℏ κ ψ x)

/-- Zeroth-order local pairing `j, α ↦ ∫ α(x) j(x) dx` for real Schwartz current densities. -/
noncomputable def schwartzLocalCurrentPairing1D :
    SchwartzMap ℝ ℝ →ₗ[ℝ] SchwartzMap ℝ ℝ →ₗ[ℝ] ℝ :=
  (ContinuousLinearMap.coeLM ℝ).comp
    (((ContinuousLinearMap.llcomp ℝ (SchwartzMap ℝ ℝ) (SchwartzMap ℝ ℝ) ℝ).flip
      (SchwartzMap.integralCLM ℝ volume)).comp
      (SchwartzMap.pairing (ContinuousLinearMap.mul ℝ ℝ).flip))

@[simp]
theorem schwartzLocalCurrentPairing1D_apply
    (current α : SchwartzMap ℝ ℝ) :
    schwartzLocalCurrentPairing1D current α = ∫ x, α x * current x :=
  rfl

/-- Spatial differentiation of the bundled Schwartz probability current gives the standard
probability-current divergence. -/
theorem deriv_schwartzProbabilityCurrent1D
    (ℏ κ : ℝ) (ψ : SchwartzMap ℝ ℂ) (x : ℝ) :
    deriv (schwartzProbabilityCurrent1D ℏ κ ψ) x =
      probabilityCurrentDivergenceValue1D ℏ κ (ψ x)
        (schwartzSpatialSecondDerivative1D ψ x) := by
  change deriv (fun y => schwartzProbabilityCurrent1D ℏ κ ψ y) x = _
  simp_rw [schwartzProbabilityCurrent1D_apply]
  exact (hasDerivAt_probabilityCurrentValue1D ℏ κ
    (hasDerivAt_schwartzSpatialDerivative1D ψ x)
    (hasDerivAt_schwartzSpatialSecondDerivative1D ψ x)).deriv

/-- Whole-space weak Schrödinger continuity for an arbitrary real Schwartz test function.

The right-hand side is exactly the transport functional represented by the bundled local
probability-current density. No separate spatial integrability or boundary assumptions are needed
because both the test and current are Schwartz functions. -/
theorem schrodinger_weak_continuity_wholeSpace_of_schwartz
    (ℏ κ : ℝ) (hℏ : ℏ ≠ 0)
    (test : SchwartzMap ℝ ℝ) (ψ : SchwartzMap ℝ ℂ)
    {ψt : ℝ → ℂ} {potential : ℝ → ℝ}
    (hschrodinger : ∀ x,
      Complex.I * (ℏ : ℂ) * ψt x =
        -(κ : ℂ) * schwartzSpatialSecondDerivative1D ψ x +
          (potential x : ℂ) * ψ x) :
    (∫ x, test x * probabilityDensityTimeDerivativeValue (ψ x) (ψt x)) =
      ∫ x, deriv test x * schwartzProbabilityCurrent1D ℏ κ ψ x := by
  let current := schwartzProbabilityCurrent1D ℏ κ ψ
  have hpointwise : ∀ x,
      probabilityDensityTimeDerivativeValue (ψ x) (ψt x) = -deriv current x := by
    intro x
    have hbalance := probability_continuity_balance_of_schrodinger
      ℏ κ (potential x) (ψ x) (ψt x)
        (schwartzSpatialSecondDerivative1D ψ x) hℏ (hschrodinger x)
    have hcurrent : deriv current x =
        probabilityCurrentDivergenceValue1D ℏ κ (ψ x)
          (schwartzSpatialSecondDerivative1D ψ x) := by
      simpa [current] using deriv_schwartzProbabilityCurrent1D ℏ κ ψ x
    rw [← hcurrent] at hbalance
    linarith
  calc
    (∫ x, test x * probabilityDensityTimeDerivativeValue (ψ x) (ψt x)) =
        ∫ x, -(test x * deriv current x) := by
      apply integral_congr_ae
      filter_upwards with x
      rw [hpointwise x]
      ring
    _ = -(∫ x, test x * deriv current x) := by
      rw [integral_neg]
    _ = ∫ x, deriv test x * current x := by
      rw [SchwartzMap.integral_mul_deriv_eq_neg_deriv_mul test current]
      simp

/-- The probability-current divergence integrates to zero for a Schwartz wavefunction:
the bundled current and its derivative are both integrable on the real line. -/
theorem integral_probabilityCurrentDivergenceValue1D_of_schwartz_eq_zero
    (ℏ κ : ℝ) (ψ : SchwartzMap ℝ ℂ) :
    (∫ x, probabilityCurrentDivergenceValue1D ℏ κ (ψ x)
      (schwartzSpatialSecondDerivative1D ψ x)) = 0 := by
  simp_rw [← deriv_schwartzProbabilityCurrent1D]
  exact MeasureTheory.integral_eq_zero_of_hasDerivAt_of_integrable
    (fun x => (schwartzProbabilityCurrent1D ℏ κ ψ).hasDerivAt x)
    (SchwartzMap.derivCLM ℝ ℝ (schwartzProbabilityCurrent1D ℏ κ ψ)).integrable
    (schwartzProbabilityCurrent1D ℏ κ ψ).integrable

/-- A scalar-potential Schrödinger equation has zero whole-space probability-density rate for a
Schwartz spatial wavefunction. -/
theorem integral_probabilityDensityTimeDerivativeValue_of_schrodinger_schwartz_eq_zero
    (ℏ κ : ℝ) (hℏ : ℏ ≠ 0)
    (ψ : SchwartzMap ℝ ℂ) {ψt : ℝ → ℂ} {potential : ℝ → ℝ}
    (hschrodinger : ∀ x,
      Complex.I * (ℏ : ℂ) * ψt x =
        -(κ : ℂ) * schwartzSpatialSecondDerivative1D ψ x +
          (potential x : ℂ) * ψ x) :
    (∫ x, probabilityDensityTimeDerivativeValue (ψ x) (ψt x)) = 0 := by
  have hpointwise : ∀ x,
      probabilityDensityTimeDerivativeValue (ψ x) (ψt x) =
        -probabilityCurrentDivergenceValue1D ℏ κ (ψ x)
          (schwartzSpatialSecondDerivative1D ψ x) := by
    intro x
    have hbalance := probability_continuity_balance_of_schrodinger
      ℏ κ (potential x) (ψ x) (ψt x)
        (schwartzSpatialSecondDerivative1D ψ x) hℏ (hschrodinger x)
    linarith
  calc
    (∫ x, probabilityDensityTimeDerivativeValue (ψ x) (ψt x)) =
        ∫ x, -probabilityCurrentDivergenceValue1D ℏ κ (ψ x)
          (schwartzSpatialSecondDerivative1D ψ x) := by
      apply integral_congr_ae
      filter_upwards with x
      exact hpointwise x
    _ = -(∫ x, probabilityCurrentDivergenceValue1D ℏ κ (ψ x)
          (schwartzSpatialSecondDerivative1D ψ x)) := by rw [integral_neg]
    _ = 0 := by
      rw [integral_probabilityCurrentDivergenceValue1D_of_schwartz_eq_zero]
      simp

end
end Continuum
end SingleParticle
end QuantumMechanics
