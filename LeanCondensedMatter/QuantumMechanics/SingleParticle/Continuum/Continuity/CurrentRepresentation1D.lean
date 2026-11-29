import LeanCondensedMatter.Analysis.ConservationLaw.FluxBalanceLaw
import LeanCondensedMatter.QuantumMechanics.SingleParticle.Continuum.Continuity.Schwartz1D
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring

set_option linter.style.header false

/-!
# Local current representations for one-dimensional Schwartz wavefunctions

This module connects the representation-independent weak-current API to a concrete one-dimensional
continuum realization. Real Schwartz test functions are differentiated by the canonical Schwartz
derivative, and a real Schwartz current density `j` is paired with a test 1-form `α` by

`∫ x, α x * j x`.

Because differentiation, multiplication, and integration are all bundled linear maps on Schwartz
space, this gives an actual `ConservationLaw.LocalCurrentDensityRepresentation` rather than a
pointwise formula carrying separate integrability hypotheses.

The second part bundles the usual Schrödinger probability current and its charge multiple as real
Schwartz current densities, then proves the whole-space weak probability-continuity identity for
arbitrary real Schwartz test functions, and proves the vanishing of the integrated current
divergence and the corresponding total density rate.
-/

namespace QuantumMechanics
namespace SingleParticle
namespace Continuum

noncomputable section

open MeasureTheory

/-- The real Schwartz function representing `Im (star ψ * χ)`. -/
noncomputable def schwartzProbabilityCurrentPairing1D
    (ψ χ : SchwartzMap ℝ ℂ) : SchwartzMap ℝ ℝ :=
  (SchwartzMap.pairing (ContinuousLinearMap.mul ℝ ℂ)
    (ψ.postcompCLM (Complex.conjCLE : ℂ →L[ℝ] ℂ)) χ).postcompCLM Complex.imCLM

@[simp]
theorem schwartzProbabilityCurrentPairing1D_apply
    (ψ χ : SchwartzMap ℝ ℂ) (x : ℝ) :
    schwartzProbabilityCurrentPairing1D ψ χ x =
      probabilityCurrentPairingValue (ψ x) (χ x) :=
  rfl

/-- The standard one-dimensional probability current, bundled as a real Schwartz function. -/
noncomputable def schwartzProbabilityCurrent1D
    (ℏ κ : ℝ) (ψ : SchwartzMap ℝ ℂ) : SchwartzMap ℝ ℝ :=
  (2 * κ / ℏ) •
    schwartzProbabilityCurrentPairing1D ψ (schwartzSpatialDerivative1D ψ)

@[simp]
theorem schwartzProbabilityCurrent1D_apply
    (ℏ κ : ℝ) (ψ : SchwartzMap ℝ ℂ) (x : ℝ) :
    schwartzProbabilityCurrent1D ℏ κ ψ x =
      probabilityCurrentValue1D ℏ κ (ψ x) (schwartzSpatialDerivative1D ψ x) :=
  rfl

/-- Charge current obtained by scaling the bundled Schwartz probability current by `q`. -/
noncomputable def schwartzChargeCurrent1D
    (q ℏ κ : ℝ) (ψ : SchwartzMap ℝ ℂ) : SchwartzMap ℝ ℝ :=
  q • schwartzProbabilityCurrent1D ℏ κ ψ

@[simp]
theorem schwartzChargeCurrent1D_apply
    (q ℏ κ : ℝ) (ψ : SchwartzMap ℝ ℂ) (x : ℝ) :
    schwartzChargeCurrent1D q ℏ κ ψ x =
      chargeCurrentValue1D q ℏ κ (ψ x) (schwartzSpatialDerivative1D ψ x) :=
  rfl

/-- Zeroth-order local pairing `j, α ↦ ∫ α(x) j(x) dx` for real Schwartz current densities. -/
noncomputable def schwartzLocalCurrentPairing1D :
    ConservationLaw.LocalCurrentPairing
      (𝕜 := ℝ)
      (OneForm := SchwartzMap ℝ ℝ)
      (Obs := ℝ)
      (CurrentDensity := SchwartzMap ℝ ℝ) where
  toFun := fun current =>
    ((SchwartzMap.integralCLM ℝ volume).comp
      (SchwartzMap.pairing (ContinuousLinearMap.mul ℝ ℝ).flip current)).toLinearMap
  map_add' := by
    intro j₁ j₂
    ext α
    simp
  map_smul' := by
    intro c j
    ext α
    simp

@[simp]
theorem schwartzLocalCurrentPairing1D_apply
    (current α : SchwartzMap ℝ ℝ) :
    schwartzLocalCurrentPairing1D current α = ∫ x, α x * current x :=
  rfl

/-- The usual Schrödinger probability current is one concrete local current-density
representation. -/
noncomputable def schwartzProbabilityCurrentRepresentation1D
    (ℏ κ : ℝ) (ψ : SchwartzMap ℝ ℂ) :
    ConservationLaw.LocalCurrentDensityRepresentation
      (SchwartzMap.derivCLM ℝ ℝ).toLinearMap
      ((schwartzLocalCurrentPairing1D (schwartzProbabilityCurrent1D ℏ κ ψ)).comp
        (SchwartzMap.derivCLM ℝ ℝ).toLinearMap)
      schwartzLocalCurrentPairing1D :=
  ⟨schwartzProbabilityCurrent1D ℏ κ ψ, rfl⟩

/-- The usual Schrödinger charge current is a local current-density representation obtained by
scaling the probability current by the particle charge. -/
noncomputable def schwartzChargeCurrentRepresentation1D
    (q ℏ κ : ℝ) (ψ : SchwartzMap ℝ ℂ) :
    ConservationLaw.LocalCurrentDensityRepresentation
      (SchwartzMap.derivCLM ℝ ℝ).toLinearMap
      ((schwartzLocalCurrentPairing1D (schwartzChargeCurrent1D q ℏ κ ψ)).comp
        (SchwartzMap.derivCLM ℝ ℝ).toLinearMap)
      schwartzLocalCurrentPairing1D :=
  ⟨schwartzChargeCurrent1D q ℏ κ ψ, rfl⟩

/-- Spatial differentiation of the bundled Schwartz probability current gives the standard
probability-current divergence. -/
theorem deriv_schwartzProbabilityCurrent1D
    (ℏ κ : ℝ) (ψ : SchwartzMap ℝ ℂ) (x : ℝ) :
    deriv (schwartzProbabilityCurrent1D ℏ κ ψ) x =
      probabilityCurrentDivergenceValue1D ℏ κ (ψ x)
        (schwartzSpatialSecondDerivative1D ψ x) := by
  have hcurrent := hasDerivAt_probabilityCurrentValue1D ℏ κ
    (hasDerivAt_schwartzSpatialDerivative1D ψ x)
    (hasDerivAt_schwartzSpatialSecondDerivative1D ψ x)
  calc
    deriv (schwartzProbabilityCurrent1D ℏ κ ψ) x =
        deriv (fun y => probabilityCurrentValue1D ℏ κ (ψ y)
          (schwartzSpatialDerivative1D ψ y)) x := by
      apply congrArg (fun f : ℝ → ℝ => deriv f x)
      funext y
      exact schwartzProbabilityCurrent1D_apply ℏ κ ψ y
    _ = probabilityCurrentDivergenceValue1D ℏ κ (ψ x)
        (schwartzSpatialSecondDerivative1D ψ x) := hcurrent.deriv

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
