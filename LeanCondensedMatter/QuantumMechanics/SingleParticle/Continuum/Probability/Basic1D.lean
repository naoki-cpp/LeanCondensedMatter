import Mathlib.Analysis.Complex.Norm
import Mathlib.Tactic.Ring

set_option linter.style.header false

/-!
# Pointwise probability and current quantities in one dimension

This module owns the dynamics-independent pointwise probability and charge quantities used by both
scalar and gauge-covariant one-particle quantum mechanics.

The canonical scalar quantities are

`ρ(ψ) = |ψ|²`

and

`pairing(ψ, χ) = Im (star ψ * χ)`.

For kinetic coefficient `κ` and `ℏ ≠ 0`, the one-dimensional probability current is

`j = (2κ / ℏ) pairing(ψ, ψₓ)`.

No Schrödinger equation, potential, differentiability hypothesis, or conservation theorem is
introduced here. Coordinate `re` / `im` projections below are intrinsic descriptions of these
physical real-valued quantities, rather than conversions of values already proved real.
-/

namespace QuantumMechanics
namespace SingleParticle
namespace Continuum

noncomputable section

/-- Pointwise probability density `‖ψ‖²`. -/
def probabilityDensityValue (ψ : ℂ) : ℝ :=
  Complex.normSq ψ

/-- The probability density agrees with the squared complex norm. -/
theorem probabilityDensityValue_eq_norm_sq (ψ : ℂ) :
    probabilityDensityValue ψ = ‖ψ‖ ^ 2 := by
  simpa [probabilityDensityValue] using Complex.normSq_eq_norm_sq ψ

/-- Real directional derivative of `|ψ|²` in the direction `dψ`, given by
`2 Re (conj ψ * dψ)`. The direction can be a time or a space derivative;
the chain rule for a differentiable curve is proved in `Continuity.Scalar1D`. -/
def probabilityDensityDirectionalDerivativeValue (ψ dψ : ℂ) : ℝ :=
  2 * (ψ.re * dψ.re + ψ.im * dψ.im)

/-- The canonical real pairing underlying one-dimensional probability currents. -/
def probabilityCurrentPairingValue (ψ χ : ℂ) : ℝ :=
  (star ψ * χ).im

/-- Coordinate expansion of the canonical current pairing. -/
theorem probabilityCurrentPairingValue_eq_coordinates (ψ χ : ℂ) :
    probabilityCurrentPairingValue ψ χ = ψ.re * χ.im - ψ.im * χ.re := by
  simp [probabilityCurrentPairingValue, Complex.mul_im]
  ring

/-- Multiplying both entries of `Im (conj ψ * χ)` by the same unit-modulus phase leaves the pairing
unchanged. -/
theorem probabilityCurrentPairingValue_phase_mul
    (phase ψ χ : ℂ) (hphase : phase.re ^ 2 + phase.im ^ 2 = 1) :
    probabilityCurrentPairingValue (phase * ψ) (phase * χ) =
      probabilityCurrentPairingValue ψ χ := by
  have hnorm : Complex.normSq phase = 1 := by
    simpa only [Complex.normSq_apply, pow_two] using hphase
  have hunit : phase * star phase = 1 := by
    rw [Complex.star_def, Complex.mul_conj, hnorm, Complex.ofReal_one]
  unfold probabilityCurrentPairingValue
  apply congrArg Complex.im
  calc
    star (phase * ψ) * (phase * χ) = (phase * star phase) * (star ψ * χ) := by
      rw [star_mul]
      ring
    _ = star ψ * χ := by rw [hunit, one_mul]

/-- Pointwise one-dimensional probability current for kinetic coefficient `κ`.

This is `(2κ / ℏ) Im (star ψ * ψₓ)`. -/
def probabilityCurrentValue1D (ℏ κ : ℝ) (_hℏ : ℏ ≠ 0) (ψ ψx : ℂ) : ℝ :=
  (2 * κ / ℏ) * probabilityCurrentPairingValue ψ ψx

/-- Coordinate expansion of the one-dimensional probability current. -/
theorem probabilityCurrentValue1D_eq_coordinates
    (ℏ κ : ℝ) (hℏ : ℏ ≠ 0) (ψ ψx : ℂ) :
    probabilityCurrentValue1D ℏ κ hℏ ψ ψx =
      (2 * κ / ℏ) * (ψ.re * ψx.im - ψ.im * ψx.re) := by
  rw [probabilityCurrentValue1D, probabilityCurrentPairingValue_eq_coordinates]

/-- Charge density obtained by multiplying probability density by the particle charge. -/
def chargeDensityValue (q : ℝ) (ψ : ℂ) : ℝ :=
  q * probabilityDensityValue ψ

/-- Charge current obtained by multiplying probability current by the particle charge. -/
def chargeCurrentValue1D (q ℏ κ : ℝ) (hℏ : ℏ ≠ 0) (ψ ψx : ℂ) : ℝ :=
  q * probabilityCurrentValue1D ℏ κ hℏ ψ ψx

end
end Continuum
end SingleParticle
end QuantumMechanics
