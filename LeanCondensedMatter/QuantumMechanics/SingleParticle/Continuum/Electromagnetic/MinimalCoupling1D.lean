import Mathlib.Basic.Complex.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

set_option linter.style.header false

/-!
# Pointwise electromagnetic minimal coupling in one dimension

This module owns the local algebra of electromagnetic minimal coupling independently of probability
current and continuity proofs. For charge `q`, nonzero reduced Planck constant `ℏ`, and real vector
potential value `A`, the convention is

`D_A ψ = ∂ₓψ - i (q A / ℏ) ψ`

and hence the mechanical (kinetic) momentum is `π_A ψ = (p - q A) ψ`, where
`p = -iℏ ∂ₓ` is the canonical momentum. Thus `π_A ψ = -iℏ D_A ψ` when `ℏ ≠ 0`.
See Tong, [*Quantum Hall Effect*, §1.4, Eq. (1.14)](https://www.damtp.cam.ac.uk/user/tong/qhe/one.pdf#page=18)
for a particle of charge `q = -e`.

The operator composition `π_A (π_A ψ)` includes the product-rule term from differentiating `A`.
It is not the square of the complex number `π_A ψ` at a point. For nonzero mass `m`, the minimally
coupled Schrödinger right-hand side is

`(1 / (2m)) π_A² ψ + q φ ψ`.

For a time-dependent gauge function `χ`, the spatial change `A ↦ A + ∂ₓχ` and
phase `exp(i q χ / ℏ)` are not sufficient by themselves: the scalar potential also
changes as `φ ↦ φ - ∂ₜχ`. The full pointwise equation residual then transforms
by the same phase. See Tong, [*Applications of Quantum Mechanics*, §1.1.2,
Eqs. (1.6)–(1.8)](https://www.damtp.cam.ac.uk/user/tong/aqm/aqm.pdf#page=14).

All derivatives are supplied explicitly as pointwise values. No `L²` operator, domain,
self-adjointness, current, or continuity statement is introduced here.
-/

namespace QuantumMechanics
namespace SingleParticle
namespace Continuum

noncomputable section

/-- The real minimal-coupling coefficient `q A / ℏ` at one spatial point. -/
def gaugeConnectionCoefficientValue1D (q ℏ : ℝ) (_hℏ : ℏ ≠ 0) (vectorPotential : ℝ) : ℝ :=
  q * vectorPotential / ℏ

/-- Pointwise gauge-covariant derivative for the convention
`(-iℏ ∂ₓ - q A) = -iℏ D_A`. -/
def gaugeCovariantDerivativeValue1D
    (q ℏ : ℝ) (hℏ : ℏ ≠ 0) (vectorPotential : ℝ) (ψ ψx : ℂ) : ℂ :=
  ψx - Complex.I * (gaugeConnectionCoefficientValue1D q ℏ hℏ vectorPotential : ℂ) * ψ

@[simp]
theorem gaugeCovariantDerivativeValue1D_re
    (q ℏ : ℝ) (hℏ : ℏ ≠ 0) (vectorPotential : ℝ) (ψ ψx : ℂ) :
    (gaugeCovariantDerivativeValue1D q ℏ hℏ vectorPotential ψ ψx).re =
      ψx.re + gaugeConnectionCoefficientValue1D q ℏ hℏ vectorPotential * ψ.im := by
  simp [gaugeCovariantDerivativeValue1D]

@[simp]
theorem gaugeCovariantDerivativeValue1D_im
    (q ℏ : ℝ) (hℏ : ℏ ≠ 0) (vectorPotential : ℝ) (ψ ψx : ℂ) :
    (gaugeCovariantDerivativeValue1D q ℏ hℏ vectorPotential ψ ψx).im =
      ψx.im - gaugeConnectionCoefficientValue1D q ℏ hℏ vectorPotential * ψ.re := by
  simp [gaugeCovariantDerivativeValue1D]

/-- Pointwise action of the mechanical (kinetic) momentum `(-iℏ ∂ₓ - q A) ψ`. -/
def kineticMomentumValue1D
    (q ℏ vectorPotential : ℝ) (ψ ψx : ℂ) : ℂ :=
  -(Complex.I * (ℏ : ℂ)) * ψx - ((q * vectorPotential : ℝ) : ℂ) * ψ

private theorem mul_phaseGradient (q ℏ χ : ℝ) (hℏ : ℏ ≠ 0) :
    (Complex.I * (ℏ : ℂ)) * (Complex.I * (gaugeConnectionCoefficientValue1D q ℏ hℏ χ : ℂ)) =
      -((q * χ : ℝ) : ℂ) := by
  push_cast [gaugeConnectionCoefficientValue1D]
  rw [mul_mul_mul_comm, ← sq, Complex.I_sq, neg_one_mul,
    mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr hℏ)]

/-- The explicit minimal-coupling momentum is exactly `-iℏ D_A`. -/
theorem kineticMomentumValue1D_eq_neg_I_hbar_mul_covariantDerivative
    (q ℏ vectorPotential : ℝ) (ψ ψx : ℂ) (hℏ : ℏ ≠ 0) :
    kineticMomentumValue1D q ℏ vectorPotential ψ ψx =
      -(Complex.I * (ℏ : ℂ)) *
        gaugeCovariantDerivativeValue1D q ℏ hℏ vectorPotential ψ ψx := by
  unfold kineticMomentumValue1D gaugeCovariantDerivativeValue1D
  linear_combination -ψ * mul_phaseGradient q ℏ vectorPotential hℏ

/-- Pointwise action of the composition `π_A (π_A ψ)`. Its derivative input uses
`∂ₓ(π_A ψ) = π_A(∂ₓψ) - q (∂ₓA) ψ`. -/
def kineticMomentumSquaredValue1D
    (q ℏ vectorPotential vectorPotentialDerivative : ℝ) (ψ ψx ψxx : ℂ) : ℂ :=
  kineticMomentumValue1D q ℏ vectorPotential
    (kineticMomentumValue1D q ℏ vectorPotential ψ ψx)
    (kineticMomentumValue1D q ℏ vectorPotential ψx ψxx -
      ((q * vectorPotentialDerivative : ℝ) : ℂ) * ψ)

/-- Expanding the minimally coupled kinetic momentum square gives the Laplacian term, the two
vector-potential derivative terms, and the `q² A²` term. -/
theorem kineticMomentumSquaredValue1D_eq_expanded
    (q ℏ vectorPotential vectorPotentialDerivative : ℝ) (ψ ψx ψxx : ℂ) :
    kineticMomentumSquaredValue1D q ℏ vectorPotential vectorPotentialDerivative ψ ψx ψxx =
      -((ℏ ^ 2 : ℝ) : ℂ) * ψxx +
        Complex.I * ((q * ℏ * vectorPotentialDerivative : ℝ) : ℂ) * ψ +
        2 * Complex.I * ((q * ℏ * vectorPotential : ℝ) : ℂ) * ψx +
        ((q ^ 2 * vectorPotential ^ 2 : ℝ) : ℂ) * ψ := by
  unfold kineticMomentumSquaredValue1D kineticMomentumValue1D
  push_cast
  linear_combination ((ℏ : ℂ) ^ 2 * ψxx) * Complex.I_sq

/-- The pointwise right-hand side of the minimally coupled Schrödinger equation
`(1 / (2m)) π_A² ψ + q φ ψ`. -/
def minimallyCoupledSchrodingerRhsValue1D
    (q ℏ mass : ℝ) (_hmass : mass ≠ 0)
    (vectorPotential vectorPotentialDerivative scalarPotential : ℝ) (ψ ψx ψxx : ℂ) : ℂ :=
  (((1 / (2 * mass) : ℝ) : ℂ) *
      kineticMomentumSquaredValue1D q ℏ vectorPotential vectorPotentialDerivative ψ ψx ψxx) +
    ((q * scalarPotential : ℝ) : ℂ) * ψ

/-- Explicit physical expansion of the minimally coupled Schrödinger right-hand side. -/
theorem minimallyCoupledSchrodingerRhsValue1D_eq_expanded
    (q ℏ mass vectorPotential vectorPotentialDerivative scalarPotential : ℝ)
    (ψ ψx ψxx : ℂ) (hmass : mass ≠ 0) :
    minimallyCoupledSchrodingerRhsValue1D
        q ℏ mass hmass vectorPotential vectorPotentialDerivative scalarPotential ψ ψx ψxx =
      -((ℏ ^ 2 / (2 * mass) : ℝ) : ℂ) * ψxx +
        Complex.I * ((q * ℏ * vectorPotential / mass : ℝ) : ℂ) * ψx +
        Complex.I * ((q * ℏ * vectorPotentialDerivative / (2 * mass) : ℝ) : ℂ) * ψ +
        ((q ^ 2 * vectorPotential ^ 2 / (2 * mass) + q * scalarPotential : ℝ) : ℂ) * ψ := by
  have hmassC : (mass : ℂ) ≠ 0 := by
    exact_mod_cast hmass
  unfold minimallyCoupledSchrodingerRhsValue1D
  rw [kineticMomentumSquaredValue1D_eq_expanded]
  push_cast
  field_simp [hmassC]
  ring

/-- Local gauge covariance of the covariant derivative.

If the wavefunction is multiplied by a phase and its derivative acquires the corresponding
`+ i(q/ℏ)(∂ₓχ) ψ` term while `A` shifts by `∂ₓχ`, then `D_A ψ` transforms by the same phase. -/
theorem gaugeCovariantDerivativeValue1D_gauge_transform
    (q ℏ vectorPotential gaugeDerivative : ℝ) (phase ψ ψx : ℂ) (hℏ : ℏ ≠ 0) :
    gaugeCovariantDerivativeValue1D q ℏ hℏ (vectorPotential + gaugeDerivative)
        (phase * ψ)
        (phase *
          (ψx + Complex.I *
            (gaugeConnectionCoefficientValue1D q ℏ hℏ gaugeDerivative : ℂ) * ψ)) =
      phase * gaugeCovariantDerivativeValue1D q ℏ hℏ vectorPotential ψ ψx := by
  unfold gaugeCovariantDerivativeValue1D gaugeConnectionCoefficientValue1D
  push_cast
  field_simp [hℏ]
  ring

/-- The minimally coupled kinetic momentum transforms covariantly under the same local gauge data. -/
theorem kineticMomentumValue1D_gauge_transform
    (q ℏ vectorPotential gaugeDerivative : ℝ) (phase ψ ψx : ℂ) (hℏ : ℏ ≠ 0) :
    kineticMomentumValue1D q ℏ (vectorPotential + gaugeDerivative)
        (phase * ψ)
        (phase *
          (ψx + Complex.I *
            (gaugeConnectionCoefficientValue1D q ℏ hℏ gaugeDerivative : ℂ) * ψ)) =
      phase * kineticMomentumValue1D q ℏ vectorPotential ψ ψx := by
  simp only [kineticMomentumValue1D_eq_neg_I_hbar_mul_covariantDerivative q ℏ _ _ _ hℏ,
    gaugeCovariantDerivativeValue1D_gauge_transform q ℏ vectorPotential gaugeDerivative phase ψ ψx hℏ]
  exact mul_left_comm _ _ _

/-- The second kinetic-momentum action is gauge covariant. The second derivative of the
transformed wavefunction includes both the derivative and the square of the phase gradient. -/
theorem kineticMomentumSquaredValue1D_gauge_transform
    (q ℏ A Ax χx χxx : ℝ) (phase ψ ψx ψxx : ℂ) (hℏ : ℏ ≠ 0) :
    let kx := Complex.I * (gaugeConnectionCoefficientValue1D q ℏ hℏ χx : ℂ)
    let kxx := Complex.I * (gaugeConnectionCoefficientValue1D q ℏ hℏ χxx : ℂ)
    kineticMomentumSquaredValue1D q ℏ (A + χx) (Ax + χxx) (phase * ψ)
        (phase * (ψx + kx * ψ))
        (phase * (ψxx + 2 * kx * ψx + (kxx + kx ^ 2) * ψ)) =
      phase * kineticMomentumSquaredValue1D q ℏ A Ax ψ ψx ψxx := by
  dsimp only
  simp only [kineticMomentumSquaredValue1D_eq_expanded, gaugeConnectionCoefficientValue1D]
  have hℏC : (ℏ : ℂ) ≠ 0 := by exact_mod_cast hℏ
  push_cast
  linear_combination (norm := skip)
    (phase * ψ * (q : ℂ) ^ 2 * (2 * (A : ℂ) * (χx : ℂ) + (χx : ℂ) ^ 2)) * Complex.I_sq
  field_simp [hℏC]
  ring

/-- Local covariance of the time-dependent Schrödinger equation, expressed as an identity
of residuals `iℏ ψₜ - Hψ`. The temporal phase derivative forces the scalar shift
`φ ↦ φ - χₜ` in addition to the spatial shift. The inputs are pointwise derivative values,
not a claim about domains or propagators. -/
theorem minimallyCoupledSchrodingerResidualValue1D_gauge_transform
    (q ℏ m A Ax φ χt χx χxx : ℝ) (phase ψ ψt ψx ψxx : ℂ) (hℏ : ℏ ≠ 0) (hmass : m ≠ 0) :
    let kt := Complex.I * (gaugeConnectionCoefficientValue1D q ℏ hℏ χt : ℂ)
    let kx := Complex.I * (gaugeConnectionCoefficientValue1D q ℏ hℏ χx : ℂ)
    let kxx := Complex.I * (gaugeConnectionCoefficientValue1D q ℏ hℏ χxx : ℂ)
    Complex.I * (ℏ : ℂ) * (phase * (ψt + kt * ψ)) -
        minimallyCoupledSchrodingerRhsValue1D q ℏ m hmass (A + χx) (Ax + χxx) (φ - χt)
          (phase * ψ) (phase * (ψx + kx * ψ))
          (phase * (ψxx + 2 * kx * ψx + (kxx + kx ^ 2) * ψ)) =
      phase * (Complex.I * (ℏ : ℂ) * ψt -
        minimallyCoupledSchrodingerRhsValue1D q ℏ m hmass A Ax φ ψ ψx ψxx) := by
  dsimp only
  unfold minimallyCoupledSchrodingerRhsValue1D
  rw [kineticMomentumSquaredValue1D_gauge_transform q ℏ A Ax χx χxx phase ψ ψx ψxx hℏ]
  simp only [mul_sub, Complex.ofReal_sub]
  linear_combination (phase * ψ) * mul_phaseGradient q ℏ χt hℏ

end
end Continuum
end SingleParticle
end QuantumMechanics
