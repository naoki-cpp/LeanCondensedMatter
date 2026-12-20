import LeanCondensedMatter.QuantumMechanics.SingleParticle.Continuum.Hamiltonian.Basic1D
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import LeanCondensedMatter.QuantumMechanics.SingleParticle.Continuum.Continuity.Schwartz1D
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

set_option linter.style.header false

/-!
# Local probability current and its integrability

The canonical pointwise probability current is integrable for Sobolev states and agrees
with the real local velocity expectation. The independent classical integrated divergence
identity uses Schwartz integration by parts directly. The weak continuity of the actual
Hilbert-space evolution is owned by `Evolution/Probability1D`.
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
    Complex.imCLM_apply, Complex.star_def, mul_comm] using h.const_mul (2 * κ / ℏ)

/-- A Sobolev wavefunction of order one has an integrable probability current, with its unique
weak derivative as the second argument of the existing pointwise current. -/
theorem integrable_probabilityCurrentValue1D_of_H1
    (ℏ κ : ℝ) (ψ : continuumSobolevDomain1D 1) :
    Integrable (fun x => probabilityCurrentValue1D ℏ κ
      (ψ.val x) (continuumH1Derivative1D ψ x)) volume :=
  integrable_probabilityCurrentValue1D_of_l2 ℏ κ ψ.val (continuumH1Derivative1D ψ)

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

/-- The integrated classical divergence vanishes by Schwartz integration by parts.
The imaginary part of the diagonal first-derivative pairing vanishes. No bundled
Schwartz current or auxiliary current-density representation is required. -/
theorem integral_probabilityCurrentDivergenceValue1D_of_schwartz_eq_zero
    (ℏ κ : ℝ) (ψ : SchwartzMap ℝ ℂ) :
    (∫ x, probabilityCurrentDivergenceValue1D ℏ κ (ψ x)
      (SchwartzMap.derivCLM ℂ ℂ (SchwartzMap.derivCLM ℂ ℂ ψ) x)) = 0 := by
  let u := ψ.postcompCLM (Complex.conjCLE : ℂ →L[ℝ] ℂ)
  let w := SchwartzMap.derivCLM ℂ ℂ ψ
  have hu (x : ℝ) : deriv u x = star (w x) :=
    ((Complex.conjCLE : ℂ →L[ℝ] ℂ).hasFDerivAt.comp_hasDerivAt x
      (SchwartzMap.hasDerivAt ψ x)).deriv
  have hint : Integrable (fun x => u x * deriv w x) volume :=
    (SchwartzMap.pairing (ContinuousLinearMap.mul ℝ ℂ) u
      (SchwartzMap.derivCLM ℝ ℂ w)).integrable
  change (∫ x, (2 * κ / ℏ) * (u x * deriv w x).im) = 0
  have him := Complex.imCLM.integral_comp_comm hint
  change (∫ x, (u x * deriv w x).im) = (∫ x, u x * deriv w x).im at him
  rw [integral_const_mul, him, SchwartzMap.integral_mul_deriv_eq_neg_deriv_mul u w]
  simp_rw [hu]
  have hint' : Integrable (fun x => star (w x) * w x) volume :=
    (SchwartzMap.pairing (ContinuousLinearMap.mul ℝ ℂ)
      (w.postcompCLM (Complex.conjCLE : ℂ →L[ℝ] ℂ)) w).integrable
  have him' := Complex.imCLM.integral_comp_comm hint'
  change (∫ x, (star (w x) * w x).im) = (∫ x, star (w x) * w x).im at him'
  rw [Complex.neg_im, ← him']
  have hzero (x : ℝ) : (star (w x) * w x).im = 0 := by
    rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.ofReal_im]
  simp_rw [hzero]
  simp

/-- A scalar-potential Schrödinger equation has zero whole-space probability-density rate for a
Schwartz spatial wavefunction. -/
theorem integral_probabilityDensityTimeDerivative_of_schrodinger_schwartz_eq_zero
    (ℏ κ : ℝ) (hℏ : ℏ ≠ 0)
    (ψ : SchwartzMap ℝ ℂ) {ψt : ℝ → ℂ} {potential : ℝ → ℝ}
    (hschrodinger : ∀ x,
      Complex.I * (ℏ : ℂ) * ψt x =
        -(κ : ℂ) * SchwartzMap.derivCLM ℂ ℂ (SchwartzMap.derivCLM ℂ ℂ ψ) x +
          (potential x : ℂ) * ψ x) :
    (∫ x, probabilityDensityDirectionalDerivativeValue (ψ x) (ψt x)) = 0 := by
  have hpointwise : ∀ x,
      probabilityDensityDirectionalDerivativeValue (ψ x) (ψt x) =
        -probabilityCurrentDivergenceValue1D ℏ κ (ψ x)
          (SchwartzMap.derivCLM ℂ ℂ (SchwartzMap.derivCLM ℂ ℂ ψ) x) := by
    intro x
    have hbalance := probability_continuity_balance_of_schrodinger
      ℏ κ (potential x) (ψ x) (ψt x)
        (SchwartzMap.derivCLM ℂ ℂ (SchwartzMap.derivCLM ℂ ℂ ψ) x) hℏ (hschrodinger x)
    linarith
  calc
    (∫ x, probabilityDensityDirectionalDerivativeValue (ψ x) (ψt x)) =
        ∫ x, -probabilityCurrentDivergenceValue1D ℏ κ (ψ x)
          (SchwartzMap.derivCLM ℂ ℂ (SchwartzMap.derivCLM ℂ ℂ ψ) x) := by
      apply integral_congr_ae
      filter_upwards with x
      exact hpointwise x
    _ = -(∫ x, probabilityCurrentDivergenceValue1D ℏ κ (ψ x)
          (SchwartzMap.derivCLM ℂ ℂ (SchwartzMap.derivCLM ℂ ℂ ψ) x)) := by rw [integral_neg]
    _ = 0 := by
      rw [integral_probabilityCurrentDivergenceValue1D_of_schwartz_eq_zero]
      simp

end
end Continuum
end SingleParticle
end QuantumMechanics
