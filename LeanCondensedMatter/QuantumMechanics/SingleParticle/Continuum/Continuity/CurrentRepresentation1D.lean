import LeanCondensedMatter.QuantumMechanics.SingleParticle.Continuum.L2.Multiplication1D
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import LeanCondensedMatter.QuantumMechanics.SingleParticle.Continuum.Continuity.Weak1D
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Distribution.SchwartzSpace.Deriv
import Mathlib.Tactic.Module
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

/-- The pointwise current pairing is integrable for any two square-integrable inputs, by Hölder.
For an `H¹` wavefunction, the second input can be its weak derivative. -/
theorem integrable_probabilityCurrentValue1D_of_l2
    (ℏ κ : ℝ) (hℏ : ℏ ≠ 0) (ψ χ : ContinuumL2Wavefunction1D) :
    Integrable (fun x => probabilityCurrentValue1D ℏ κ hℏ (ψ x) (χ x)) volume := by
  have h := Complex.imCLM.integrable_comp (MeasureTheory.L2.integrable_inner (𝕜 := ℂ) ψ χ)
  simpa only [probabilityCurrentValue1D, probabilityCurrentPairingValue, RCLike.inner_apply,
    Complex.imCLM_apply, Complex.star_def, mul_comm] using h.const_mul (2 * κ / ℏ)

/-- The pointwise Schrödinger probability current is the real local expectation of the velocity
operator. -/
theorem probabilityCurrentValue1D_eq_velocityExpectation
    (ℏ κ : ℝ) (hℏ : ℏ ≠ 0) (ψ ψx : ℂ) :
    probabilityCurrentValue1D ℏ κ hℏ ψ ψx =
      (star ψ *
        (((2 : ℂ) * (Complex.I / (ℏ : ℂ)) * (-(κ : ℂ))) * ψx)).re := by
  rw [probabilityCurrentValue1D_eq_coordinates]
  simp [div_eq_mul_inv, ← Complex.ofReal_inv, Complex.mul_re, Complex.mul_im]
  ring

/-- For Schwartz data the divergence is integrable as the imaginary part of the
pairing of the wavefunction with its second derivative. -/
theorem integrable_probabilityCurrentDivergenceValue1D_of_schwartz
    (ℏ κ : ℝ) (hℏ : ℏ ≠ 0) (ψ : SchwartzMap ℝ ℂ) :
    Integrable (fun x => probabilityCurrentDivergenceValue1D ℏ κ hℏ (ψ x)
      (SchwartzMap.derivCLM ℂ ℂ (SchwartzMap.derivCLM ℂ ℂ ψ) x)) volume := by
  let u := ψ.postcompCLM (Complex.conjCLE : ℂ →L[ℝ] ℂ)
  let ψxx := SchwartzMap.derivCLM ℂ ℂ (SchwartzMap.derivCLM ℂ ℂ ψ)
  have h : Integrable (fun x => u x * ψxx x) volume :=
    (SchwartzMap.pairing (ContinuousLinearMap.mul ℝ ℂ) u ψxx).integrable
  exact (Complex.imCLM.integrable_comp h).const_mul (2 * κ / ℏ)

/-- The integrated classical divergence vanishes by Schwartz integration by parts.
The imaginary part of the diagonal first-derivative pairing vanishes. No bundled
Schwartz current or auxiliary current-density representation is required. -/
theorem integral_probabilityCurrentDivergenceValue1D_of_schwartz_eq_zero
    (ℏ κ : ℝ) (hℏ : ℏ ≠ 0) (ψ : SchwartzMap ℝ ℂ) :
    (∫ x, probabilityCurrentDivergenceValue1D ℏ κ hℏ (ψ x)
      (SchwartzMap.derivCLM ℂ ℂ (SchwartzMap.derivCLM ℂ ℂ ψ) x)) = 0 := by
  let u := ψ.postcompCLM (Complex.conjCLE : ℂ →L[ℝ] ℂ)
  let w := SchwartzMap.derivCLM ℂ ℂ ψ
  have hu (x : ℝ) : deriv u x = star (w x) :=
    ((Complex.conjCLE : ℂ →L[ℝ] ℂ).hasFDerivAt.comp_hasDerivAt x
      (SchwartzMap.hasDerivAt ψ x)).deriv
  have hint : Integrable (fun x => u x * deriv w x) volume :=
    (SchwartzMap.pairing (ContinuousLinearMap.mul ℝ ℂ) u
      (SchwartzMap.derivCLM ℝ ℂ w)).integrable
  have _hi := integrable_probabilityCurrentDivergenceValue1D_of_schwartz ℏ κ hℏ ψ
  have _him : Integrable (fun x => (u x * deriv w x).im) volume := Complex.imCLM.integrable_comp hint
  have _hprod : Integrable (fun x => deriv u x * w x) volume :=
    (SchwartzMap.pairing (ContinuousLinearMap.mul ℝ ℂ) (SchwartzMap.derivCLM ℝ ℂ u) w).integrable
  have _hsq : Integrable (fun x => Complex.normSq (w x)) volume := by
    simpa only [Complex.normSq_eq_norm_sq] using (w.memLp 2).integrable_norm_pow (by norm_num)
  change (∫ x, (2 * κ / ℏ) * (u x * deriv w x).im) = 0
  rw [integral_const_mul, ← RCLike.im_eq_complex_im, integral_im hint, RCLike.im_eq_complex_im,
    SchwartzMap.integral_mul_deriv_eq_neg_deriv_mul u w]
  have hreal (x : ℝ) : star (w x) * w x = (Complex.normSq (w x) : ℂ) := by
    rw [mul_comm, Complex.star_def, Complex.mul_conj]
  have hpair : Integrable (fun x => star (w x) * w x) volume :=
    _hprod.congr (Filter.Eventually.of_forall fun x => congrArg (· * w x) (hu x))
  have _hre : Integrable (fun x => (Complex.normSq (w x) : ℂ)) volume :=
    hpair.congr (Filter.Eventually.of_forall hreal)
  simp_rw [hu, hreal]
  rw [integral_complex_ofReal]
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
  have hpointwise (x : ℝ) := eq_neg_of_add_eq_zero_left <|
    probability_continuity_balance_of_schrodinger ℏ κ (potential x) (ψ x) (ψt x)
      (SchwartzMap.derivCLM ℂ ℂ (SchwartzMap.derivCLM ℂ ℂ ψ) x) hℏ (hschrodinger x)
  have hi := integrable_probabilityCurrentDivergenceValue1D_of_schwartz ℏ κ hℏ ψ
  have _hρ : Integrable (fun x => probabilityDensityDirectionalDerivativeValue (ψ x) (ψt x))
      volume := hi.neg.congr (Filter.Eventually.of_forall fun x => (hpointwise x).symm)
  rw [MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall hpointwise), integral_neg,
    integral_probabilityCurrentDivergenceValue1D_of_schwartz_eq_zero, neg_zero]

end
end Continuum
end SingleParticle
end QuantumMechanics
