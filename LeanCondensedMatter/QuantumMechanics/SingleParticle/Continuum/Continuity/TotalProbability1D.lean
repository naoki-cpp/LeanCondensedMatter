import LeanCondensedMatter.QuantumMechanics.SingleParticle.Continuum.Continuity.CurrentRepresentation1D
import LeanCondensedMatter.QuantumMechanics.SingleParticle.Continuum.Probability.Integral1D
import Mathlib.Analysis.Calculus.ParametricIntegral

set_option linter.style.header false

/-!
# Total probability conservation for Schwartz Schrödinger wavefunctions in one dimension

Under explicit dominated-derivative hypotheses, differentiation may be passed through the
whole-space probability integral. Combining that fact with the Schwartz whole-space density-rate
identity proves that the time derivative of total probability is zero for a scalar-potential
Schrödinger solution.

No closed-operator, self-adjointness, or unitary-evolution construction is used.
-/

namespace QuantumMechanics
namespace SingleParticle
namespace Continuum

noncomputable section

open MeasureTheory Set

/-- Differentiate the total probability under the whole-space integral.

The hypotheses are the global analogue of the dominated-derivative assumptions used for the
interval-smeared continuity theorem. -/
theorem hasDerivAt_totalProbability1D
    (t : ℝ)
    {s : Set ℝ} {bound : ℝ → ℝ}
    {ψ ψt : ℝ → ℝ → ℂ}
    (hs : s ∈ nhds t)
    (hDensity : ∀ τ, Integrable (fun x => probabilityDensityValue (ψ τ x)) volume)
    (hDensityRateMeas : AEStronglyMeasurable
      (fun x => probabilityDensityDirectionalDerivativeValue (ψ t x) (ψt t x)) volume)
    (hBound : ∀ x, ∀ τ ∈ s,
      ‖probabilityDensityDirectionalDerivativeValue (ψ τ x) (ψt τ x)‖ ≤ bound x)
    (hBoundIntegrable : Integrable bound volume)
    (htime : ∀ x, ∀ τ ∈ s,
      HasDerivAt (fun u => ψ u x) (ψt τ x) τ) :
    HasDerivAt
      (fun τ => totalProbability1D (ψ τ) (hDensity τ))
      (∫ x, probabilityDensityDirectionalDerivativeValue (ψ t x) (ψt t x)) t := by
  have _hrate := hBoundIntegrable.mono' hDensityRateMeas
    (Filter.Eventually.of_forall fun x => hBound x t (mem_of_mem_nhds hs))
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun τ x => probabilityDensityValue (ψ τ x))
    (F' := fun τ x => probabilityDensityDirectionalDerivativeValue (ψ τ x) (ψt τ x))
    hs (Filter.Eventually.of_forall fun τ => (hDensity τ).aestronglyMeasurable)
    (hDensity t) hDensityRateMeas
    (Filter.Eventually.of_forall hBound) hBoundIntegrable
    (Filter.Eventually.of_forall fun x τ hτ =>
      hasDerivAt_probabilityDensityValue (htime x τ hτ))).2

/-- A Schwartz-valued scalar-potential Schrödinger trajectory conserves total probability at `t`
under the explicit dominated time-differentiation hypotheses. -/
theorem hasDerivAt_totalProbability1D_of_schrodinger_schwartz
    (t ℏ κ : ℝ) (hℏ : ℏ ≠ 0)
    {s : Set ℝ} {bound : ℝ → ℝ}
    (ψ : ℝ → SchwartzMap ℝ ℂ) {ψt : ℝ → ℝ → ℂ} {potential : ℝ → ℝ}
    (hs : s ∈ nhds t)
    (hDensityRateMeas : AEStronglyMeasurable
      (fun x => probabilityDensityDirectionalDerivativeValue (ψ t x) (ψt t x)) volume)
    (hBound : ∀ x, ∀ τ ∈ s,
      ‖probabilityDensityDirectionalDerivativeValue (ψ τ x) (ψt τ x)‖ ≤ bound x)
    (hBoundIntegrable : Integrable bound volume)
    (htime : ∀ x, ∀ τ ∈ s,
      HasDerivAt (fun u => ψ u x) (ψt τ x) τ)
    (hschrodinger : ∀ x,
      Complex.I * (ℏ : ℂ) * ψt t x =
        -(κ : ℂ) * SchwartzMap.derivCLM ℂ ℂ (SchwartzMap.derivCLM ℂ ℂ (ψ t)) x +
          (potential x : ℂ) * ψ t x) :
    HasDerivAt (fun τ => totalProbability1D (ψ τ)
      (integrable_probabilityDensityValue ((ψ τ).memLp 2))) 0 t := by
  have _hrate := hBoundIntegrable.mono' hDensityRateMeas
    (Filter.Eventually.of_forall fun x => hBound x t (mem_of_mem_nhds hs))
  have hdensity := hasDerivAt_totalProbability1D
    (ψ := fun τ x => ψ τ x) (ψt := ψt) t hs
      (fun τ => integrable_probabilityDensityValue ((ψ τ).memLp 2))
      hDensityRateMeas hBound hBoundIntegrable htime
  have hzero :=
    integral_probabilityDensityTimeDerivative_of_schrodinger_schwartz_eq_zero
      ℏ κ hℏ (ψ t) (ψt := ψt t) hschrodinger
  rw [hzero] at hdensity
  exact hdensity

end
end Continuum
end SingleParticle
end QuantumMechanics
