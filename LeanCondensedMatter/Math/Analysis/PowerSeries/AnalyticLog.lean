import LeanCondensedMatter.Math.Analysis.PowerSeries.AnalyticTaylor
import LeanCondensedMatter.Math.RingTheory.PowerSeries.Normalization
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv

set_option linter.style.header false

/-!
# Analytic logarithms and formal power-series logarithms

For a complex analytic germ with value one at zero, the Taylor series of its principal
logarithm is the formal logarithm of its Taylor series. This is a local identity; no global
branch of the logarithm is required.

The result is independent of any physical realization and supplies the analytic/formal bridge used
by linked-cluster constructions.
-/

open scoped Topology

namespace PowerSeries

open Filter Set

noncomputable section

/-- For an analytic germ with value one at zero, taking the local principal logarithm
corresponds to taking the formal logarithm of its Taylor series. -/
theorem taylorSeries_clog {F : ℂ → ℂ} (hF : AnalyticAt ℂ F 0) (hF0 : F 0 = 1) :
    taylorSeries (fun z => Complex.log (F z)) = logOf (taylorSeries F) := by
  let G := fun z => Complex.log (F z)
  have hslit : F 0 ∈ Complex.slitPlane := by
    rw [hF0]
    exact Complex.one_mem_slitPlane
  have hZ : constantCoeff (taylorSeries F) = 1 := (constantCoeff_taylorSeries F).trans hF0
  have hdF : ∀ᶠ z in 𝓝 (0 : ℂ), DifferentiableAt ℂ F z :=
    hF.eventually_analyticAt.mono fun _ h => h.differentiableAt
  have _hdG : ∀ᶠ z in 𝓝 (0 : ℂ), DifferentiableAt ℂ G z :=
    (hF.clog hslit).eventually_analyticAt.mono fun _ h => h.differentiableAt
  have hderiv : deriv G * F =ᶠ[𝓝 (0 : ℂ)] deriv F := by
    filter_upwards [hdF,
      hF.continuousAt.eventually (Complex.isOpen_slitPlane.mem_nhds hslit)] with z hz hs
    have _hne := Complex.slitPlane_ne_zero hs
    exact (congrArg (· * F z) (hz.hasDerivAt.clog hs).deriv).trans
      (div_mul_cancel₀ _ (Complex.slitPlane_ne_zero hs))
  have hlog : derivative (taylorSeries G) = derivative (logOf (taylorSeries F)) := by
    have hne : taylorSeries F ≠ 0 := fun h => by simp [h] at hZ
    apply mul_right_cancel₀ hne
    rw [derivative_logOf_mul hZ, ← taylorSeries_deriv, ← taylorSeries_deriv,
      ← taylorSeries_mul (hF.clog hslit).deriv hF]
    ext n
    simp only [taylorSeries, coeff_mk]
    exact congrArg (· / (n.factorial : ℂ)) (hderiv.iteratedDeriv_eq n)
  ext n
  cases n with
  | zero => simp only [coeff_zero_eq_constantCoeff, constantCoeff_taylorSeries, hF0, Complex.log_one, constantCoeff_logOf hZ]
  | succ n =>
    have h := congrArg (coeff n) hlog
    rw [coeff_derivative, coeff_derivative] at h
    exact mul_right_cancel₀ (by exact_mod_cast Nat.succ_ne_zero n) h

end

end PowerSeries
