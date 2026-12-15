import LeanCondensedMatter.Math.RingTheory.PowerSeries.ExponentialGeneratingFunction
import LeanCondensedMatter.Math.LinearAlgebra.FiniteAverage
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Analytic.OfScalars
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.RingTheory.PowerSeries.Inverse

set_option linter.style.header false

/-!
# Taylor series of complex analytic functions

The formal Taylor series at zero is formed from the factorial-normalized
iterated derivatives. On analytic germs it preserves multiplication,
subtraction and inversion at a nonzero constant term. No global
convergence of a quotient is assumed.
-/

open scoped BigOperators Topology

namespace PowerSeries

noncomputable section

/-- The formal Taylor coefficients at zero, without a convergence assertion. -/
def taylorSeries (f : ℂ → ℂ) : PowerSeries ℂ :=
  PowerSeries.mk (fun n => iteratedDeriv n f 0 / (n.factorial : ℂ))

@[simp]
theorem egfCoeff_taylorSeries (f : ℂ → ℂ) (n : ℕ) :
    egfCoeff (taylorSeries f) n = iteratedDeriv n f 0 := by
  have h : (n.factorial : ℂ) ≠ 0 := by exact_mod_cast (Nat.factorial_ne_zero n)
  rw [egfCoeff, taylorSeries, coeff_mk, mul_comm, div_mul_cancel₀ _ h]

private theorem ext_of_egfCoeff {f g : PowerSeries ℂ}
    (h : ∀ n, egfCoeff f n = egfCoeff g n) : f = g := by
  ext n
  have hn : (n.factorial : ℂ) ≠ 0 := by exact_mod_cast (Nat.factorial_ne_zero n)
  exact mul_left_cancel₀ hn (h n)

theorem taylorSeries_eq_mk_of_hasFPowerSeriesAt
    {f : ℂ → ℂ} {p : FormalMultilinearSeries ℂ ℂ ℂ}
    (h : HasFPowerSeriesAt f p 0) :
    taylorSeries f = PowerSeries.mk p.coeff := by
  obtain ⟨r, hr⟩ := h
  apply ext_of_egfCoeff
  intro n
  rw [egfCoeff_taylorSeries, egfCoeff, coeff_mk]
  have hfactor := hr.factorial_smul (1 : ℂ) n
  rw [iteratedDeriv_eq_iteratedFDeriv, ← hfactor,
    FormalMultilinearSeries.apply_eq_pow_smul_coeff]
  simp only [one_pow, one_smul, nsmul_eq_mul]

@[simp]
theorem constantCoeff_taylorSeries (f : ℂ → ℂ) :
    constantCoeff (taylorSeries f) = f 0 := by
  rw [← coeff_zero_eq_constantCoeff, taylorSeries, coeff_mk]
  simp

theorem taylorSeries_mul {f g : ℂ → ℂ}
    (hf : AnalyticAt ℂ f 0) (hg : AnalyticAt ℂ g 0) :
    taylorSeries (f * g) = taylorSeries f * taylorSeries g := by
  apply ext_of_egfCoeff
  intro n
  rw [egfCoeff_taylorSeries, iteratedDeriv_mul hf.contDiffAt hg.contDiffAt, egfCoeff_mul]
  simp only [egfCoeff_taylorSeries]

theorem taylorSeries_sub {f g : ℂ → ℂ}
    (hf : AnalyticAt ℂ f 0) (hg : AnalyticAt ℂ g 0) :
    taylorSeries (f - g) = taylorSeries f - taylorSeries g := by
  apply ext_of_egfCoeff
  intro n
  rw [egfCoeff_taylorSeries, iteratedDeriv_sub hf.contDiffAt hg.contDiffAt]
  rw [← egfCoeff_taylorSeries f n, ← egfCoeff_taylorSeries g n]
  simp only [egfCoeff, map_sub, mul_sub]

theorem taylorSeries_inv {f : ℂ → ℂ}
    (hf : AnalyticAt ℂ f 0) (h0 : f 0 ≠ 0) :
    taylorSeries f⁻¹ = (taylorSeries f)⁻¹ := by
  have hZ : constantCoeff (taylorSeries f) ≠ 0 := by
    simpa only [constantCoeff_taylorSeries] using h0
  apply (eq_inv_iff_mul_eq_one hZ).2
  rw [← taylorSeries_mul (hf.inv h0) hf]
  have heq : (f⁻¹ * f) =ᶠ[𝓝 (0 : ℂ)] (fun _ => (1 : ℂ)) := by
    filter_upwards [hf.continuousAt.eventually_ne h0] with z hz
    change (f z)⁻¹ * f z = 1
    exact inv_mul_cancel₀ hz
  ext n
  rw [taylorSeries, coeff_mk, heq.iteratedDeriv_eq n, iteratedDeriv_const]
  cases n with
  | zero => simp
  | succ n => simp

/-- Finite weighted sums of analytic germs commute with formation of the
formal Taylor series. The weights may be arbitrary complex scalars. -/
theorem taylorSeries_finiteWeightedSum {Ω : Type*} [Fintype Ω]
    (w : Ω → ℂ) (f : Ω → ℂ → ℂ) (hf : ∀ ω, AnalyticAt ℂ (f ω) 0) :
    taylorSeries (fun z => LinearMap.finiteWeightedSum w (fun ω => f ω z)) =
      LinearMap.finiteWeightedSum w (fun ω => taylorSeries (f ω)) := by
  classical
  apply ext_of_egfCoeff
  intro n
  rw [egfCoeff_taylorSeries]
  simp only [LinearMap.finiteWeightedSum_apply, smul_eq_mul]
  have hderiv := iteratedDeriv_fun_sum (n := n) (x := (0 : ℂ))
    (I := Finset.univ) (f := fun ω z => w ω * f ω z)
    (fun ω _ => ((analyticAt_const (v := w ω)).mul (hf ω)).contDiffAt)
  rw [hderiv]
  simp only [iteratedDeriv_const_mul_field, egfCoeff, map_sum, map_smul,
    smul_eq_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro ω _
  rw [← egfCoeff_taylorSeries (f ω) n]
  unfold egfCoeff
  ring

end

end PowerSeries
