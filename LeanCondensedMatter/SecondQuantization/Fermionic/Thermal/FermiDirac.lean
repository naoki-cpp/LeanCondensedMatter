import LeanCondensedMatter.SecondQuantization.Fermionic.Thermal.TimedFieldContraction
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.PeakFunction
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

set_option linter.style.header false

/-!
# Fermi–Dirac occupation and thermal localization

The existing free-fermion occupation is evaluated with the identity dispersion,
so its argument is energy measured relative to the chemical potential.
The negative energy derivative is a rescaled, normalized logistic density.
At fixed chemical potential, Mathlib's peak-function theorem gives convergence
against integrable test kernels continuous at that energy, including complex
RA trace kernels when they satisfy these hypotheses. No simultaneous
zero-broadening limit or neglect of a Fermi-sea term is implied.
-/

namespace SecondQuantization.Fermionic

noncomputable section

open Filter MeasureTheory Bornology
open scoped Topology

/-- Unit inverse-temperature profile of the negative Fermi occupation derivative. -/
def fermiDiracDerivativeProfile (x : ℝ) : ℝ :=
  Real.exp x / (Real.exp x + 1) ^ 2

/-- Energy differentiation gives the scaled thermal weight. -/
theorem hasDerivAt_fermiDiracOccupation (β ξ : ℝ) :
    HasDerivAt (fermiDiracOccupation (fun x : ℝ => x) β)
      (-(β * fermiDiracDerivativeProfile (β * ξ))) ξ := by
  have hlin : HasDerivAt (fun x : ℝ => β * x) β ξ := by
    simpa only [id, mul_one] using (hasDerivAt_id ξ).const_mul β
  have hexp := (Real.hasDerivAt_exp (β * ξ)).comp ξ hlin
  have h := (hexp.add_const 1).inv (show Real.exp (β * ξ) + 1 ≠ 0 by positivity)
  change HasDerivAt (fermiDiracOccupation (fun x : ℝ => x) β)
    (-(Real.exp (β * ξ) * β) / (Real.exp (β * ξ) + 1) ^ 2) ξ at h
  convert h using 1
  unfold fermiDiracDerivativeProfile
  ring

theorem fermiDiracDerivativeProfile_nonneg (x : ℝ) :
    0 ≤ fermiDiracDerivativeProfile x := by
  unfold fermiDiracDerivativeProfile
  positivity

/-- The derivative profile has unit mass, by exponential substitution and
the elementary antiderivative of `(1+y)⁻²` on the positive half-line. -/
theorem integral_fermiDiracDerivativeProfile :
    (∫ x : ℝ, fermiDiracDerivativeProfile x) = 1 := by
  let g (y : ℝ) := -((y + 1)⁻¹)
  let k (y : ℝ) := ((y + 1) ^ 2)⁻¹
  have hd (y : ℝ) (hy : y ∈ Set.Ici (0 : ℝ)) : HasDerivAt g (k y) y := by
    have hne : y + 1 ≠ 0 := by
      have hy' : 0 ≤ y := hy
      positivity
    have h := (((hasDerivAt_id y).add_const 1).inv hne).neg
    change HasDerivAt g (-(-1 / (y + 1) ^ 2)) y at h
    simpa only [k, neg_div, neg_neg, one_div] using h
  have ht : Tendsto g atTop (𝓝 0) := by
    have h := (tendsto_inv_atTop_zero.comp
      (tendsto_atTop_add_const_right atTop (1 : ℝ) tendsto_id)).neg
    simpa only [Function.comp_apply, id, g, neg_zero] using h
  have hi := integral_Ioi_of_hasDerivAt_of_nonneg' hd
    (fun y _ => by unfold k; positivity) ht
  have hmass : (∫ y in Set.Ioi (0 : ℝ), k y) = 1 := by
    simpa [g] using hi
  calc
    _ = ∫ x : ℝ, Real.exp x • k (Real.exp x) := by
      rfl
    _ = ∫ y in Set.Ioi (0 : ℝ), k y := integral_comp_exp k
    _ = 1 := hmass

private theorem fermiDiracDerivativeProfile_neg (x : ℝ) :
    fermiDiracDerivativeProfile (-x) = fermiDiracDerivativeProfile x := by
  unfold fermiDiracDerivativeProfile
  rw [Real.exp_neg]
  have hx := Real.exp_pos x
  have hs : Real.exp x + 1 ≠ 0 := by positivity
  have hi : (Real.exp x)⁻¹ + 1 ≠ 0 := by positivity
  field_simp [hx.ne', hs, hi]
  ring

private theorem fermiDiracDerivativeProfile_le_exp_neg_norm (x : ℝ) :
    fermiDiracDerivativeProfile x ≤ Real.exp (-‖x‖) := by
  have hpos (y : ℝ) : fermiDiracDerivativeProfile y ≤ Real.exp (-y) := by
    rw [fermiDiracDerivativeProfile, Real.exp_neg]
    have hy := Real.exp_pos y
    calc
      _ ≤ Real.exp y / (Real.exp y) ^ 2 := by
        apply div_le_div_of_nonneg_left hy.le (by positivity)
        exact pow_le_pow_left₀ hy.le (by linarith) 2
      _ = _ := by field_simp [hy.ne']
  rw [Real.norm_eq_abs]
  rcases le_total 0 x with hx | hx
  · rw [abs_of_nonneg hx]
    exact hpos x
  · rw [abs_of_nonpos hx, ← fermiDiracDerivativeProfile_neg x]
    exact hpos (-x)

private theorem fermiDiracDerivativeProfile_decay :
    Tendsto (fun x : ℝ => ‖x‖ * fermiDiracDerivativeProfile x)
      (cobounded ℝ) (𝓝 0) := by
  have ht : Tendsto (fun x : ℝ => ‖x‖ * Real.exp (-‖x‖))
      (cobounded ℝ) (𝓝 0) := by
    simpa only [pow_one, Function.comp_def] using
      (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp
        (tendsto_norm_cobounded_atTop (E := ℝ))
  exact squeeze_zero
    (fun x => mul_nonneg (norm_nonneg x) (fermiDiracDerivativeProfile_nonneg x))
    (fun x => mul_le_mul_of_nonneg_left
      (fermiDiracDerivativeProfile_le_exp_neg_norm x) (norm_nonneg x)) ht

/-- At fixed chemical potential the negative derivative of the Fermi occupation
localizes at that energy as inverse temperature tends to infinity.
This is a weak integral statement for integrable test kernels continuous
at the chemical potential, not a pointwise delta-function identity. -/
theorem tendsto_integral_neg_deriv_fermiDiracOccupation_smul
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (μ : ℝ) (kernel : ℝ → E) (hk : Integrable kernel)
    (hc : ContinuousAt kernel μ) :
    Tendsto (fun β : ℝ => ∫ energy : ℝ,
      (-deriv (fermiDiracOccupation (fun x : ℝ => x) β) (energy - μ)) • kernel energy)
      atTop (𝓝 (kernel μ)) := by
  have h := tendsto_integral_comp_smul_smul_of_integrable'
    (φ := fermiDiracDerivativeProfile) fermiDiracDerivativeProfile_nonneg
    integral_fermiDiracDerivativeProfile
    (by simpa only [Module.finrank_self, pow_one] using fermiDiracDerivativeProfile_decay)
    hk hc
  convert h using 1
  funext β
  congr 1
  funext energy
  rw [(hasDerivAt_fermiDiracOccupation β (energy - μ)).deriv, neg_neg]
  simp only [Module.finrank_self, pow_one, smul_eq_mul]
  rw [show β * (μ - energy) = -(β * (energy - μ)) by ring,
    fermiDiracDerivativeProfile_neg]

end
end SecondQuantization.Fermionic
