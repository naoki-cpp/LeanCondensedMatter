import LeanCondensedMatter.SecondQuantization.Common.Thermal.Occupation
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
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
    HasDerivAt (Common.thermalOccupation .fermion (fun x : ℝ => x) β)
      (-(β * fermiDiracDerivativeProfile (β * ξ))) ξ := by
  have hn : Real.exp (β * ξ) - (Common.Statistics.fermion.zetaInt : ℝ) ≠ 0 := by
    simp only [Common.Statistics.zetaInt_fermion, Int.cast_neg, Int.cast_one, sub_neg_eq_add]
    positivity
  have h := Common.hasDerivAt_thermalOccupation .fermion β ξ hn
    (Common.thermalOccupation .fermion (fun x : ℝ => x) β) (fun _ _ => rfl)
  simp only [Common.Statistics.zetaInt_fermion, Int.cast_neg, Int.cast_one,
    sub_neg_eq_add] at h
  convert h using 1
  unfold fermiDiracDerivativeProfile
  rw [← mul_div_assoc, mul_comm β, neg_div]

theorem fermiDiracDerivativeProfile_nonneg (x : ℝ) :
    0 ≤ fermiDiracDerivativeProfile x := by
  unfold fermiDiracDerivativeProfile
  positivity

private theorem integrableOn_shifted_rpow :
    IntegrableOn (fun y : ℝ => (y + 1) ^ ((-2 : ℤ) : ℝ)) ((fun x => x + 1) ⁻¹' Set.Ioi 1) :=
  ((measurePreserving_add_right volume (1 : ℝ)).integrableOn_comp_preimage
    (Homeomorph.addRight (1 : ℝ)).measurableEmbedding).mpr
    (integrableOn_Ioi_rpow_of_lt (by norm_num) zero_lt_one)

private theorem integrableOn_shifted_rpow_Ioi :
    IntegrableOn (fun y : ℝ => (y + 1) ^ ((-2 : ℤ) : ℝ)) (Set.Ioi 0) := by
  simpa only [Set.preimage_add_const_Ioi, sub_self] using integrableOn_shifted_rpow

private theorem profile_eq_exp_rpow :
    fermiDiracDerivativeProfile =
      fun x : ℝ => Real.exp x • (Real.exp x + 1) ^ ((-2 : ℤ) : ℝ) := by
  funext x
  simp only [fermiDiracDerivativeProfile, smul_eq_mul, Real.rpow_intCast, zpow_neg]
  norm_num [div_eq_mul_inv]

/-- The derivative profile is integrable by the substitution `y = exp x + 1`. -/
theorem integrable_fermiDiracDerivativeProfile :
    Integrable fermiDiracDerivativeProfile := by
  have hs := integrableOn_shifted_rpow_Ioi
  rw [profile_eq_exp_rpow]
  exact (integrable_comp_exp (fun y => (y + 1) ^ ((-2 : ℤ) : ℝ))).mpr hs

/-- The substitution `y = exp x + 1` gives the unit-mass integral of `y⁻²` on `(1, ∞)`. -/
theorem integral_fermiDiracDerivativeProfile :
    (∫ x : ℝ, fermiDiracDerivativeProfile x) = 1 := by
  have _hi := integrable_fermiDiracDerivativeProfile
  have _hpow := integrableOn_Ioi_rpow_of_lt (a := ((-2 : ℤ) : ℝ)) (by norm_num) zero_lt_one
  have hpre := integrableOn_shifted_rpow
  have hs := integrableOn_shifted_rpow_Ioi
  have hshift : IntegrableOn (fun y : ℝ => (y + 1) ^ ((-2 : ℤ) : ℝ))
      (Set.Ioi (1 - 1)) := by rwa [sub_self]
  have _hexp := (integrable_comp_exp (fun y => (y + 1) ^ ((-2 : ℤ) : ℝ))).mpr hs
  have shift := (measurePreserving_add_right volume (1 : ℝ)).setIntegral_preimage_emb
    (Homeomorph.addRight (1 : ℝ)).measurableEmbedding (fun y => y ^ ((-2 : ℤ) : ℝ)) (Set.Ioi 1)
  rw [Set.preimage_add_const_Ioi, sub_self] at shift
  rw [profile_eq_exp_rpow]
  refine (integral_comp_exp (fun y => (y + 1) ^ ((-2 : ℤ) : ℝ))).trans (shift.trans ?_)
  rw [integral_Ioi_rpow_of_lt (by norm_num) zero_lt_one]
  norm_num

private theorem fermiDiracDerivativeProfile_neg (x : ℝ) :
    fermiDiracDerivativeProfile (-x) = fermiDiracDerivativeProfile x := by
  unfold fermiDiracDerivativeProfile
  rw [Real.exp_neg]
  have hx := Real.exp_pos x
  have hs : Real.exp x + 1 ≠ 0 := by positivity
  have hi : (Real.exp x)⁻¹ + 1 ≠ 0 := by positivity
  field_simp [hx.ne', hs, hi]
  ring

private theorem fermiDiracDerivativeProfile_decay :
    Tendsto (fun x : ℝ => ‖x‖ * fermiDiracDerivativeProfile x)
      (cobounded ℝ) (𝓝 0) := by
  have ht : Tendsto (fun x : ℝ => ‖x‖ * Real.exp (-‖x‖))
      (cobounded ℝ) (𝓝 0) := by
    simpa only [pow_one, Function.comp_def] using
      (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp
        (tendsto_norm_cobounded_atTop (E := ℝ))
  refine squeeze_zero
    (fun x => mul_nonneg (norm_nonneg x) (fermiDiracDerivativeProfile_nonneg x))
    (fun x => mul_le_mul_of_nonneg_left ?_ (norm_nonneg x)) ht
  have heven : fermiDiracDerivativeProfile ‖x‖ = fermiDiracDerivativeProfile x := by
    rw [Real.norm_eq_abs]
    rcases abs_choice x with h | h <;> simp only [h, fermiDiracDerivativeProfile_neg]
  rw [← heven, fermiDiracDerivativeProfile, Real.exp_neg]
  field_simp
  exact pow_le_pow_left₀ (Real.exp_pos _).le (le_add_of_nonneg_right zero_le_one) 2

/-- Multiplication by a fixed thermal weight preserves integrability. -/
theorem integrable_neg_deriv_fermiDiracOccupation_smul
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (μ β : ℝ) (kernel : ℝ → E) (hk : Integrable kernel) :
    Integrable fun energy : ℝ =>
      (-deriv (Common.thermalOccupation .fermion (fun x : ℝ => x) β) (energy - μ)) •
        kernel energy := by
  simp_rw [(hasDerivAt_fermiDiracOccupation β _).deriv, neg_neg]
  refine hk.bdd_smul (φ := fun x => β * fermiDiracDerivativeProfile (β * (x - μ))) ‖β‖ ?_ ?_
  · apply Continuous.aestronglyMeasurable
    unfold fermiDiracDerivativeProfile
    fun_prop (disch := intro x; positivity)
  · filter_upwards [] with x
    rw [norm_mul, Real.norm_of_nonneg (fermiDiracDerivativeProfile_nonneg _)]
    apply mul_le_of_le_one_right (norm_nonneg _)
    unfold fermiDiracDerivativeProfile
    rw [div_le_iff₀ (by positivity), one_mul]
    nlinarith [Real.exp_pos (β * (x - μ))]

/-- At fixed chemical potential the negative derivative of the Fermi occupation
localizes at that energy as inverse temperature tends to infinity.
This is a weak integral statement for integrable test kernels continuous
at the chemical potential, not a pointwise delta-function identity. -/
theorem tendsto_integral_neg_deriv_fermiDiracOccupation_smul
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (μ : ℝ) (kernel : ℝ → E) (hk : Integrable kernel)
    (hc : ContinuousAt kernel μ) :
    Tendsto (fun β : ℝ => ∫ energy : ℝ,
      (-deriv (Common.thermalOccupation .fermion (fun x : ℝ => x) β) (energy - μ)) • kernel energy)
      atTop (𝓝 (kernel μ)) := by
  have _hi (β : ℝ) := integrable_neg_deriv_fermiDiracOccupation_smul μ β kernel hk
  have _hpeak (c : ℝ) : Integrable fun x =>
      (c ^ Module.finrank ℝ ℝ * fermiDiracDerivativeProfile (c • (μ - x))) • kernel x := by
    simpa only [Module.finrank_self, pow_one, smul_eq_mul,
      show ∀ x, μ - x = -(x - μ) from fun x => (neg_sub x μ).symm,
      mul_neg, fermiDiracDerivativeProfile_neg, (hasDerivAt_fermiDiracOccupation c _).deriv,
      neg_neg] using _hi c
  have h := tendsto_integral_comp_smul_smul_of_integrable'
    (φ := fermiDiracDerivativeProfile) fermiDiracDerivativeProfile_nonneg
    integral_fermiDiracDerivativeProfile
    (by simpa only [Module.finrank_self, pow_one] using fermiDiracDerivativeProfile_decay)
    hk hc
  apply h.congr'
  filter_upwards [] with β
  apply integral_congr_ae
  filter_upwards [] with energy
  rw [(hasDerivAt_fermiDiracOccupation β (energy - μ)).deriv, neg_neg]
  simp only [Module.finrank_self, pow_one, smul_eq_mul]
  rw [show β * (μ - energy) = -(β * (energy - μ)) by ring,
    fermiDiracDerivativeProfile_neg]

end
end SecondQuantization.Fermionic
