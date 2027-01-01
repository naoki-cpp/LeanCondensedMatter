import LeanCondensedMatter.SecondQuantization.Fermionic.Thermal.Lindhard
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

set_option linter.style.header false

/-!
# Screening in the random phase approximation

The feedback equation applies to both real static and complex dynamic response.
For dynamic screening use dynamicLindhard divided by volume away from poles.
Only the static bounds require an ordered response.
The finite Lindhard sum is extensive, so the polarization entering the
dielectric function is the sum per unit volume, as in
[Tafuri et al., Eq. (10.179)](https://arxiv.org/pdf/2507.09229#page=315).
-/

namespace SecondQuantization.Fermionic

/-- Dielectric function for bare interaction v and polarization χ per unit volume. -/
def rpaDielectric {K : Type*} [Field K] (v χ : K) : K := 1 - v * χ

/-- Solve the RPA feedback equation without assuming convergence of a geometric series. -/
theorem rpa_screening_iff {K : Type*} [Field K] (v χ w : K) (h : rpaDielectric v χ ≠ 0) :
    w = v + v * χ * w ↔ w = v / rpaDielectric v χ := by
  rw [eq_div_iff h, rpaDielectric, show w * (1 - v * χ) = w - v * χ * w by ring,
    sub_eq_iff_eq_add]

/-- For a repulsive interaction the static dielectric function is at least one.
The unique solution among all real interactions lies between zero and the bare value. -/
theorem staticRPA_screening {M : Type*} [Fintype M] (ε : M → ℝ) (β μ : ℝ)
    (σ : Equiv.Perm M) (v V : ℝ) (hβ : 0 ≤ β) (hv : 0 ≤ v) (hV : 0 < V) :
    let χ := staticLindhard ε β μ σ / V
    1 ≤ rpaDielectric v χ ∧
      ∃ W ∈ Set.Icc (0 : ℝ) v, ∀ w : ℝ, w = v + v * χ * w ↔ w = W := by
  intro χ
  have hχ : χ ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (staticLindhard_nonpos ε β μ σ hβ) hV.le
  have hd : 1 ≤ rpaDielectric v χ :=
    by
      unfold rpaDielectric
      simpa only [sub_zero] using sub_le_sub_left (mul_nonpos_of_nonneg_of_nonpos hv hχ) (1 : ℝ)
  have hp : 0 < rpaDielectric v χ := zero_lt_one.trans_le hd
  refine ⟨hd, v / rpaDielectric v χ, ⟨div_nonneg hv hp.le, ?_⟩,
    fun w => rpa_screening_iff v χ w hp.ne'⟩
  apply (div_le_iff₀ hp).mpr
  simpa only [mul_one] using mul_le_mul_of_nonneg_left hd hv

/-- Thomas–Fermi approximation in three dimensions (Gaussian units).
Keep the Coulomb kernel at nonzero momentum q but evaluate the polarization
at zero transfer. D is the chemical-potential derivative of the number density,
so the squared screening wave number is g * D. No continuum limit is taken. -/
theorem thomasFermi_screening {M : Type*} [Fintype M] (ε : M → ℝ) (β μ : ℝ)
    (e q V : ℝ) (hβ : 0 ≤ β) (hq : q ≠ 0) (hV : 0 < V) :
    let g := 4 * Real.pi * e ^ 2
    let v := g / q ^ 2
    let χ := staticLindhard ε β μ (Equiv.refl M) / V
    ∃ D : ℝ, 0 ≤ D ∧
      HasDerivAt (fun x => (∑ i, Common.thermalOccupation .fermion (fun j => ε j - x) β i) / V)
        D μ ∧
      ∃ _ : 0 < q ^ 2 + g * D,
        ∀ w : ℝ, w = v + v * χ * w ↔ w = g / (q ^ 2 + g * D) := by
  intro g v χ
  have hg : 0 ≤ g := by unfold g; positivity
  have hq2 : 0 < q ^ 2 := sq_pos_of_ne_zero hq
  have hv : 0 ≤ v := div_nonneg hg hq2.le
  have hD : 0 ≤ -χ := neg_nonneg.mpr (div_nonpos_of_nonpos_of_nonneg
    (staticLindhard_nonpos ε β μ (Equiv.refl M) hβ) hV.le)
  refine ⟨-χ, hD, ?_, ?_⟩
  · simpa only [neg_div, χ] using
      (hasDerivAt_sum_occupation_eq_neg_staticLindhard ε β μ).div_const V
  have hp : 0 < rpaDielectric v χ := zero_lt_one.trans_le
    (staticRPA_screening ε β μ (Equiv.refl M) v V hβ hv hV).1
  have hd : 0 < q ^ 2 + g * -χ := add_pos_of_pos_of_nonneg hq2 (mul_nonneg hg hD)
  refine ⟨hd, ?_⟩
  intro w
  have he : q ^ 2 + g * -χ = rpaDielectric v χ * q ^ 2 := by
    rw [rpaDielectric, sub_mul, one_mul, mul_right_comm v χ, show v * q ^ 2 = g from
      div_mul_cancel₀ g hq2.ne', mul_neg, sub_eq_add_neg]
  rw [rpa_screening_iff v χ w hp.ne', eq_div_iff hd.ne', he, ← mul_assoc,
    ← eq_div_iff hq2.ne', ← eq_div_iff hp.ne']

end SecondQuantization.Fermionic
