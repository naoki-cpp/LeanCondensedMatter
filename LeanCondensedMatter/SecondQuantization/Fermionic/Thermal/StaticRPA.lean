import LeanCondensedMatter.SecondQuantization.Fermionic.Thermal.Lindhard
import Mathlib.Tactic.Ring

set_option linter.style.header false

/-!
# Static screening in the random phase approximation

We assume the RPA feedback equation for a single momentum transfer.
The finite Lindhard sum is extensive, so the polarization entering the
dielectric function is the sum per unit volume, as in
[Tafuri et al., Eq. (10.179)](https://arxiv.org/pdf/2507.09229#page=315).
-/

namespace SecondQuantization.Fermionic

/-- Dielectric function for bare interaction v and polarization χ per unit volume. -/
noncomputable def rpaDielectric (v χ : ℝ) : ℝ := 1 - v * χ

/-- Solve the RPA feedback equation without assuming convergence of a geometric series. -/
theorem rpa_screening_iff (v χ w : ℝ) (h : rpaDielectric v χ ≠ 0) :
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

end SecondQuantization.Fermionic
