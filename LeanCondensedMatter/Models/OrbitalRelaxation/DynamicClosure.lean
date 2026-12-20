import LeanCondensedMatter.Math.Analysis.ODE
import LeanCondensedMatter.Models.OrbitalRelaxation.ContinuousZonalScattering
import LeanCondensedMatter.Models.OrbitalRelaxation.Finite
import Mathlib.Analysis.Real.Sqrt

set_option linter.style.header false

/-!
# Controlled elimination in a two-mode orbital kinetic model

Here the polarization and quadrupole obey an explicit two-mode ODE rather
than an algebraic quasistationary assumption. The model itself is supplied:
the estimate does not derive a two-mode truncation of the microscopic
density-matrix equation of Sohn, Lee & Lee (PRL 132, 246301, Eqs. (3)–(4)).
-/

namespace QuantumTheory.Models.OrbitalRelaxation

open MeasureTheory

private theorem polarizationSlope_le (P Q : ℝ → ℝ) {A d : ℝ}
    (hA : 0 ≤ A) (hd : 0 ≤ d)
    (hP : ∀ s, 0 ≤ s → HasDerivAt P (-A * Q s) s)
    (hQ : ∀ s, 0 ≤ s → HasDerivAt Q (P s - d * Q s) s)
    {t : ℝ} (ht : 0 ≤ t) :
    |A * Q t| ≤ Real.sqrt (A * (P 0 ^ 2 + A * Q 0 ^ 2)) := by
  let E (s : ℝ) := P s ^ 2 + A * Q s ^ 2
  have hE (s : ℝ) (hs : 0 ≤ s) :
      HasDerivAt E (-(2 * A * d * Q s ^ 2)) s := by
    apply (((hP s hs).pow 2).add (((hQ s hs).pow 2).const_mul A)).congr_deriv
    simp only [Nat.cast_ofNat, Nat.reduceSubDiff, pow_one]
    ring
  have ha : AntitoneOn E (Set.Ici 0) := by
    apply antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici (0 : ℝ))
      (f' := fun s => -(2 * A * d * Q s ^ 2))
    · intro s hs
      exact (hE s hs).continuousAt.continuousWithinAt
    · intro s hs
      exact (hE s (interior_subset hs)).hasDerivWithinAt
    · intro s _
      exact neg_nonpos.mpr (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hA) hd)
        (sq_nonneg _))
  apply Real.abs_le_sqrt
  calc
    (A * Q t) ^ 2 = A * (A * Q t ^ 2) := by ring
    _ ≤ A * E t := mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (sq_nonneg _)) hA
    _ ≤ A * E 0 := mul_le_mul_of_nonneg_left
      (ha (Set.self_mem_Ici (a := (0 : ℝ))) (show t ∈ Set.Ici 0 from ht) ht) hA

/-- The missing time derivative in the quasistationary balance generates an
initial layer plus a bounded tracking error for the two-mode model. -/
theorem quadrupole_error_le_of_twoModeDynamics (P Q : ℝ → ℝ) {A d : ℝ}
    (hA : 0 ≤ A) (hd : 0 < d)
    (hP : ∀ s, 0 ≤ s → HasDerivAt P (-A * Q s) s)
    (hQ : ∀ s, 0 ≤ s → HasDerivAt Q (P s - d * Q s) s)
    {t : ℝ} (ht : 0 ≤ t) :
    |Q t - P t / d| ≤
      Real.exp (-(d * t)) * |Q 0 - P 0 / d| +
        Real.sqrt (A * (P 0 ^ 2 + A * Q 0 ^ 2)) / d ^ 2 *
          (1 - Real.exp (-(d * t))) := by
  let D (s : ℝ) := Q s - P s / d
  have hD (s : ℝ) (hs : 0 ≤ s) : HasDerivAt D (-d * D s + (A * Q s / d)) s := by
    apply ((hQ s hs).sub ((hP s hs).div_const d)).congr_deriv
    dsimp only [D]
    field_simp
    ring
  have hF (s : ℝ) (hs : 0 ≤ s) :
      |A * Q s / d| ≤ Real.sqrt (A * (P 0 ^ 2 + A * Q 0 ^ 2)) / d := by
    rw [abs_div, abs_of_pos hd]
    exact div_le_div_of_nonneg_right (polarizationSlope_le P Q hA hd.le hP hQ hs) hd.le
  simpa only [D, div_div, ← pow_two] using
    Real.abs_le_exp_decay_add_of_hasDerivAt D (fun s => A * Q s / d) hd ht hD hF

/-- For a positive continuous zonal collision rate the specified kinetic ODE
has a uniform bound on the error of the quasistationary polarization law,
starting at the stationary quadrupole. The matrix coefficient is the
existing fixed-radius double commutator at unit degree-two time. No
microscopic closure, Fermi-surface replacement, or clean limit is assumed. -/
theorem polarization_error_le_of_continuousZonalDynamics (W P Q : ℝ → ℝ)
    (axis : Fin 3) (ℏ c₁ c₂ r : ℝ)
    (hint : IntervalIntegrable W volume (-1) 1)
    (hn : ∀ μ ∈ Set.Ioo (-1 : ℝ) 1, 0 ≤ W μ)
    (hs : 0 < volume (Function.support W ∩ Set.Ioo (-1 : ℝ) 1)) :
    let A := orbitalRate axis ℏ 1 c₁ c₂ r
    let d := continuousDegreeTwoRate W
    let Γ := orbitalRate axis ℏ d⁻¹ c₁ c₂ r
    0 < A →
    (∀ s, 0 ≤ s → HasDerivAt P (-A * Q s) s) →
    (∀ s, 0 ≤ s → HasDerivAt Q (P s - d * Q s) s) →
    Q 0 = P 0 / d →
    ∀ t, 0 ≤ t →
      |P t - P 0 * Real.exp (-(Γ * t))| ≤
        Real.sqrt (A * (P 0 ^ 2 + A * Q 0 ^ 2)) / d *
          (1 - Real.exp (-(Γ * t))) := by
  intro A d Γ hA hP hQ hinit t ht
  have hd : 0 < d := (continuousRates_pos_and_angularRateRatio_mem_Ioo W hint hn hs).2.1
  let a := A / d
  have hΓ : Γ = a := by
    simp only [Γ, a, A, orbitalRate_eq, mul_one, div_eq_mul_inv]
  rw [hΓ]
  let M := Real.sqrt (A * (P 0 ^ 2 + A * Q 0 ^ 2))
  let D (s : ℝ) := Q s - P s / d
  let Y (s : ℝ) := P s - P 0 * Real.exp (-(a * s))
  have hY (s : ℝ) (hs' : 0 ≤ s) : HasDerivAt Y (-a * Y s + -(A * D s)) s := by
    have he : HasDerivAt (fun u : ℝ => Real.exp (-(a * u)))
        (Real.exp (-(a * s)) * (-a)) s := by
      simpa only [id_eq, mul_one, neg_mul] using ((hasDerivAt_id s).const_mul (-a)).exp
    apply ((hP s hs').sub (he.const_mul (P 0))).congr_deriv
    simp only [Y, D, a]
    field_simp
    ring
  have hD (s : ℝ) (hs' : 0 ≤ s) : |D s| ≤ M / d ^ 2 := by
    have h := quadrupole_error_le_of_twoModeDynamics P Q hA.le hd hP hQ hs'
    have hz : Q 0 - P 0 / d = 0 := sub_eq_zero.mpr hinit
    rw [hz, abs_zero, mul_zero, zero_add] at h
    exact h.trans (mul_le_of_le_one_right (div_nonneg (Real.sqrt_nonneg _) (sq_nonneg _))
      (sub_le_self _ (Real.exp_nonneg _)))
  have hF (s : ℝ) (hs' : 0 ≤ s) : |-(A * D s)| ≤ A * (M / d ^ 2) := by
    rw [abs_neg, abs_mul, abs_of_pos hA]
    exact mul_le_mul_of_nonneg_left (hD s hs') hA.le
  have h := Real.abs_le_exp_decay_add_of_hasDerivAt Y (fun s => -(A * D s))
    (div_pos hA hd) ht hY hF
  have hY0 : Y 0 = 0 := by simp [Y]
  have hscale : A * (M / d ^ 2) / a = M / d := by
    dsimp only [a]
    field_simp
  rw [hY0, abs_zero, mul_zero, zero_add, hscale] at h
  exact h

end QuantumTheory.Models.OrbitalRelaxation
