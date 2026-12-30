import LeanCondensedMatter.Math.Analysis.ODE.Linear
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
    (axis : Fin 3) (ℏ c₁ c₂ r : ℝ) [_hbar_ne : NeZero ℏ]
    (hint : IntervalIntegrable W volume (-1) 1)
    (hn : ∀ μ ∈ Set.Ioo (-1 : ℝ) 1, 0 ≤ W μ)
    (hs : 0 < volume (Function.support W ∩ Set.Ioo (-1 : ℝ) 1)) :
    let A := orbitalRate axis ℏ 1 c₁ c₂ r
    let d := continuousDegreeTwoRate W (intervalIntegrable_degreeTwoLoss hint)
    let _hd : 0 < d := (continuousRates_pos_and_degreeTwoRate_lt W hint hn hs).2.1
    let Γ := orbitalRate axis ℏ d⁻¹ c₁ c₂ r
    0 < A →
    (∀ s, 0 ≤ s → HasDerivAt P (-A * Q s) s) →
    (∀ s, 0 ≤ s → HasDerivAt Q (P s - d * Q s) s) →
    Q 0 = P 0 / d →
    ∀ t, 0 ≤ t →
      |P t - P 0 * Real.exp (-(Γ * t))| ≤
        Real.sqrt (A * (P 0 ^ 2 + A * Q 0 ^ 2)) / d *
          (1 - Real.exp (-(Γ * t))) := by
  intro A d hd Γ hA hP hQ hinit t ht
  let a := A / d
  have ha : 0 < a := div_pos hA hd
  have _ha_ne : a ≠ 0 := ha.ne'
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
    ha ht hY hF
  have hY0 : Y 0 = 0 := by simp [Y]
  have hscale : A * (M / d ^ 2) / a = M / d := by
    dsimp only [a]
    field_simp
  rw [hY0, abs_zero, mul_zero, zero_add, hscale] at h
  exact h


private theorem mode_eq_exponential (f : ℝ → ℝ) (rate : ℝ)
    (hf : ∀ u, 0 ≤ u → HasDerivAt f (-rate * f u) u) {t : ℝ} (ht : 0 ≤ t) :
    f t = Real.exp (-(rate * t)) * f 0 := by
  let G (s : ℝ) := Real.exp (rate * s) * f s
  have hG (s : ℝ) (hs : 0 ≤ s) : HasDerivAt G 0 s := by
    have he := ((hasDerivAt_id s).const_mul rate).exp
    apply (he.mul (hf s hs)).congr_deriv
    simp only [id_eq, mul_one]
    ring
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (a := 0) (b := t) (fun s hs => hG s ((Set.uIcc_of_le ht) ▸ hs).1)
    (continuous_const.intervalIntegrable 0 t)
  have hEq : G t = f 0 := by
    simpa only [G, intervalIntegral.integral_zero, mul_zero, Real.exp_zero, one_mul,
      sub_eq_zero] using h.symm
  calc
    f t = Real.exp (-(rate * t)) * G t := by
      change f t = Real.exp (-(rate * t)) * (Real.exp (rate * t) * f t)
      rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]
    _ = _ := by rw [hEq]

private theorem overdamped_rate_facts {A d : ℝ} (hA : 0 < A) (hd : 0 < d)
    (hdisc : 4 * A < d ^ 2) :
    let gap := Real.sqrt (d ^ 2 - 4 * A)
    let slow := (d - gap) / 2
    let fast := (d + gap) / 2
    slow + fast = d ∧ slow * fast = A ∧ slow < fast ∧ A / d < slow ∧
      slow - A / d = slow ^ 2 / d ∧ slow - A / d ≤ 4 * A ^ 2 / d ^ 3 := by
  intro gap slow fast
  have hg : 0 < gap := Real.sqrt_pos_of_pos (sub_pos.mpr hdisc)
  have hglt : gap < d :=
    (Real.sqrt_lt (sub_nonneg.mpr hdisc.le) hd.le).2 (by linarith)
  have hgsq : gap ^ 2 = d ^ 2 - 4 * A := Real.sq_sqrt (sub_nonneg.mpr hdisc.le)
  have hs : 0 < slow := div_pos (sub_pos.mpr hglt) (by norm_num)
  have hsf : slow < fast := by dsimp only [slow, fast]; linarith
  have hsum : slow + fast = d := by dsimp only [slow, fast]; ring
  have hprod : slow * fast = A := by dsimp only [slow, fast]; nlinarith only [hgsq]
  have heq : slow - A / d = slow ^ 2 / d := by
    apply (eq_div_iff hd.ne').2
    calc
      (slow - A / d) * d = slow * d - A := by field_simp
      _ = slow ^ 2 := by rw [← hsum, ← hprod]; ring
  have hslow : slow ≤ 2 * A / d := by
    apply (le_div_iff₀ hd).2
    calc
      slow * d ≤ slow * (2 * fast) :=
        mul_le_mul_of_nonneg_left (by linarith only [hsum, hsf]) hs.le
      _ = 2 * A := by rw [← hprod]; ring
  refine ⟨hsum, hprod, hsf, sub_pos.mp (by rw [heq]; exact div_pos (pow_pos hs 2) hd),
    heq, ?_⟩
  rw [heq]
  calc
    slow ^ 2 / d ≤ (2 * A / d) ^ 2 / d :=
      div_le_div_of_nonneg_right (pow_le_pow_left₀ hs.le hslow 2) hd.le
    _ = 4 * A ^ 2 / d ^ 3 := by ring

private theorem twoMode_exponential_solution (P Q : ℝ → ℝ) {A d slow fast : ℝ}
    (hsum : slow + fast = d) (hprod : slow * fast = A) (hsf : slow < fast)
    (hP : ∀ u, 0 ≤ u → HasDerivAt P (-A * Q u) u)
    (hQ : ∀ u, 0 ≤ u → HasDerivAt Q (P u - d * Q u) u)
    {t : ℝ} (ht : 0 ≤ t) :
    let cSlow := (fast * P 0 - A * Q 0) / (fast - slow)
    let cFast := (A * Q 0 - slow * P 0) / (fast - slow)
    P t = cSlow * Real.exp (-(slow * t)) + cFast * Real.exp (-(fast * t)) ∧
      A * Q t = slow * cSlow * Real.exp (-(slow * t)) +
        fast * cFast * Real.exp (-(fast * t)) := by
  have hne : fast - slow ≠ 0 := (sub_pos.mpr hsf).ne'
  let S (u : ℝ) := (fast * P u - A * Q u) / (fast - slow)
  let F (u : ℝ) := (A * Q u - slow * P u) / (fast - slow)
  have hS (u : ℝ) (hu : 0 ≤ u) : HasDerivAt S (-slow * S u) u := by
    apply ((((hP u hu).const_mul fast).sub ((hQ u hu).const_mul A)).div_const
      (fast - slow)).congr_deriv
    have hp : fast * (-A * Q u) - A * (P u - d * Q u) =
        -slow * (fast * P u - A * Q u) := by
      rw [← hsum, ← hprod]
      ring
    rw [hp]
    simp only [S, mul_div_assoc]
  have hF (u : ℝ) (hu : 0 ≤ u) : HasDerivAt F (-fast * F u) u := by
    apply ((((hQ u hu).const_mul A).sub ((hP u hu).const_mul slow)).div_const
      (fast - slow)).congr_deriv
    have hp : A * (P u - d * Q u) - slow * (-A * Q u) =
        -fast * (A * Q u - slow * P u) := by
      rw [← hsum, ← hprod]
      ring
    rw [hp]
    simp only [F, mul_div_assoc]
  have hSt : S t = ((fast * P 0 - A * Q 0) / (fast - slow)) * Real.exp (-(slow * t)) := by
    simpa only [S, mul_comm] using mode_eq_exponential S slow hS ht
  have hFt : F t = ((A * Q 0 - slow * P 0) / (fast - slow)) * Real.exp (-(fast * t)) := by
    simpa only [F, mul_comm] using mode_eq_exponential F fast hF ht
  have hsumt : P t = S t + F t := by
    dsimp only [S, F]
    field_simp
    ring
  have hquad : A * Q t = slow * S t + fast * F t := by
    dsimp only [S, F]
    field_simp
    ring
  rw [hSt, hFt] at hsumt hquad
  exact ⟨hsumt, by simpa only [mul_assoc] using hquad⟩

set_option maxHeartbeats 800000 in
-- Checking both exponential coefficients unfolds the orbital and collision rates together.
/-- In the strictly overdamped continuous-zonal two-mode model, the polarization
is exactly a sum of two distinct exponentials for arbitrary initial data.
The slow rate is strictly larger than the quasistationary rate. Its excess
is its squared value divided by the degree-two loss rate, bounded by
`4 A² / I₂³`. Initial data can eliminate either mode. This is a statement
about the supplied two-mode equations, not the microscopic parent kinetics. -/
theorem polarization_eq_two_exponentials_of_overdamped_continuousZonalDynamics
    (W P Q : ℝ → ℝ) (axis : Fin 3) (ℏ c₁ c₂ r : ℝ) [_hbar_ne : NeZero ℏ]
    (hint : IntervalIntegrable W volume (-1) 1)
    (hn : ∀ μ ∈ Set.Ioo (-1 : ℝ) 1, 0 ≤ W μ)
    (hsupport : 0 < volume (Function.support W ∩ Set.Ioo (-1 : ℝ) 1)) :
    let A := orbitalRate axis ℏ 1 c₁ c₂ r
    let d := continuousDegreeTwoRate W (intervalIntegrable_degreeTwoLoss hint)
    let hd : 0 < d := (continuousRates_pos_and_degreeTwoRate_lt W hint hn hsupport).2.1
    let Γ := orbitalRate axis ℏ d⁻¹ c₁ c₂ r
    ∀ (hA : 0 < A) (hdisc : 4 * A < d ^ 2),
    have _hgap : 0 ≤ d ^ 2 - 4 * A := sub_nonneg.mpr hdisc.le
    let gap := Real.sqrt (d ^ 2 - 4 * A)
    let slow := (d - gap) / 2
    let fast := (d + gap) / 2
    let _hsep : 0 < fast - slow :=
      sub_pos.mpr (overdamped_rate_facts hA hd hdisc).2.2.1
    let cSlow := (fast * P 0 - A * Q 0) / (fast - slow)
    let cFast := (A * Q 0 - slow * P 0) / (fast - slow)
    (∀ s, 0 ≤ s → HasDerivAt P (-A * Q s) s) →
    (∀ s, 0 ≤ s → HasDerivAt Q (P s - d * Q s) s) →
    Γ < slow ∧ slow < fast ∧
      slow - Γ = slow ^ 2 / d ∧ slow - Γ ≤ 4 * A ^ 2 / d ^ 3 ∧
      ∀ t, 0 ≤ t →
        P t = cSlow * Real.exp (-(slow * t)) + cFast * Real.exp (-(fast * t)) ∧
        A * Q t = slow * cSlow * Real.exp (-(slow * t)) +
          fast * cFast * Real.exp (-(fast * t)) := by
  intro A d hd Γ hA hdisc hgap gap slow fast _hsep cSlow cFast hP hQ
  have hΓ : Γ = A / d := by
    simp only [Γ, A, orbitalRate_eq, mul_one, div_eq_mul_inv]
  obtain ⟨hsum, hprod, hsf, hΓlt, heq, hbound⟩ := overdamped_rate_facts hA hd hdisc
  exact ⟨hΓ.trans_lt hΓlt, hsf, by rw [hΓ]; exact heq, by rw [hΓ]; exact hbound,
    fun _ ht => twoMode_exponential_solution P Q hsum hprod hsf hP hQ ht⟩

private theorem twoMode_eq_of_initial (P Q p q : ℝ → ℝ) {A d : ℝ}
    (hA : 0 < A) (hd : 0 ≤ d)
    (hP : ∀ s, 0 ≤ s → HasDerivAt P (-A * Q s) s)
    (hQ : ∀ s, 0 ≤ s → HasDerivAt Q (P s - d * Q s) s)
    (hp : ∀ s, 0 ≤ s → HasDerivAt p (-A * q s) s)
    (hq : ∀ s, 0 ≤ s → HasDerivAt q (p s - d * q s) s)
    (hP0 : P 0 = p 0) (hQ0 : Q 0 = q 0) {t : ℝ} (ht : 0 ≤ t) :
    P t = p t ∧ Q t = q t := by
  let X (s : ℝ) := P s - p s
  let Y (s : ℝ) := Q s - q s
  have hX0 : X 0 = 0 := sub_eq_zero.mpr hP0
  have hY0 : Y 0 = 0 := sub_eq_zero.mpr hQ0
  have hX (s : ℝ) (hs : 0 ≤ s) : HasDerivAt X (-A * Y s) s := by
    apply ((hP s hs).sub (hp s hs)).congr_deriv
    dsimp only [Y]
    ring
  have hY (s : ℝ) (hs : 0 ≤ s) : HasDerivAt Y (X s - d * Y s) s := by
    apply ((hQ s hs).sub (hq s hs)).congr_deriv
    dsimp only [X, Y]
    ring
  have hYeq (s : ℝ) (hs : 0 ≤ s) : Y s = 0 := by
    have h : |A * Y s| ≤ 0 := by
      simpa [hX0, hY0] using polarizationSlope_le X Y hA.le hd hX hY hs
    exact (mul_eq_zero.mp (abs_nonpos_iff.mp h)).resolve_left hA.ne'
  have hXeq : X t = 0 := by
    have h (s : ℝ) (hs : 0 ≤ s) : HasDerivAt X (-(0 : ℝ) * X s) s := by
      simpa only [hYeq s hs, mul_zero, neg_zero, zero_mul] using hX s hs
    simpa only [hX0, mul_zero] using mode_eq_exponential X 0 h ht
  exact ⟨sub_eq_zero.mp hXeq, sub_eq_zero.mp (hYeq t ht)⟩

private theorem twoMode_eq_shifted_oscillator (P Q X V : ℝ → ℝ) {A d b : ℝ}
    (hA : 0 < A) (hd : 0 ≤ d) (hb : d = 2 * b)
    (hP : ∀ s, 0 ≤ s → HasDerivAt P (-A * Q s) s)
    (hQ : ∀ s, 0 ≤ s → HasDerivAt Q (P s - d * Q s) s)
    (hX : ∀ s, 0 ≤ s → HasDerivAt X (V s) s)
    (hV : ∀ s, 0 ≤ s → HasDerivAt V (-(A - b ^ 2) * X s) s)
    (hX0 : X 0 = P 0) (hV0 : V 0 = b * P 0 - A * Q 0) {t : ℝ} (ht : 0 ≤ t) :
    P t = Real.exp (-(b * t)) * X t ∧
      A * Q t = Real.exp (-(b * t)) * (b * X t - V t) := by
  let e (s : ℝ) := Real.exp (-(b * s))
  let p (s : ℝ) := e s * X s
  let q (s : ℝ) := e s * (b * X s - V s) / A
  have he (s : ℝ) : HasDerivAt e (e s * (-b)) s := by
    simpa only [e, id_eq, mul_one, neg_mul] using ((hasDerivAt_id s).const_mul (-b)).exp
  have hp (s : ℝ) (hs : 0 ≤ s) : HasDerivAt p (-A * q s) s := by
    apply ((he s).mul (hX s hs)).congr_deriv
    dsimp only [q]
    field_simp
    ring
  have hq (s : ℝ) (hs : 0 ≤ s) : HasDerivAt q (p s - d * q s) s := by
    apply (((he s).mul (((hX s hs).const_mul b).sub (hV s hs))).div_const A).congr_deriv
    simp only [p, q, Pi.sub_apply]
    rw [hb]
    field_simp
    ring
  have hp0 : P 0 = p 0 := by simp only [p, e, mul_zero, neg_zero, Real.exp_zero, one_mul, hX0]
  have hq0 : Q 0 = q 0 := by
    simp only [q, e, mul_zero, neg_zero, Real.exp_zero, one_mul, hX0, hV0,
      sub_sub_cancel]
    field_simp
  obtain ⟨hp', hq'⟩ := twoMode_eq_of_initial P Q p q hA hd hP hQ hp hq hp0 hq0 ht
  refine ⟨hp', ?_⟩
  rw [hq']
  dsimp only [q, e]
  field_simp

/-- At the repeated root the exact two-mode polarization has an affine factor
multiplying the exponential. A general initial quadrupole is allowed; the
linear term vanishes only for data on the eigenmode. -/
theorem polarization_eq_critical_of_continuousZonalDynamics
    (W P Q : ℝ → ℝ) (axis : Fin 3) (ℏ c₁ c₂ r : ℝ) [_hbar_ne : NeZero ℏ]
    (hint : IntervalIntegrable W volume (-1) 1)
    (hn : ∀ μ ∈ Set.Ioo (-1 : ℝ) 1, 0 ≤ W μ)
    (hsupport : 0 < volume (Function.support W ∩ Set.Ioo (-1 : ℝ) 1)) :
    let A := orbitalRate axis ℏ 1 c₁ c₂ r
    let d := continuousDegreeTwoRate W (intervalIntegrable_degreeTwoLoss hint)
    let b := d / 2
    let B := b * P 0 - A * Q 0
    A = b ^ 2 →
    (∀ s, 0 ≤ s → HasDerivAt P (-A * Q s) s) →
    (∀ s, 0 ≤ s → HasDerivAt Q (P s - d * Q s) s) →
    ∀ t, 0 ≤ t →
      P t = Real.exp (-(b * t)) * (P 0 + B * t) ∧
        A * Q t = Real.exp (-(b * t)) * (b * (P 0 + B * t) - B) := by
  intro A d b B hc hP hQ t ht
  have hd : 0 < d := (continuousRates_pos_and_angularRateRatio_mem_Ioo W hint hn hsupport).2.1
  have hb : d = 2 * b := by dsimp only [b]; ring
  have hA : 0 < A := by rw [hc]; exact pow_pos (half_pos hd) 2
  let X (s : ℝ) := P 0 + B * s
  let V (_ : ℝ) := B
  have hX (s : ℝ) (_ : 0 ≤ s) : HasDerivAt X (V s) s := by
    simpa only [X, V, id_eq, mul_one] using ((hasDerivAt_id s).const_mul B).const_add (P 0)
  have hV (s : ℝ) (_ : 0 ≤ s) : HasDerivAt V (-(A - b ^ 2) * X s) s := by
    rw [hc, sub_self, neg_zero, zero_mul]
    exact hasDerivAt_const s B
  exact twoMode_eq_shifted_oscillator P Q X V hA hd.le hb hP hQ hX hV
    (by simp only [X, mul_zero, add_zero]) rfl ht

private theorem oscillator_abs_le (x y θ : ℝ) :
    |x * Real.cos θ + y * Real.sin θ| ≤ Real.sqrt (x ^ 2 + y ^ 2) := by
  apply Real.abs_le_sqrt
  calc
    (x * Real.cos θ + y * Real.sin θ) ^ 2 =
        (x ^ 2 + y ^ 2) * (Real.sin θ ^ 2 + Real.cos θ ^ 2) -
          (x * Real.sin θ - y * Real.cos θ) ^ 2 := by ring
    _ ≤ _ := by
      rw [Real.sin_sq_add_cos_sq, mul_one]
      exact sub_le_self _ (sq_nonneg _)

private theorem underdamped_solution (P Q : ℝ → ℝ) {A d b : ℝ}
    (hd : 0 < d) (hb : d = 2 * b) (hc : b ^ 2 < A)
    (hP : ∀ s, 0 ≤ s → HasDerivAt P (-A * Q s) s)
    (hQ : ∀ s, 0 ≤ s → HasDerivAt Q (P s - d * Q s) s) {t : ℝ} (ht : 0 ≤ t) :
    let ν := Real.sqrt (A - b ^ 2)
    let B := (b * P 0 - A * Q 0) / ν
    let X (s : ℝ) := P 0 * Real.cos (ν * s) + B * Real.sin (ν * s)
    let V (s : ℝ) := ν * (-(P 0) * Real.sin (ν * s) + B * Real.cos (ν * s))
    P t = Real.exp (-(b * t)) * X t ∧
      A * Q t = Real.exp (-(b * t)) * (b * X t - V t) ∧
      |P t| ≤ Real.exp (-(b * t)) * Real.sqrt (P 0 ^ 2 + B ^ 2) := by
  intro ν B X V
  have hν : 0 < ν := Real.sqrt_pos_of_pos (sub_pos.mpr hc)
  have hνsq : ν ^ 2 = A - b ^ 2 := Real.sq_sqrt (sub_nonneg.mpr hc.le)
  have hA : 0 < A := (sq_nonneg b).trans_lt hc
  have hX (s : ℝ) (_ : 0 ≤ s) : HasDerivAt X (V s) s := by
    have h := (hasDerivAt_id s).const_mul ν
    apply ((h.cos.const_mul (P 0)).add (h.sin.const_mul B)).congr_deriv
    simp only [V, id_eq, mul_one]
    ring
  have hV (s : ℝ) (_ : 0 ≤ s) : HasDerivAt V (-(A - b ^ 2) * X s) s := by
    have h := (hasDerivAt_id s).const_mul ν
    apply (((h.sin.const_mul (-P 0)).add (h.cos.const_mul B)).const_mul ν).congr_deriv
    simp only [X, id_eq, mul_one, ← hνsq]
    ring
  have hX0 : X 0 = P 0 := by simp only [X, mul_zero, Real.cos_zero, Real.sin_zero, mul_one, add_zero]
  have hV0 : V 0 = b * P 0 - A * Q 0 := by
    simp only [V, B, mul_zero, Real.cos_zero, Real.sin_zero, mul_one, zero_add]
    rw [← mul_div_assoc, mul_div_cancel_left₀ _ hν.ne']
  obtain ⟨hp, hq⟩ := twoMode_eq_shifted_oscillator P Q X V hA hd.le hb hP hQ hX hV hX0 hV0 ht
  refine ⟨hp, hq, ?_⟩
  rw [hp, abs_mul, abs_of_pos (Real.exp_pos _)]
  exact mul_le_mul_of_nonneg_left (oscillator_abs_le (P 0) B (ν * t)) (Real.exp_nonneg _)

/-- With positive continuous degree-two loss and below critical damping, the
two-mode polarization oscillates at `√(A - (I₂/2)²)` under an exponential
envelope with rate `I₂/2`. This holds for arbitrary initial data and does
not identify the envelope with the quasistationary rate or a microscopic
disorder lifetime. -/
theorem polarization_eq_oscillatory_of_continuousZonalDynamics
    (W P Q : ℝ → ℝ) (axis : Fin 3) (ℏ c₁ c₂ r : ℝ) [_hbar_ne : NeZero ℏ]
    (hint : IntervalIntegrable W volume (-1) 1)
    (hn : ∀ μ ∈ Set.Ioo (-1 : ℝ) 1, 0 ≤ W μ)
    (hsupport : 0 < volume (Function.support W ∩ Set.Ioo (-1 : ℝ) 1)) :
    let A := orbitalRate axis ℏ 1 c₁ c₂ r
    let d := continuousDegreeTwoRate W (intervalIntegrable_degreeTwoLoss hint)
    let b := d / 2
    ∀ hc : b ^ 2 < A,
    let ν := Real.sqrt (A - b ^ 2)
    let _hν : 0 < ν := Real.sqrt_pos_of_pos (sub_pos.mpr hc)
    let B := (b * P 0 - A * Q 0) / ν
    let X (s : ℝ) := P 0 * Real.cos (ν * s) + B * Real.sin (ν * s)
    let V (s : ℝ) := ν * (-(P 0) * Real.sin (ν * s) + B * Real.cos (ν * s))
    (∀ s, 0 ≤ s → HasDerivAt P (-A * Q s) s) →
    (∀ s, 0 ≤ s → HasDerivAt Q (P s - d * Q s) s) →
    ∀ t, 0 ≤ t →
      P t = Real.exp (-(b * t)) * X t ∧
        A * Q t = Real.exp (-(b * t)) * (b * X t - V t) ∧
        |P t| ≤ Real.exp (-(b * t)) * Real.sqrt (P 0 ^ 2 + B ^ 2) := by
  intro A d b hc ν _hν B X V hP hQ t ht
  have hd : 0 < d := (continuousRates_pos_and_angularRateRatio_mem_Ioo W hint hn hsupport).2.1
  exact underdamped_solution P Q hd (by dsimp only [b]; ring) hc hP hQ ht

end QuantumTheory.Models.OrbitalRelaxation
