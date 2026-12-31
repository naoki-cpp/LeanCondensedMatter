import LeanCondensedMatter.Math.Analysis.SpecialFunctions.Bessel.MixedMoment

set_option linter.style.header false

/-!
# Cancellation at equal Bessel frequencies

The simultaneous translation of two positive arguments differentiates the scalar
product of the two Bessel vectors without an oscillatory leading term. This gives
a bound for the centered difference uniform in the large radius.
-/

namespace BesselRadialMoments

noncomputable section
open MeasureTheory Filter BesselHypergeometric
open scoped Topology

local notation "J₀" => (fun x : ℝ => Complex.besselJ 0 x)
local notation "J₁" => (fun x : ℝ => Complex.besselJ 1 x)

private theorem exists_product_bound :
    ∃ K : ℝ, 0 < K ∧ ∀ s : ℝ, 4 ≤ s → ∀ x y : ℝ, s / 2 ≤ x → s / 2 ≤ y →
      ‖J₀ x * J₀ y‖ ≤ K / s ∧ ‖J₁ x * J₀ y‖ ≤ K / s ∧ ‖J₁ x * J₁ y‖ ≤ K / s := by
  obtain ⟨C, hC⟩ := exists_besselJ_energy_bound
  let K := 2 * (|C| + 1)
  refine ⟨K, by unfold K; positivity, ?_⟩
  intro s hs x y hx hy
  have hs' : 0 < s := by linarith
  have h (t : ℝ) (ht : s / 2 ≤ t) : ‖J₀ t‖ ^ 2 + ‖J₁ t‖ ^ 2 ≤ K / s := by
    have _ht : 0 < t := by linarith
    refine (hC t (by linarith)).trans ?_
    apply (div_le_div_iff₀ (by linarith : 0 < t) hs').mpr
    unfold K
    nlinarith [mul_le_mul_of_nonneg_right (le_abs_self C) hs'.le, abs_nonneg C]
  have hxy (a b : ℝ) (ha : a^2 ≤ K / s) (hb : b^2 ≤ K / s) : a * b ≤ K / s := by
    nlinarith [sq_nonneg (a - b)]
  have hu (t : ℝ) (ht : s / 2 ≤ t) := (le_add_of_nonneg_right (sq_nonneg _)).trans (h t ht)
  have hv (t : ℝ) (ht : s / 2 ≤ t) := (le_add_of_nonneg_left (sq_nonneg _)).trans (h t ht)
  simp only [norm_mul]
  exact ⟨hxy _ _ (hu x hx) (hu y hy), hxy _ _ (hv x hx) (hu y hy), hxy _ _ (hv x hx) (hv y hy)⟩

private def translatedPair (z t : ℝ) : ℂ := J₀ t * J₀ (t + z) + J₁ t * J₁ (t + z)

private theorem translated_deriv (z t : ℝ) (ht : 0 < t) (hz : 0 < t + z) :
    HasDerivAt (translatedPair z)
      (-(J₁ t * J₁ (t + z)) * ((t : ℂ)⁻¹ + ((t + z : ℝ) : ℂ)⁻¹)) t := by
  have h (f : ℝ → ℂ) (v : ℂ) (hf : HasDerivAt f v (t + z)) :
      HasDerivAt (fun a => f (a + z)) v t := by
    simpa only [Function.comp_def, one_smul] using hf.scomp t ((hasDerivAt_id' t).add_const z)
  apply (((besselJ_zero_hasDerivAt t).comp_ofReal.mul
    (h J₀ _ (besselJ_zero_hasDerivAt (↑(t + z) : ℂ)).comp_ofReal)).add
    ((hasDerivAt_besselJ_one_real ht).mul (h J₁ _ (hasDerivAt_besselJ_one_real hz)))).congr_deriv
  simp only [div_eq_mul_inv]
  ring

private theorem translated_diff (s z K : ℝ) (hs : 4 ≤ s) (hz : 0 ≤ z) (hz' : z ≤ s / 2)
    (h : ∀ x y : ℝ, s / 2 ≤ x → s / 2 ≤ y → ‖J₁ x * J₁ y‖ ≤ K / s) :
    ‖translatedPair z s - translatedPair z (s - z)‖ ≤ K / s * (4 / s) * z := by
  have hs' : 0 < s := by linarith
  have ht_ne (t : ℝ) (ht : s / 2 ≤ t) : (t : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (show 0 < t by linarith).ne'
  have hb (t : ℝ) (ht : s / 2 ≤ t) : ‖(t : ℂ)⁻¹‖ ≤ 2 / s := by
    have ht' : 0 < t := by linarith
    rw [norm_inv, Complex.norm_real, Real.norm_of_nonneg ht'.le, ← one_div]
    exact (div_le_div_iff₀ ht' hs').2 (by linarith)
  have hd (t : ℝ) (ht : t ∈ Set.Ici (s / 2)) : DifferentiableAt ℝ (translatedPair z) t := by
    change s / 2 ≤ t at ht
    have _ht := ht_ne t ht
    have _htz := ht_ne (t + z) (by linarith)
    exact (translated_deriv z t (by linarith) (by linarith)).differentiableAt
  have he := (convex_Ici (s / 2)).norm_image_sub_le_of_norm_deriv_le
    (f := translatedPair z) (C := K / s * (4 / s)) hd
    (by
      intro t ht
      change s / 2 ≤ t at ht
      have _hd := hd t ht
      have _ht := ht_ne t ht
      have _htz := ht_ne (t + z) (by linarith)
      rw [(translated_deriv z t (by linarith) (by linarith)).deriv, norm_mul, norm_neg]
      apply mul_le_mul (h t (t+z) ht (by linarith)) _ (norm_nonneg _)
        ((norm_nonneg _).trans (h t t ht ht))
      exact (norm_add_le _ _).trans ((add_le_add (hb t ht) (hb (t+z) (by linarith))).trans
        (by apply le_of_eq; ring)))
    (show s - z ∈ Set.Ici (s / 2) by exact show s / 2 ≤ s - z by linarith)
    (show s ∈ Set.Ici (s / 2) by exact show s / 2 ≤ s by linarith)
  simpa [Real.norm_of_nonneg hz] using he

private theorem shifted_diff (s z K : ℝ) (hs : 4 ≤ s) (hz : 0 ≤ z) (hz' : z ≤ s / 2)
    (h : ∀ x y : ℝ, s / 2 ≤ x → s / 2 ≤ y → ‖J₁ x * J₁ y‖ ≤ K / s) :
    ‖J₁ s * J₀ (s + z) - J₁ s * J₀ (s - z)‖ ≤ K / s * (2 * z) := by
  have he := (convex_Ici (s / 2)).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun t => J₁ s * J₀ t) (f' := fun t => J₁ s * -J₁ t) (C := K / s)
    (fun t _ => ((besselJ_zero_hasDerivAt t).comp_ofReal.const_mul _).hasDerivWithinAt)
    (by
      intro t ht
      rw [mul_neg, norm_neg]
      exact h s t (by linarith) ht)
    (show s - z ∈ Set.Ici (s / 2) by exact show s / 2 ≤ s - z by linarith)
    (show s + z ∈ Set.Ici (s / 2) by exact show s / 2 ≤ s + z by linarith)
  rw [show s + z - (s - z) = 2 * z by ring, Real.norm_of_nonneg (by positivity)] at he
  exact he

/-- A common bound at and around the unit frequency, with cancellation of
the rapidly oscillating term in a centered difference. -/
theorem exists_besselPair_bound :
    ∃ K : ℝ, 0 < K ∧ ∀ s : ℝ, 4 ≤ s →
      (∀ x : ℝ, 1 / 2 ≤ x → x ≤ 2 → ‖besselPair s x‖ ≤ K) ∧
      ∀ u : ℝ, 0 ≤ u → u ≤ 1 / 2 →
        ‖besselPair s (1 + u) - besselPair s (1 - u)‖ ≤ K * u := by
  obtain ⟨C, hC, h⟩ := exists_product_bound
  refine ⟨8 * C, by positivity, ?_⟩
  intro s hs
  have hs' : 0 < s := by linarith
  have hss : s / 2 ≤ s := by linarith
  have hv (x y : ℝ) (hx : s / 2 ≤ x) (hy : s / 2 ≤ y) := (h s hs x y hx hy).2.2
  constructor
  · intro x hx hx'
    obtain ⟨h₀, h₁, h₂⟩ := h s hs s (x * s) hss (by nlinarith)
    rw [show besselPair s x = (s : ℂ) * (J₀ s * J₀ (x*s)) - J₁ s * J₀ (x*s) +
      (s : ℂ) * x * (J₁ s * J₁ (x*s)) by unfold besselPair; ring]
    refine (norm_add_le _ _).trans ((add_le_add (norm_sub_le _ _) le_rfl).trans ?_)
    rw [norm_mul (s : ℂ), norm_mul ((s : ℂ) * x), norm_mul (s : ℂ), Complex.norm_real,
      Complex.norm_real, Real.norm_of_nonneg hs'.le, Real.norm_of_nonneg (show 0 ≤ x by linarith)]
    refine (add_le_add (add_le_add (mul_le_mul_of_nonneg_left h₀ hs'.le) h₁)
      (mul_le_mul_of_nonneg_left h₂ (by nlinarith))).trans ?_
    field_simp
    nlinarith
  · intro u hu hu'
    let z := s * u
    have hz : 0 ≤ z := mul_nonneg hs'.le hu
    have hz' : z ≤ s / 2 := by unfold z; nlinarith
    have he :
        besselPair s (1 + u) - besselPair s (1 - u) =
          (s : ℂ) * (translatedPair z s - translatedPair z (s - z)) -
            (J₁ s * J₀ (s + z) - J₁ s * J₀ (s - z)) +
            z * (J₁ s * J₁ (s + z) + J₁ s * J₁ (s - z)) := by
      unfold besselPair translatedPair
      rw [show (1 + u) * s = s + z by unfold z; ring,
        show (1 - u) * s = s - z by unfold z; ring, sub_add_cancel]
      unfold z
      push_cast
      ring
    rw [he]
    refine (norm_add_le _ _).trans ((add_le_add (norm_sub_le _ _) le_rfl).trans ?_)
    rw [norm_mul (s : ℂ), norm_mul (z : ℂ), Complex.norm_real, Complex.norm_real,
      Real.norm_of_nonneg hs'.le, Real.norm_of_nonneg hz]
    refine (add_le_add (add_le_add
      (mul_le_mul_of_nonneg_left (translated_diff s z C hs hz hz' hv) hs'.le)
      (shifted_diff s z C hs hz hz' hv))
      (mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (add_le_add
        (hv s (s+z) hss (by linarith)) (hv s (s-z) hss (by linarith)))) hz)).trans ?_
    unfold z
    field_simp
    linarith
end
end BesselRadialMoments
