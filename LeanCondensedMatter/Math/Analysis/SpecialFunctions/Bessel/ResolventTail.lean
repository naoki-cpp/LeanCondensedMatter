import LeanCondensedMatter.Math.Analysis.SpecialFunctions.Bessel.MixedMoment

set_option linter.style.header false

/-!
# Oscillatory resolvent away from the unit frequency

An integration by parts gives a bound uniform in the upper endpoint. The
absolute error is controlled by the variation of the rational function
`x/(1-x²)` on either side of its pole.
-/

namespace BesselRadialMoments
noncomputable section
open MeasureTheory Filter BesselHypergeometric PolarRadialKernels
open scoped Topology

local notation "J₀" => (fun x : ℝ => Complex.besselJ 0 x)
local notation "J₁" => (fun x : ℝ => Complex.besselJ 1 x)

local notation "J₂" => (fun x : ℝ => Complex.besselJ 2 x)

private theorem norm_besselJ_one_le_one (x : ℝ) : ‖J₁ x‖ ≤ 1 := by
  have h := polarFourierAngularKernel_norm_le 1 x
  rw [polarFourierAngularKernel_eq_besselJ, pow_one, Nat.cast_one, norm_mul, norm_mul,
    Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)] at h
  exact (mul_le_mul_iff_right₀ (by positivity : 0 < 2 * Real.pi)).mp (by simpa using h)

/-- Zero extension of the radial Jacobian times the resolvent off the unit shell.
The assigned values at ±1 are excluded from both integration intervals. -/
def radialResolventWeight (x : ℝ) : ℂ :=
  if 1 - (x : ℂ) ^ 2 = 0 then 0 else (x : ℂ) / (1 - (x : ℂ) ^ 2)

theorem radialResolventWeight_eq {x : ℝ} (hx : 1 - (x : ℂ) ^ 2 ≠ 0) :
    radialResolventWeight x = (x : ℂ) / (1 - (x : ℂ) ^ 2) := ite_eq_right hx

theorem continuousOn_radialResolventWeight {a b : ℝ} (hn : ∀ x ∈ Set.Icc a b, 1 - x ^ 2 ≠ 0) :
    ContinuousOn radialResolventWeight (Set.Icc a b) := by
  have h (x) (hx : x ∈ Set.Icc a b) : 1 - (x : ℂ) ^ 2 ≠ 0 := by exact_mod_cast hn x hx
  exact (Complex.continuous_ofReal.continuousOn.div
    (continuous_const.sub (Complex.continuous_ofReal.pow 2)).continuousOn h).congr
      (fun x hx => radialResolventWeight_eq (h x hx))

private def numerator (s x : ℝ) : ℂ :=
  ((J₀ s - J₂ s) / 2) * (x * J₁ (s*x)) - J₁ s * J₀ (s*x)

private def primitive (s x : ℝ) : ℂ :=
  if 1 - (x : ℂ) ^ 2 = 0 then 0 else
  numerator s x / (1 - (x : ℂ) ^ 2) + J₁ s * J₀ (s*x)

private def correction (s x : ℝ) : ℂ :=
  if 1 - (x : ℂ) ^ 2 = 0 then 0 else
  2 * (x : ℂ) * numerator s x / (1 - (x : ℂ) ^ 2)^2

private theorem derivative_primitive {s x : ℝ} (hs : 0 < s) (hx : 1 - x ^ 2 ≠ 0) :
    HasDerivAt (primitive s)
      (radialResolventWeight x * besselPair s x + correction s x) x := by
  have hn : 1 - (x : ℂ) ^ 2 ≠ 0 := by exact_mod_cast hx
  have h := (hasDerivAt_scaled_besselJ_zero s x).const_mul (J₁ s)
  have hq := ((hasDerivAt_mul_scaled_besselJ_one s x).const_mul
    ((J₀ s - J₂ s) / 2)).sub h
  have hc : Continuous (fun t : ℝ => 1 - (t : ℂ)^2) :=
    continuous_const.sub (Complex.continuous_ofReal.pow 2)
  refine (((hq.div (((hasDerivAt_id' x).ofReal_comp.pow 2).const_sub (1 : ℂ)) hn).add h).congr_deriv
    ?_).congr_of_eventuallyEq ?_
  · have hs' := Complex.ofReal_ne_zero.mpr hs.ne'
    have hrec : 2 * J₁ s = (s : ℂ) * (J₀ s + J₂ s) := by
      simpa using besselJ_nat_recurrence 0 (s : ℂ)
    have he : (J₀ s - J₂ s) / 2 = J₀ s - J₁ s / (s : ℂ) := by
      rw [eq_sub_iff_add_eq, add_comm, ← eq_sub_iff_add_eq, div_eq_iff hs']
      linear_combination hrec / 2
    simp only [Pi.sub_apply, Pi.pow_apply, Complex.ofReal_one, besselPair, radialResolventWeight_eq hn,
      correction, ite_eq_right hn, numerator, mul_comm x s, he]
    field_simp
    ring
  · filter_upwards [hc.continuousAt.eventually_ne hn] with t ht
    simp only [primitive, ite_eq_right ht, numerator, Pi.add_apply, Pi.div_apply, Pi.sub_apply,
      Pi.pow_apply]

/-- Sum of the absolute values of the two Bessel coefficients in the primitive.
At positive radius these are the derivative of J₁ and J₁ itself. -/
def besselPairCoefficientNorm (s : ℝ) : ℝ := ‖(J₀ s - J₂ s) / 2‖ + ‖J₁ s‖

theorem tendsto_besselPairCoefficientNorm : Tendsto besselPairCoefficientNorm atTop (𝓝 0) := by
  have h : Tendsto J₀ atTop (𝓝 0) := by simpa using tendsto_besselJ_nat 0
  have g : Tendsto J₁ atTop (𝓝 0) := by simpa using tendsto_besselJ_nat 1
  have k : Tendsto J₂ atTop (𝓝 0) := by simpa using tendsto_besselJ_nat 2
  change Tendsto (fun t => besselPairCoefficientNorm t) _ _
  simpa [besselPairCoefficientNorm] using (((h.sub k).div_const 2).norm.add g.norm)

private theorem size_nonneg (s : ℝ) : 0 ≤ besselPairCoefficientNorm s := add_nonneg (norm_nonneg _) (norm_nonneg _)

private theorem norm_numerator (s x : ℝ) (hx : 0 ≤ x) :
    ‖numerator s x‖ ≤ besselPairCoefficientNorm s * (x + 1) := by
  apply (norm_sub_le _ _).trans
  rw [norm_mul, norm_mul (J₁ s), norm_mul (x : ℂ), Complex.norm_real, Real.norm_of_nonneg hx]
  refine (add_le_add (mul_le_mul_of_nonneg_left
    (mul_le_of_le_one_right hx (norm_besselJ_one_le_one _)) (norm_nonneg _))
    (mul_le_of_le_one_right (norm_nonneg _) (norm_besselJ_zero_le_one _))).trans ?_
  unfold besselPairCoefficientNorm
  nlinarith [norm_nonneg ((J₀ s - J₂ s) / 2), norm_nonneg (J₁ s)]

private theorem gap_ne {x δ : ℝ} (hx : 0 ≤ x) (hd : 0 < δ) (h : δ ≤ |1 - x|) :
    1 - x ^ 2 ≠ 0 := by
  intro he
  have h₁ : x = 1 := by nlinarith
  simpa [h₁, hd.not_ge] using h

private theorem endpoint_bound {x δ : ℝ} (hx : 0 ≤ x) (hd : 0 < δ) (h : δ ≤ |1 - x|) :
    have _hn := gap_ne hx hd h
    (x + 1) / |1 - x ^ 2| ≤ 1 / δ := by
  intro hn
  have _hp : 0 < x + 1 := by positivity
  have _ha := hd.trans_le h
  have _hx := abs_pos.mp _ha
  rw [show 1 - x ^ 2 = (1 - x) * (x + 1) by ring, abs_mul, abs_of_pos (show 0 < x+1 by positivity)]
  field_simp
  exact h

private theorem norm_primitive (s : ℝ) {x δ : ℝ} (hx : 0 ≤ x) (hd : 0 < δ) (h : δ ≤ |1 - x|) :
    ‖primitive s x‖ ≤ besselPairCoefficientNorm s * (1 / δ + 1) := by
  have hx' := gap_ne hx hd h
  have hn : 1 - (x : ℂ) ^ 2 ≠ 0 := by exact_mod_cast hx'
  rw [primitive, ite_eq_right hn]
  refine (norm_add_le _ _).trans ?_
  rw [norm_div, norm_mul (J₁ s), show 1 - (x : ℂ)^2 = ((1 - x^2 : ℝ) : ℂ) by simp,
    Complex.norm_real, Real.norm_eq_abs, mul_add, mul_one]
  apply add_le_add
  · refine (div_le_div_of_nonneg_right (norm_numerator s x hx) (abs_nonneg _)).trans ?_
    rw [mul_div_assoc]
    exact mul_le_mul_of_nonneg_left (endpoint_bound hx hd h) (size_nonneg s)
  · exact (mul_le_of_le_one_right (norm_nonneg _) (norm_besselJ_zero_le_one _)).trans
      (le_add_of_nonneg_left (norm_nonneg _))

private def majorant (s x : ℝ) : ℝ :=
  if 1 - x ^ 2 = 0 then 0 else 4 * besselPairCoefficientNorm s * ((1 + x ^ 2) / (1 - x ^ 2)^2)

private theorem norm_correction (s x : ℝ) (hx : 0 ≤ x) (hn : 1 - x ^ 2 ≠ 0) :
    ‖correction s x‖ ≤ majorant s x := by
  have hn' : 1 - (x : ℂ) ^ 2 ≠ 0 := by exact_mod_cast hn
  rw [correction, ite_eq_right hn', majorant, ite_eq_right hn]
  rw [norm_div, norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hx, norm_pow,
    show 1 - (x : ℂ)^2 = ((1 - x^2 : ℝ) : ℂ) by simp, Complex.norm_real,
    Real.norm_eq_abs, sq_abs, ← mul_div_assoc]
  rw [show ‖(2 : ℂ)‖ = 2 by norm_num]
  apply div_le_div_of_nonneg_right _ (sq_nonneg _)
  refine (mul_le_mul_of_nonneg_left (norm_numerator s x hx) (by positivity)).trans ?_
  nlinarith [mul_nonneg (size_nonneg s) (sq_nonneg (x - 1)), size_nonneg s,
    mul_nonneg (size_nonneg s) hx]

private theorem integral_majorant (s a b δ : ℝ) (hab : a ≤ b) (ha : 0 ≤ a) (hd : 0 < δ)
    (h : ∀ x ∈ Set.Icc a b, δ ≤ |1 - x|) (hn : ∀ x ∈ Set.Icc a b, 1 - x ^ 2 ≠ 0) :
    IntervalIntegrable (majorant s) volume a b ∧
    (∫ x in a..b, majorant s x) ≤ 8 * besselPairCoefficientNorm s * (1 / δ) := by
  have hi : IntervalIntegrable (majorant s) volume a b := by
    apply ContinuousOn.intervalIntegrable_of_Icc hab
    have hc := (continuous_const (y := (1 : ℝ))).add ((show Continuous (fun x : ℝ => x) from continuous_id).pow 2)
    have hd' := ((continuous_const (y := (1 : ℝ))).sub ((show Continuous (fun x : ℝ => x) from continuous_id).pow 2)).pow 2
    exact ((continuous_const (y := 4 * besselPairCoefficientNorm s)).continuousOn.mul
      (hc.continuousOn.div hd'.continuousOn (fun x hx => pow_ne_zero 2 (hn x hx)))).congr
        (fun x hx => ite_eq_right (hn x hx))
  refine ⟨hi, ?_⟩
  let w (x : ℝ) := if 1 - x ^ 2 = 0 then 0 else x / (1 - x ^ 2)
  have hp (x : ℝ) (hx : x ∈ Set.uIcc a b) :
      HasDerivAt (fun t => 4 * besselPairCoefficientNorm s * w t) (majorant s x) x := by
    rw [Set.uIcc_of_le hab] at hx
    have hx' := hn x hx
    have hc : Continuous (fun t : ℝ => 1 - t ^ 2) := by fun_prop
    refine ((((hasDerivAt_id' x).div (((hasDerivAt_id' x).pow 2).const_sub 1)
      hx').const_mul (4 * besselPairCoefficientNorm s)).congr_deriv ?_).congr_of_eventuallyEq ?_
    · simp only [majorant, ite_eq_right hx', Pi.pow_apply]
      apply congrArg (fun y => 4 * besselPairCoefficientNorm s * (y / (1 - x ^ 2) ^ 2))
      ring
    · filter_upwards [hc.continuousAt.eventually_ne hx'] with t ht
      simp only [w, ite_eq_right ht, Pi.div_apply, Pi.pow_apply]
  have he (x : ℝ) (hx : x ∈ Set.Icc a b) : |w x| ≤ 1 / δ := by
    have hx' := hn x hx
    rw [show w x = x / (1 - x ^ 2) from ite_eq_right hx', abs_div, abs_of_nonneg (ha.trans hx.1)]
    exact (div_le_div_of_nonneg_right (by linarith : x ≤ x + 1) (abs_nonneg _)).trans
      (endpoint_bound (ha.trans hx.1) hd (h x hx))
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hp hi, ← mul_sub]
  have h₁ := (abs_le.mp (he b ⟨hab, le_rfl⟩)).2
  have h₂ := (abs_le.mp (he a ⟨le_rfl, hab⟩)).1
  nlinarith [mul_le_mul_of_nonneg_left (sub_le_sub h₁ h₂) (size_nonneg s)]


theorem away_ne {a b δ : ℝ} (ha : 0 ≤ a) (hd : 0 < δ)
    (h : ∀ x ∈ Set.Icc a b, δ ≤ |1 - x|) :
    ∀ x ∈ Set.Icc a b, 1 - x ^ 2 ≠ 0 := by
  exact fun x hx => gap_ne (ha.trans hx.1) hd (h x hx)

/-- Uniform bound for any positive interval separated from the pole. -/
theorem norm_integral_besselPair_away (s a b δ : ℝ) (hs : 0 < s) (hab : a ≤ b)
    (ha : 0 ≤ a) (hd : 0 < δ) (h : ∀ x ∈ Set.Icc a b, δ ≤ |1 - x|) :
    ‖∫ x in a..b, radialResolventWeight x * besselPair s x‖ ≤
      besselPairCoefficientNorm s * (10 * (1 / δ) + 2) := by
  have hn := away_ne ha hd h
  have hf := ((continuousOn_radialResolventWeight hn).mul
    (continuous_besselPair_right s).continuousOn).intervalIntegrable_of_Icc hab (μ := volume)
  have hg : IntervalIntegrable (correction s) volume a b := by
    have hn' : Continuous (numerator s) :=
      (continuous_const.mul (Complex.continuous_ofReal.mul
        (continuous_besselJ_one_real.comp ((continuous_const (y := s)).mul continuous_id)))).sub
        (continuous_const.mul (continuous_besselJ_zero_real.comp
          ((continuous_const (y := s)).mul continuous_id)))
    apply ContinuousOn.intervalIntegrable_of_Icc hab
    have hgap (x) (hx : x ∈ Set.Icc a b) : 1 - (x : ℂ) ^ 2 ≠ 0 := by exact_mod_cast hn x hx
    exact ((((continuous_const (y := (2 : ℂ))).mul Complex.continuous_ofReal).mul hn').continuousOn.div
      (((continuous_const (y := (1 : ℂ))).sub (Complex.continuous_ofReal.pow 2)).pow 2).continuousOn
        (fun x hx => pow_ne_zero 2 (hgap x hx))).congr (fun x hx => ite_eq_right (hgap x hx))
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := a) (b := b)
    (f := primitive s) (f' := fun x => radialResolventWeight x * besselPair s x + correction s x)
    (fun x hx => derivative_primitive hs (hn x (by rwa [Set.uIcc_of_le hab] at hx)))
    (hf.add hg)
  rw [intervalIntegral.integral_add (f := fun x => radialResolventWeight x * besselPair s x) hf hg, ← eq_sub_iff_add_eq] at he
  obtain ⟨hi, hm⟩ := integral_majorant s a b δ hab ha hd h hn
  have hc : ‖∫ x in a..b, correction s x‖ ≤ 8 * besselPairCoefficientNorm s * (1 / δ) :=
    (intervalIntegral.norm_integral_le_of_norm_le hab
      (Eventually.of_forall (fun x hx => norm_correction s x (ha.trans hx.1.le) (hn x ⟨hx.1.le, hx.2⟩))) hi).trans hm
  rw [he]
  refine (norm_sub_le _ _).trans ((add_le_add ((norm_sub_le _ _).trans
    (add_le_add (norm_primitive s (ha.trans hab) hd (h b ⟨hab, le_rfl⟩))
      (norm_primitive s ha hd (h a ⟨le_rfl, hab⟩)))) hc).trans ?_)
  apply le_of_eq
  ring
end
end BesselRadialMoments
