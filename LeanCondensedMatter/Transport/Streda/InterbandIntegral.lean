import LeanCondensedMatter.Transport.Streda.InterbandPole
import LeanCondensedMatter.Math.Analysis.Lorentzian.DoublePole
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

set_option linter.style.header false

/-!
# Finite-window interband Bastin integrals

The full ordered non-equal-energy pair integral is assembled from disjoint
source and target windows and the intervals separated from both poles.
The width-scaled source double pole and the off-shell intervals vanish in
the zero-broadening limit; the isolated target-pole value remains.
-/

namespace QuantumTheory.Transport

noncomputable section

open Filter

/-- The complementary source-centered interband window has vanishing
complex Bastin integral as broadening tends to zero from above. The target
pole must lie outside the window; a continuous weight is sufficient because
the width-scaled squared source resolvent has cancelling complex mass.
This is not a statement about equal-energy pairs. -/
theorem tendsto_integral_weighted_scalarBastinBandPairContribution_sourceCentered_zero
    (source target radius : ℝ) (forward reverse : ℂ) (weight : ℝ → ℂ)
    (hradius : 0 < radius) (hgap : radius < |source - target|)
    (hweight : ContinuousOn weight (Set.Icc (-radius) radius)) :
    Tendsto (fun Γ : ℝ =>
      have _hi : IntervalIntegrable (fun x => weight x *
          scalarBastinBandPairContribution source target (source + x) Γ forward reverse)
          MeasureTheory.volume (-radius) radius :=
        (hweight.mul ((continuous_scalarBastinBandPairContribution_fixed_width
        source target Γ forward reverse).comp
          ((continuous_const (y := source)).add continuous_id)).continuousOn).intervalIntegrable_of_Icc
            (μ := MeasureTheory.volume) (by linarith)
      ∫ x in -radius..radius, weight x *
        scalarBastinBandPairContribution source target (source + x) Γ forward reverse)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
  let gap := source - target
  -- Extend the denominator continuously outside the source window using
  -- the same strict lower bound that holds throughout the window.
  let D (p : ℝ × ℝ) : ℝ := p.2 ^ 2 + max ((|gap| - radius) ^ 2) ((gap + p.1) ^ 2)
  have hD (p : ℝ × ℝ) : (D p : ℂ) ≠ 0 := by
    apply Complex.ofReal_ne_zero.mpr
    exact (add_pos_of_nonneg_of_pos (sq_nonneg _) (lt_of_lt_of_le
      (sq_pos_of_pos (sub_pos.mpr hgap)) (le_max_left _ _))).ne'
  let F (p : ℝ × ℝ) : ℂ := weight p.1 * (-2 * Complex.I) * ((D p : ℂ)⁻¹)
  let rect := Set.Icc (-radius) radius ×ˢ Set.Icc (0 : ℝ) 1
  have hDc : Continuous (fun p => (D p : ℂ)) := by
    unfold D
    fun_prop
  have hF : ContinuousOn F rect := by
    have hw : ContinuousOn (fun p : ℝ × ℝ => weight p.1) rect :=
      hweight.comp continuous_fst.continuousOn (fun _ hp => hp.1)
    exact (hw.mul continuousOn_const).mul
      (hDc.inv₀ hD).continuousOn
  have hd₁ := Lorentzian.eventually_doublePole_den_ne_zero 1 (by norm_num)
  have hd₂ := Lorentzian.eventually_doublePole_den_ne_zero (-1) (by norm_num)
  have hfi := Lorentzian.eventually_intervalIntegrable_width_mul_inv_sq_mul
    (fun p => F p * forward) 1 radius (by norm_num) hradius ⟨1, zero_lt_one, hF.mul continuousOn_const⟩
  have hri := Lorentzian.eventually_intervalIntegrable_width_mul_inv_sq_mul
    (fun p => F p * reverse) (-1) radius (by norm_num) hradius ⟨1, zero_lt_one, hF.mul continuousOn_const⟩
  have hf := (Lorentzian.tendsto_integral_width_mul_inv_sq_mul_zero
    (fun p => F p * forward) 1 radius (by norm_num) hradius ⟨1, zero_lt_one, hF.mul continuousOn_const⟩).1
  have hr := (Lorentzian.tendsto_integral_width_mul_inv_sq_mul_zero
    (fun p => F p * reverse) (-1) radius (by norm_num) hradius ⟨1, zero_lt_one, hF.mul continuousOn_const⟩).1
  have hsum := hf.sub hr
  rw [sub_self] at hsum
  apply hsum.congr'
  have hpos : ∀ᶠ Γ : ℝ in nhdsWithin 0 (Set.Ioi 0), 0 < Γ := self_mem_nhdsWithin
  refine (hfi.and hri).mp (((hd₁.and hd₂).and hpos).mono ?_)
  intro Γ h
  have _hd₁ := h.1.1
  have _hd₂ := h.1.2
  have hΓ := h.2
  intro hi
  have h₁ := hi.1
  have h₂ := hi.2
  have _hint := h₁.1.sub h₂.1
  dsimp only
  rw [← intervalIntegral.integral_sub h₁.1 h₂.1]
  apply intervalIntegral.integral_congr
  intro x hx
  rw [Set.uIcc_of_le (by linarith : -radius ≤ radius)] at hx
  have hmax : max ((|gap| - radius) ^ 2) ((gap + x) ^ 2) = (gap + x) ^ 2 := by
    apply max_eq_right
    rw [← sq_abs (gap + x)]
    exact pow_le_pow_left₀ (sub_pos.mpr hgap).le
      (abs_gap_sub_radius_le_abs_gap_add_offset gap x radius (abs_le.mpr hx)) 2
  have _hgap : (Γ : ℂ) ^ 2 + ((gap : ℂ) + (x : ℂ)) ^ 2 ≠ 0 := by
    have hpos : 0 < Γ := hΓ
    exact_mod_cast (show Γ ^ 2 + (gap + x) ^ 2 ≠ 0 by positivity)
  have _hplus : (x : ℂ) + (Γ : ℂ) * Complex.I ≠ 0 := by simpa only [one_mul] using _hd₁ x
  have _hminus : (x : ℂ) + -(Γ : ℂ) * Complex.I ≠ 0 := by
    simpa only [neg_one_mul, Complex.ofReal_neg] using _hd₂ x
  have _hne : (Γ : ℂ) ^ 2 + ((source : ℂ) - (target : ℂ) + (x : ℂ)) ^ 2 ≠ 0 := by
    have hpos : 0 < Γ := hΓ
    exact_mod_cast (show Γ ^ 2 + (source - target + x) ^ 2 ≠ 0 by positivity)
  have hDx : (D (x, Γ) : ℂ) = (Γ : ℂ) ^ 2 + ((gap : ℂ) + (x : ℂ)) ^ 2 := by
    simp only [D, hmax, Complex.ofReal_add, Complex.ofReal_pow]
  unfold scalarBastinBandPairContribution
  dsimp only
  simp only [scalarSpectralDifferenceCoefficient_eq_lorentzian _ _ _ (show 0 < Γ from hΓ).ne',
    scalarResolventCoefficient_spectralParameter _ _ _ _ (show 0 < Γ from hΓ).ne',
    show source + x - source = x by ring]
  simp only [spectralParameter, spectralParameterOfRegulator, SpectralSide.regulator,
    SpectralSide.sign, F, hDx,
    one_mul, neg_one_mul, Lorentzian.spectralKernel, ite_eq_right (show 0 < Γ from hΓ).ne', Complex.ofReal_div, Complex.ofReal_add,
    Complex.ofReal_pow, Complex.ofReal_neg]
  dsimp only [gap]
  rw [show source + x - target = source - target + x by ring]
  push_cast
  simp only [div_eq_mul_inv]
  generalize ((x : ℂ) + (Γ : ℂ) * Complex.I)⁻¹ = z₁
  generalize ((x : ℂ) + -(Γ : ℂ) * Complex.I)⁻¹ = z₂
  generalize ((Γ : ℂ) ^ 2 + ((source : ℂ) - (target : ℂ) + (x : ℂ)) ^ 2)⁻¹ = z₃
  ring

/-- A finite interval uniformly separated from both interband poles has
vanishing weighted complex Bastin integral. Compactness of the rectangle of probe offsets and
bounded widths provides the uniform source-resolvent bound. -/
theorem tendsto_integral_weighted_scalarBastinBandPairContribution_offShell_zero
    (source target lower upper δ : ℝ) (forward reverse : ℂ) (weight : ℝ → ℂ)
    (hab : lower ≤ upper) (hδ : 0 < δ)
    (htarget : ∀ E ∈ Set.Icc lower upper, δ ≤ |E - target|)
    (hsource : ∀ E ∈ Set.Icc lower upper, E ≠ source)
    (hweight : ContinuousOn weight (Set.Icc lower upper)) :
    Tendsto (fun Γ : ℝ =>
      have _hi := (hweight.mul (continuous_scalarBastinBandPairContribution_fixed_width
        source target Γ forward reverse).continuousOn).intervalIntegrable_of_Icc
          (μ := MeasureTheory.volume) hab
      ∫ E in lower..upper, weight E *
        scalarBastinBandPairContribution source target E Γ forward reverse)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
  let rect := Set.Icc lower upper ×ˢ Set.Icc (0 : ℝ) 1
  let shift (p : ℝ × ℝ) := (p.1 - target, p.2)
  let R := interbandPoleRegularFactor (target - source) forward reverse
  let F (p : ℝ × ℝ) := weight p.1 * (-2 * Complex.I) * R (shift p)
  have hreg : ContinuousOn (fun p => R (shift p)) rect := by
    intro p hp
    have hs : target - source + (shift p).1 ≠ 0 := by
      dsimp [shift]
      rw [show target - source + (p.1 - target) = p.1 - source by ring]
      exact sub_ne_zero.mpr (hsource _ hp.1)
    exact ((continuousAt_interbandPoleRegularFactor _ _ _ _ (Or.inl hs)).comp
      (show ContinuousAt shift p by unfold shift; fun_prop)).continuousWithinAt
  have hw : ContinuousOn (fun p : ℝ × ℝ => weight p.1) rect :=
    hweight.comp continuous_fst.continuousOn (fun _ hp => hp.1)
  have hF : ContinuousOn F rect := (hw.mul continuousOn_const).mul hreg
  rcases (isCompact_Icc.prod isCompact_Icc : IsCompact rect).exists_bound_of_continuousOn hF
    with ⟨C, hC⟩
  have hi : ∀ᶠ Γ : ℝ in nhdsWithin 0 (Set.Ioi 0),
      IntervalIntegrable (fun E => F (E, Γ)) MeasureTheory.volume lower upper := by
    filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with Γ hΓ
    apply ContinuousOn.intervalIntegrable_of_Icc hab
    exact hF.comp (continuous_id.prodMk continuous_const).continuousOn
      (fun _ hx => ⟨hx, hΓ.1.le, hΓ.2.le⟩)
  have hden : ∀ᶠ Γ : ℝ in nhdsWithin 0 (Set.Ioi 0),
      ∀ E : ℝ, (((E - target) ^ 2 + Γ ^ 2 : ℝ) : ℂ) ≠ 0 := by
    filter_upwards [self_mem_nhdsWithin] with Γ hΓ E
    exact Complex.ofReal_ne_zero.mpr
      (add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_pos (show 0 < Γ from hΓ))).ne'
  have hweighted := Lorentzian.eventually_intervalIntegrable_offShell
    (fun Γ E => F (E, Γ)) (fun _ E => E-target) (fun Γ : ℝ => Γ)
    lower upper δ hab hδ hi
    (Eventually.of_forall fun _ => (continuous_id.sub continuous_const).continuousOn)
    (Eventually.of_forall fun _ => htarget)
  have hlim := Lorentzian.tendsto_width_mul_integral_offShell_zero
    (fun Γ E => F (E, Γ)) (fun _ E => E-target) (fun Γ : ℝ => Γ)
    lower upper δ C hab hδ (tendsto_id.mono_left nhdsWithin_le_nhds) hi
    (Eventually.of_forall fun _ => (continuous_id.sub continuous_const).continuousOn)
    (by
      filter_upwards [self_mem_nhdsWithin (a := (0 : ℝ)) (s := Set.Ioi 0),
        nhdsWithin_le_nhds (Iio_mem_nhds (show (0 : ℝ) < 1 by norm_num))]
        with Γ hΓ hsmall
      exact fun x hx => hC (x, Γ) ⟨hx, hΓ.le, hsmall.le⟩)
    (Eventually.of_forall fun _ => htarget)
  apply hlim.congr'
  filter_upwards [self_mem_nhdsWithin, hweighted, hden] with Γ hΓ hΓint _hne
  have _hint := hΓint.const_mul (Γ : ℂ)
  change 0 < Γ at hΓ
  rw [← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro E _
  have h := scalarBastinBandPairContribution_targetCentered
    source target (E-target) Γ forward reverse hΓ.ne'
  rw [show target + (E-target) = E by ring] at h
  dsimp only
  rw [h]
  simp only [F, shift, R, Lorentzian.spectralKernel, ite_eq_right hΓ.ne',
    Complex.ofReal_div, add_comm (Γ ^ 2) ((E - target) ^ 2)]
  rw [div_eq_mul_inv]
  ac_rfl

/-- The complete finite energy window containing two distinct poles
has the same complex zero-width limit as the isolated target pole. The
window must contain disjoint positive-radius neighborhoods of both poles.
A continuous weight suffices; no equal-energy or infinite-window claim
is made. -/
theorem tendsto_integral_weighted_scalarBastinBandPairContribution_interband
    (source target lower upper radius : ℝ) (forward reverse : ℂ) (weight : ℝ → ℂ)
    (hradius : 0 < radius) (hgap : 2 * radius < |source - target|)
    (hlower : lower ≤ min source target - radius)
    (hupper : max source target + radius ≤ upper)
    (hweight : Continuous weight) :
    Tendsto (fun Γ : ℝ => ∫ E in lower..upper, weight E *
        scalarBastinBandPairContribution source target E Γ forward reverse)
      (nhdsWithin 0 (Set.Ioi 0))
      (nhds ((-2 * Complex.I) *
        (Real.pi • (weight target *
          interbandPoleRegularFactor (target - source) forward reverse (0, 0))))) := by
  let L := min source target
  let U := max source target
  let f (Γ E : ℝ) := weight E * scalarBastinBandPairContribution source target E Γ forward reverse
  let K := (-2 * Complex.I) *
        (Real.pi • (weight target *
          interbandPoleRegularFactor (target - source) forward reverse (0, 0)))
  have hLU : 2 * radius < U - L := by
    dsimp [L, U]
    rwa [max_sub_min_eq_abs, abs_sub_comm]
  have hsr : radius < |source - target| := by linarith
  have htr : radius < |target - source| := by rwa [abs_sub_comm]
  have _hi (Γ a b : ℝ) : IntervalIntegrable (f Γ) MeasureTheory.volume a b :=
    (hweight.mul (continuous_scalarBastinBandPairContribution_fixed_width
      source target Γ forward reverse)).intervalIntegrable a b
  have _hshift (Γ center : ℝ) : IntervalIntegrable (fun x => f Γ (center + x))
      MeasureTheory.volume (-radius) radius :=
    ((hweight.mul (continuous_scalarBastinBandPairContribution_fixed_width
      source target Γ forward reverse)).comp (continuous_const.add continuous_id)).intervalIntegrable _ _
  have hS := tendsto_integral_weighted_scalarBastinBandPairContribution_sourceCentered_zero
    source target radius forward reverse (fun x => weight (source + x))
    hradius hsr (hweight.comp (continuous_const.add continuous_id)).continuousOn
  have hT := tendsto_integral_weighted_scalarBastinBandPairContribution_targetCentered
    source target radius forward reverse (fun x => weight (target + x))
    hradius htr (hweight.comp (continuous_const.add continuous_id)).continuousOn
  have hs : Tendsto (fun Γ : ℝ => ∫ E in source-radius..source+radius, f Γ E)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    apply hS.congr'
    filter_upwards [] with Γ
    change (∫ x in -radius..radius, f Γ (source+x)) = _
    rw [intervalIntegral.integral_comp_add_left, sub_eq_add_neg]
  have ht : Tendsto (fun Γ : ℝ => ∫ E in target-radius..target+radius, f Γ E)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds K) := by
    have hT' : Tendsto (fun Γ : ℝ => ∫ x in -radius..radius, f Γ (target+x))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds K) := by
      simpa only [K, f, add_zero] using hT
    apply hT'.congr'
    filter_upwards [] with Γ
    rw [intervalIntegral.integral_comp_add_left, sub_eq_add_neg]
  have hwin : Tendsto (fun Γ : ℝ => (∫ E in L-radius..L+radius, f Γ E) +
      (∫ E in U-radius..U+radius, f Γ E)) (nhdsWithin 0 (Set.Ioi 0)) (nhds K) := by
    rcases le_total source target with h | h
    · simpa only [L, U, min_eq_left h, max_eq_right h, zero_add] using hs.add ht
    · simpa only [L, U, min_eq_right h, max_eq_left h, add_zero] using ht.add hs
  have hoff (a b : ℝ) (hab : a ≤ b)
      (hsep : ∀ E ∈ Set.Icc a b, radius ≤ |E - source| ∧ radius ≤ |E - target|) :
      Tendsto (fun Γ : ℝ => ∫ E in a..b, f Γ E) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) :=
    tendsto_integral_weighted_scalarBastinBandPairContribution_offShell_zero
      source target a b radius forward reverse weight hab hradius
      (fun E hE => (hsep E hE).2)
      (fun E hE => by intro he; have h := (hsep E hE).1; simp [he, hradius.not_ge] at h)
      hweight.continuousOn
  have h₁ := hoff lower (L-radius) hlower (by
    intro E hE
    have hS := min_le_left source target
    have hT := min_le_right source target
    exact ⟨le_abs.mpr (Or.inr (by linarith [hE.2, hS])),
      le_abs.mpr (Or.inr (by linarith [hE.2, hT]))⟩)
  have h₂ := hoff (L+radius) (U-radius) (by linarith) (by
    intro E hE
    rcases le_total source target with h | h
    · have h₁ : source + radius ≤ E := by simpa [L, min_eq_left h] using hE.1
      have h₂ : E ≤ target - radius := by simpa [U, max_eq_right h] using hE.2
      exact ⟨le_abs.mpr (Or.inl (by linarith)), le_abs.mpr (Or.inr (by linarith))⟩
    · have h₁ : target + radius ≤ E := by simpa [L, min_eq_right h] using hE.1
      have h₂ : E ≤ source - radius := by simpa [U, max_eq_left h] using hE.2
      exact ⟨le_abs.mpr (Or.inr (by linarith)), le_abs.mpr (Or.inl (by linarith))⟩)
  have h₃ := hoff (U+radius) upper hupper (by
    intro E hE
    have hS := le_max_left source target
    have hT := le_max_right source target
    exact ⟨le_abs.mpr (Or.inl (by linarith [hE.1, hS])),
      le_abs.mpr (Or.inl (by linarith [hE.1, hT]))⟩)
  have hlim := ((h₁.add hwin).add h₂).add h₃
  simp only [zero_add, add_zero] at hlim
  apply hlim.congr'
  filter_upwards [self_mem_nhdsWithin (a := (0 : ℝ)) (s := Set.Ioi 0)] with Γ hΓ
  have hf : Continuous (f Γ) := hweight.mul
    (continuous_scalarBastinBandPairContribution_energy source target Γ forward reverse hΓ.ne')
  have hi (a b : ℝ) : IntervalIntegrable (f Γ) MeasureTheory.volume a b := hf.intervalIntegrable a b
  calc
    _ = ((((∫ E in lower..L-radius, f Γ E) + (∫ E in L-radius..L+radius, f Γ E)) +
        (∫ E in L+radius..U-radius, f Γ E)) + (∫ E in U-radius..U+radius, f Γ E)) +
        (∫ E in U+radius..upper, f Γ E) := by abel
    _ = _ := by
      rw [intervalIntegral.integral_add_adjacent_intervals (hi _ _) (hi _ _),
        intervalIntegral.integral_add_adjacent_intervals (hi _ _) (hi _ _),
        intervalIntegral.integral_add_adjacent_intervals (hi _ _) (hi _ _),
        intervalIntegral.integral_add_adjacent_intervals (hi _ _) (hi _ _)]



end
end QuantumTheory.Transport
