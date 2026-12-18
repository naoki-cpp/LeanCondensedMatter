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
    Tendsto (fun Γ : ℝ => ∫ x in -radius..radius, weight x *
        scalarBastinBandPairContribution source target (source + x) Γ forward reverse)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
  let gap := source - target
  let D (p : ℝ × ℝ) : ℝ := p.2 ^ 2 + (gap + p.1) ^ 2
  let F (p : ℝ × ℝ) : ℂ := weight p.1 * (-2 * Complex.I) * ((D p : ℂ)⁻¹)
  let rect := Set.Icc (-radius) radius ×ˢ Set.Icc (0 : ℝ) 1
  have hD (p : ℝ × ℝ) (hp : p ∈ rect) : D p ≠ 0 := by
    have hsep := abs_gap_sub_radius_le_abs_gap_add_offset gap p.1 radius (abs_le.mpr hp.1)
    have hpole : gap + p.1 ≠ 0 := by
      intro hz
      rw [hz, abs_zero] at hsep
      exact (not_le_of_gt (sub_pos.mpr hgap)) hsep
    exact ne_of_gt (add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero hpole))
  have hDc : Continuous (fun p => (D p : ℂ)) := by
    unfold D
    fun_prop
  have hF : ContinuousOn F rect := by
    have hw : ContinuousOn (fun p : ℝ × ℝ => weight p.1) rect :=
      hweight.comp continuous_fst.continuousOn (fun _ hp => hp.1)
    exact (hw.mul continuousOn_const).mul
      (hDc.continuousOn.inv₀ (fun p hp => Complex.ofReal_ne_zero.mpr (hD p hp)))
  let K (s x Γ : ℝ) : ℂ :=
    (Γ : ℂ) * (((x : ℂ) + ((s * Γ : ℝ) : ℂ) * Complex.I)⁻¹) ^ 2
  have hterm (s : ℝ) (hs : s ^ 2 = 1) (z : ℂ) :
      Tendsto (fun Γ : ℝ => ∫ x in -radius..radius, K s x Γ * (F (x, Γ) * z))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) :=
    Lorentzian.tendsto_integral_width_mul_inv_sq_mul_zero
      (fun p => F p * z) s radius hs hradius ⟨1, zero_lt_one, hF.mul continuousOn_const⟩
  have hsum := (hterm 1 (by norm_num) forward).sub (hterm (-1) (by norm_num) reverse)
  rw [sub_self] at hsum
  apply hsum.congr'
  filter_upwards [self_mem_nhdsWithin (a := (0 : ℝ)) (s := Set.Ioi 0),
    nhdsWithin_le_nhds (Iio_mem_nhds (show (0 : ℝ) < 1 by norm_num))]
    with Γ hΓ hsmall
  have hslice : ContinuousOn (fun x : ℝ => F (x, Γ)) (Set.uIcc (-radius) radius) := by
    rw [Set.uIcc_of_le (by linarith : -radius ≤ radius)]
    exact hF.comp (by fun_prop) (fun x hx => ⟨hx, hΓ.le, hsmall.le⟩)
  have hK (s : ℝ) (hs : s ≠ 0) : Continuous (fun x : ℝ => K s x Γ) := by
    unfold K
    refine continuous_const.mul (((Complex.continuous_ofReal.add continuous_const).inv₀ ?_).pow 2)
    intro x hz
    exact mul_ne_zero hs hΓ.ne' (by simpa using congrArg Complex.im hz)
  have hi (s : ℝ) (hs : s ≠ 0) (z : ℂ) :
      IntervalIntegrable (fun x => K s x Γ * (F (x, Γ) * z)) MeasureTheory.volume (-radius) radius :=
    ((hK s hs).continuousOn.mul (hslice.mul continuousOn_const)).intervalIntegrable
  rw [← intervalIntegral.integral_sub (hi 1 one_ne_zero forward) (hi (-1) (by norm_num) reverse)]
  apply intervalIntegral.integral_congr
  intro x _
  unfold scalarBastinBandPairContribution
  dsimp only
  rw [scalarSpectralDifferenceCoefficient_eq_lorentzian,
    scalarResolventCoefficient_targetCentered .retarded source source,
    scalarResolventCoefficient_targetCentered .advanced source source,
    targetCenteredSourceCoefficient_eq, targetCenteredSourceCoefficient_eq]
  simp only [SpectralSide.regulator, SpectralSide.sign, sub_self, zero_add, K, F, D, gap,
    one_mul, neg_one_mul, Lorentzian.spectralKernel, Complex.ofReal_div, Complex.ofReal_add,
    Complex.ofReal_pow, Complex.ofReal_neg]
  rw [show source + x - target = source - target + x by ring]
  push_cast
  ring

/-- A finite interval uniformly separated from both interband poles has
vanishing weighted complex Bastin integral. Coordinates are relative to
the target energy. Compactness of the rectangle of probe offsets and
bounded widths provides the uniform source-resolvent bound. -/
theorem tendsto_integral_weighted_scalarBastinBandPairContribution_offShell_zero
    (source target lower upper δ : ℝ) (forward reverse : ℂ) (weight : ℝ → ℂ)
    (hab : lower ≤ upper) (hδ : 0 < δ)
    (htarget : ∀ x ∈ Set.Icc lower upper, δ ≤ |x|)
    (hsource : ∀ x ∈ Set.Icc lower upper, target - source + x ≠ 0)
    (hweight : ContinuousOn weight (Set.Icc lower upper)) :
    Tendsto (fun Γ : ℝ => ∫ x in lower..upper, weight x *
        scalarBastinBandPairContribution source target (target + x) Γ forward reverse)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
  let rect := Set.Icc lower upper ×ˢ Set.Icc (0 : ℝ) 1
  let F (p : ℝ × ℝ) := weight p.1 * (-2 * Complex.I) *
    interbandPoleRegularFactor (target - source) forward reverse p
  have hreg : ContinuousOn (interbandPoleRegularFactor (target - source) forward reverse) rect := by
    intro p hp
    exact (continuousAt_interbandPoleRegularFactor _ _ _ p (Or.inl (hsource _ hp.1))).continuousWithinAt
  have hw : ContinuousOn (fun p : ℝ × ℝ => weight p.1) rect :=
    hweight.comp continuous_fst.continuousOn (fun _ hp => hp.1)
  have hF : ContinuousOn F rect := (hw.mul continuousOn_const).mul hreg
  have hcompact : IsCompact rect := isCompact_Icc.prod isCompact_Icc
  rcases hcompact.exists_bound_of_continuousOn hF with ⟨C, hC⟩
  have hwidth : Tendsto (fun Γ : ℝ => Γ) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have hlim := Lorentzian.tendsto_width_mul_integral_offShell_zero
    (fun Γ x => F (x, Γ)) (fun _ x => x) (fun Γ : ℝ => Γ)
    lower upper δ C hab hδ hwidth
    (by
      filter_upwards [self_mem_nhdsWithin (a := (0 : ℝ)) (s := Set.Ioi 0),
        nhdsWithin_le_nhds (Iio_mem_nhds (show (0 : ℝ) < 1 by norm_num))]
        with Γ hΓ hsmall
      exact fun x hx => hC (x, Γ) ⟨hx, hΓ.le, hsmall.le⟩)
    (Eventually.of_forall fun _ => htarget)
  apply hlim.congr'
  filter_upwards [] with Γ
  rw [← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro x _
  dsimp only
  rw [scalarBastinBandPairContribution_targetCentered]
  simp only [F, Lorentzian.spectralKernel, Complex.ofReal_div, Complex.ofReal_add, Complex.ofReal_pow]
  rw [add_comm ((x : ℂ) ^ 2) ((Γ : ℂ) ^ 2)]
  ring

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
    rcases le_total source target with h | h
    · rw [min_eq_left h, max_eq_right h]
      rw [abs_of_nonpos (sub_nonpos.mpr h)] at hgap
      linarith
    · rw [min_eq_right h, max_eq_left h]
      rwa [abs_of_nonneg (sub_nonneg.mpr h)] at hgap
  have hsr : radius < |source - target| := by linarith
  have htr : radius < |target - source| := by rwa [abs_sub_comm]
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
      Tendsto (fun Γ : ℝ => ∫ E in a..b, f Γ E) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    have hmem (x : ℝ) (hx : x ∈ Set.Icc (a - target) (b - target)) :
        target + x ∈ Set.Icc a b := ⟨by linarith [hx.1], by linarith [hx.2]⟩
    have htarget (x : ℝ) (hx : x ∈ Set.Icc (a - target) (b - target)) : radius ≤ |x| := by
      simpa only [add_sub_cancel_left] using (hsep _ (hmem x hx)).2
    have hsource (x : ℝ) (hx : x ∈ Set.Icc (a - target) (b - target)) :
        target - source + x ≠ 0 := by
      have h := (hsep _ (hmem x hx)).1
      rw [show target + x - source = target - source + x by ring] at h
      intro hz
      rw [hz, abs_zero] at h
      linarith
    have hlim := tendsto_integral_weighted_scalarBastinBandPairContribution_offShell_zero
      source target (a-target) (b-target) radius forward reverse (fun x => weight (target+x))
      (by linarith) hradius htarget hsource (hweight.comp (continuous_const.add continuous_id)).continuousOn
    apply hlim.congr'
    filter_upwards [] with Γ
    change (∫ x in a-target..b-target, f Γ (target+x)) = _
    rw [intervalIntegral.integral_comp_add_left]
    rw [show target + (a-target) = a by ring, show target + (b-target) = b by ring]
  have hsepLeft (E : ℝ) (hE : E ∈ Set.Icc lower (L-radius)) :
      radius ≤ |E - source| ∧ radius ≤ |E - target| := by
    have h₁ := min_le_left source target
    have h₂ := min_le_right source target
    constructor
    · rw [abs_of_nonpos (by linarith [hE.2, h₁] : E - source ≤ 0)]
      linarith [hE.2, h₁]
    · rw [abs_of_nonpos (by linarith [hE.2, h₂] : E - target ≤ 0)]
      linarith [hE.2, h₂]
  have hsepRight (E : ℝ) (hE : E ∈ Set.Icc (U+radius) upper) :
      radius ≤ |E - source| ∧ radius ≤ |E - target| := by
    have h₁ := le_max_left source target
    have h₂ := le_max_right source target
    constructor
    · rw [abs_of_nonneg (by linarith [hE.1, h₁] : 0 ≤ E - source)]
      linarith [hE.1, h₁]
    · rw [abs_of_nonneg (by linarith [hE.1, h₂] : 0 ≤ E - target)]
      linarith [hE.1, h₂]
  have hsepMid (E : ℝ) (hE : E ∈ Set.Icc (L+radius) (U-radius)) :
      radius ≤ |E - source| ∧ radius ≤ |E - target| := by
    rcases le_total source target with h | h
    · have h₁ : source + radius ≤ E := by simpa [L, min_eq_left h] using hE.1
      have h₂ : E ≤ target - radius := by simpa [U, max_eq_right h] using hE.2
      constructor
      · rw [abs_of_nonneg (by linarith : 0 ≤ E - source)]; linarith
      · rw [abs_of_nonpos (by linarith : E - target ≤ 0)]; linarith
    · have h₁ : target + radius ≤ E := by simpa [L, min_eq_right h] using hE.1
      have h₂ : E ≤ source - radius := by simpa [U, max_eq_left h] using hE.2
      constructor
      · rw [abs_of_nonpos (by linarith : E - source ≤ 0)]; linarith
      · rw [abs_of_nonneg (by linarith : 0 ≤ E - target)]; linarith
  have h₁ := hoff lower (L-radius) hlower hsepLeft
  have h₂ := hoff (L+radius) (U-radius) (by linarith) hsepMid
  have h₃ := hoff (U+radius) upper hupper hsepRight
  have hlim := ((h₁.add hwin).add h₂).add h₃
  simp only [zero_add, add_zero] at hlim
  apply hlim.congr'
  filter_upwards [self_mem_nhdsWithin (a := (0 : ℝ)) (s := Set.Ioi 0)] with Γ hΓ
  have hc (side : SpectralSide) (e : ℝ) :
      Continuous (fun x : ℝ => scalarResolventCoefficient (spectralParameter side x Γ) e) := by
    apply continuous_iff_continuousAt.mpr
    intro x
    apply continuousAt_scalarResolventCoefficient
    · unfold spectralParameter spectralParameterOfRegulator
      fun_prop
    · exact continuousAt_const
    · intro hz
      exact side.regulator_ne_zero hΓ.ne' (by simpa using congrArg Complex.im hz)
  have hf : Continuous (f Γ) := by
    unfold f scalarBastinBandPairContribution scalarSpectralDifferenceCoefficient
    exact hweight.mul ((((hc .retarded source).pow 2).mul
        ((hc .retarded target).sub (hc .advanced target))).mul continuous_const |>.sub
      (((hc .advanced source).pow 2).mul ((hc .retarded target).sub (hc .advanced target)) |>.mul continuous_const))
  have hi (a b : ℝ) : IntervalIntegrable (f Γ) MeasureTheory.volume a b := hf.intervalIntegrable a b
  change ((∫ E in lower..L-radius, f Γ E) +
      ((∫ E in L-radius..L+radius, f Γ E) + (∫ E in U-radius..U+radius, f Γ E))) +
      (∫ E in L+radius..U-radius, f Γ E) + (∫ E in U+radius..upper, f Γ E) = _
  rw [show ((∫ E in lower..L-radius, f Γ E) +
      ((∫ E in L-radius..L+radius, f Γ E) + (∫ E in U-radius..U+radius, f Γ E))) +
      (∫ E in L+radius..U-radius, f Γ E) + (∫ E in U+radius..upper, f Γ E) =
      ((((∫ E in lower..L-radius, f Γ E) + (∫ E in L-radius..L+radius, f Γ E)) +
        (∫ E in L+radius..U-radius, f Γ E)) + (∫ E in U-radius..U+radius, f Γ E)) +
        (∫ E in U+radius..upper, f Γ E) by abel]
  rw [intervalIntegral.integral_add_adjacent_intervals (hi _ _) (hi _ _),
    intervalIntegral.integral_add_adjacent_intervals (hi _ _) (hi _ _),
    intervalIntegral.integral_add_adjacent_intervals (hi _ _) (hi _ _),
    intervalIntegral.integral_add_adjacent_intervals (hi _ _) (hi _ _)]


end
end QuantumTheory.Transport
