import LeanCondensedMatter.Models.RashbaExchange.Bastin.Bands
import LeanCondensedMatter.Models.RashbaExchange.Bastin.Berry
import LeanCondensedMatter.Models.RashbaExchange.Model
import LeanCondensedMatter.Models.RashbaExchange.Model.Interband
import LeanCondensedMatter.QuantumTheory.TwoBand
import LeanCondensedMatter.Models.RashbaExchange.Bastin.ResponseBridge
import LeanCondensedMatter.Transport.Streda.InterbandIntegral

import Mathlib.Topology.Order.AtTopBotIxx

set_option linter.style.header false

/-!
# Rashba-exchange Bastin energy windows and Berry curvature

At fixed nondegenerate momentum, take the real part of the full clean Hall projection,
with the positive broadening varied only after energy integration. A window centered on
one band selects its occupation-weighted curvature; a window containing disjoint
neighborhoods of both bands selects both. Occupation need only be continuous on the
window. No momentum integration, conductivity prefactor or Fermi-edge claim is made.
The current-order convention is [Bonbien–Manchon, Eqs. (5), (15)](https://arxiv.org/pdf/2005.04678#page=3).
-/

namespace QuantumTheory.Models.RashbaExchange

noncomputable section

open QuantumTheory.Transport QuantumTheory.TwoBand
open Filter

/-- Positive widths ordered towards zero give exactly the right-sided limit. -/
private theorem tendsto_width :
    Tendsto (fun Γ : Set.Ioi (0 : ℝ) => (Γ : ℝ)) atBot (nhdsWithin 0 (Set.Ioi 0)) := by
  rw [Tendsto, map_coe_Ioi_atBot]

private theorem occupation_window {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hf : ContinuousOn f (Set.Icc a b)) :
    IntervalIntegrable (fun E => (f E : ℂ)) MeasureTheory.volume a b := by
  apply ContinuousOn.intervalIntegrable
  rw [Set.uIcc_of_le hab]
  exact Complex.continuous_ofReal.comp_continuousOn hf

private theorem occupation_offset {f : ℝ → ℝ} {e r : ℝ} (hr : 0 < r)
    (hf : ContinuousOn f (Set.Icc (e - r) (e + r))) :
    IntervalIntegrable (fun x => (f (e + x) : ℂ)) MeasureTheory.volume (-r) r := by
  apply ContinuousOn.intervalIntegrable
  rw [Set.uIcc_of_le (by linarith : -r ≤ r)]
  apply Complex.continuous_ofReal.comp_continuousOn
  apply hf.comp (continuous_const.add continuous_id).continuousOn
  intro x hx
  change e - r ≤ e + x ∧ e + x ≤ e + r
  exact ⟨by linarith [hx.1], by linarith [hx.2]⟩

/-- Continuous real occupation multiplies the isolated ordered-pair limit by
`occupation (E_target)`. The compact energy window is centered on the target and excludes
the opposite band. This does not control the reversed, source-resonant pair or any Fermi
edge crossing the window. -/
theorem tendsto_integral_weighted_targetCenteredBastinBandPairContribution_re_berryCurvature
    (params : Parameters) (band : TwoBand) (px py radius : ℝ) (occupation : ℝ → ℝ)
    (hradiusPos : 0 < radius)
    (hradius : radius < |interbandEnergyGap params band px py|)
    (hoccupation : ContinuousOn occupation
      (Set.Icc (bandEnergy params band px py - radius) (bandEnergy params band px py + radius))) :
    Tendsto
      (fun broadening : Set.Ioi (0 : ℝ) =>
        (∫ offset in -radius..radius,
          (occupation (bandEnergy params band px py + offset) : ℂ) *
            bastinBandPairContribution params 0 1 (oppositeBand band) band
              px py (bandEnergy params band px py + offset) broadening).re)
      atBot
      (nhds (-2 * Real.pi * (params.signedCharge ^ 2 * berryCurvature params band px py) *
        occupation (bandEnergy params band px py))) := by
  have _hi (Γ : Set.Ioi (0 : ℝ)) :
      IntervalIntegrable (fun x => (occupation (bandEnergy params band px py + x) : ℂ) *
        bastinBandPairContribution params 0 1 (oppositeBand band) band px py
          (bandEnergy params band px py + x) Γ) MeasureTheory.volume (-radius) radius :=
    (occupation_offset hradiusPos hoccupation).mul_continuousOn
      ((continuous_scalarBastinBandPairContribution_energy _ _ _ _ _ Γ.property.ne').comp
        (continuous_const.add continuous_id)).continuousOn
  have hE : spinOrbitEnergy params px py ≠ 0 := by
    intro h
    have hgap := hradiusPos.trans hradius
    simp [interbandEnergyGap, bandEnergy, h] at hgap
  let target := bandEnergy params band px py
  let source := bandEnergy params (oppositeBand band) px py
  have _hgap : (target - source) ^ 2 ≠ 0 :=
    pow_ne_zero 2 (abs_pos.mp (hradiusPos.trans hradius))
  have _hscalar (Γ : ℝ) (hΓ : 0 < Γ) (u v : ℂ) :
      IntervalIntegrable (fun x => (occupation (target + x) : ℂ) *
        scalarBastinBandPairContribution source target (target + x) Γ u v)
        MeasureTheory.volume (-radius) radius :=
    (occupation_offset hradiusPos hoccupation).mul_continuousOn
      ((continuous_scalarBastinBandPairContribution_energy _ _ _ _ _ hΓ.ne').comp
        (continuous_const.add continuous_id)).continuousOn
  rw [neg_mul, neg_mul, ← mul_neg,
    ← interbandBlockDifference_im_div_gap_sq_eq_neg_chargeSq_berryCurvature
      params band px py hE]
  exact (tendsto_integral_weighted_scalarBastinBandPairContribution_targetCentered_re
    source target radius (currentBandBlockTrace params 0 1 (oppositeBand band) band px py)
    (currentBandBlockTrace params 1 0 (oppositeBand band) band px py) occupation
    hradiusPos hradius hoccupation).comp tendsto_width

/- The antisymmetrization is linear in the two ordered current blocks. Including its
factor 1/2 here makes each integrated pair use the same scalar pole theorem. -/
private def hallBlock (params : Parameters) (b : TwoBand) (px py : ℝ) : ℂ :=
  (currentBandBlockTrace params 0 1 (oppositeBand b) b px py -
    currentBandBlockTrace params 1 0 (oppositeBand b) b px py) / 2

private def hallPair (params : Parameters) (b : TwoBand) (px py Γ E : ℝ) : ℂ :=
  scalarBastinBandPairContribution (bandEnergy params (oppositeBand b) px py)
    (bandEnergy params b px py) E Γ (hallBlock params b px py) (-hallBlock params b px py)

private theorem hallBlock_gap (params : Parameters) (b : TwoBand) (px py : ℝ)
    (hE : spinOrbitEnergy params px py ≠ 0) :
    (hallBlock params b px py - -hallBlock params b px py).im /
        interbandEnergyGap params b px py ^ 2 = -(params.signedCharge ^ 2 * berryCurvature params b px py) := by
  unfold hallBlock
  rw [show ∀ z : ℂ, z / 2 - -(z / 2) = z by intro z; ring]
  exact interbandBlockDifference_im_div_gap_sq_eq_neg_chargeSq_berryCurvature params b px py hE

private theorem hallPair_integrable (params : Parameters) (b : TwoBand)
    (px py lower upper Γ : ℝ) (f : ℝ → ℝ) (hΓ : 0 < Γ) (hab : lower ≤ upper)
    (hf : ContinuousOn f (Set.Icc lower upper)) :
    IntervalIntegrable (fun E => (f E : ℂ) * hallPair params b px py Γ E)
      MeasureTheory.volume lower upper :=
  (occupation_window hab hf).mul_continuousOn
    (continuous_scalarBastinBandPairContribution_energy _ _ _ _ _ hΓ.ne').continuousOn

private theorem pointResponse_eq_pairIntegrals (params : Parameters) (b : TwoBand)
    (px py lower upper Γ : ℝ) (f : ℝ → ℝ)
    (hE : spinOrbitEnergy params px py ≠ 0) (hΓ : 0 < Γ) (hab : lower ≤ upper)
    (hf : ContinuousOn f (Set.Icc lower upper)) :
    antisymmetricCleanBastinPointResponse { params with broadening := Γ } 0 1 px py lower upper
        (fun E => (f E : ℂ)) hΓ (occupation_window hab hf) =
      (∫ E in lower..upper, (f E : ℂ) * hallPair params b px py Γ E) +
        ∫ E in lower..upper, (f E : ℂ) * hallPair params (oppositeBand b) px py Γ E := by
  have hi (a : TwoBand) := hallPair_integrable params a px py lower upper Γ f hΓ hab hf
  have _hadd := (hi b).add (hi (oppositeBand b))
  have _hsub := weighted_interband_sub_integrable { params with broadening := Γ }
    0 1 px py lower upper _ hE hΓ (occupation_window hab hf)
  rw [antisymmetricCleanBastinPointResponse_eq_integral_interband_sub { params with broadening := Γ } 0 1 px py lower upper _ hE hΓ
    (occupation_window hab hf), ← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_add (hi b) (hi _)]
  apply intervalIntegral.integral_congr
  intro E _
  have hblock (i j : Fin 2) (s t : TwoBand) :
      currentBandBlockTrace { params with broadening := Γ } i j s t px py =
        currentBandBlockTrace params i j s t px py := rfl
  simp only [interbandBastinTraceContribution, sum_band_eq_add_oppositeBand _ b,
    bastinBandPairContribution, hallPair, scalarBastinBandPairContribution,
    hallBlock, oppositeBand_oppositeBand, hblock]
  ring

/-- On a target-centered window excluding the opposite band, the real part of the **full**
finite-energy-window Hall projection tends to the weighted target curvature. The reversed
pair vanishes after integration, not by bounding its values uniformly at the source pole. -/
theorem tendsto_antisymmetricCleanBastinPointResponse_targetCentered
    (params : Parameters) (b : TwoBand) (px py radius : ℝ) (f : ℝ → ℝ)
    (hr : 0 < radius) (hgap : radius < |interbandEnergyGap params b px py|)
    (hf : ContinuousOn f (Set.Icc (bandEnergy params b px py - radius)
      (bandEnergy params b px py + radius))) :
    Tendsto (fun Γ : Set.Ioi (0 : ℝ) => (antisymmetricCleanBastinPointResponse { params with broadening := Γ }
      0 1 px py (bandEnergy params b px py - radius) (bandEnergy params b px py + radius)
      (fun E => (f E : ℂ)) Γ.property (occupation_window (by linarith) hf)).re) atBot
      (nhds (-2 * Real.pi * (params.signedCharge ^ 2 * berryCurvature params b px py) *
        f (bandEnergy params b px py))) := by
  let e := bandEnergy params b px py
  let other := bandEnergy params (oppositeBand b) px py
  have hE : spinOrbitEnergy params px py ≠ 0 := by
    intro h
    have hp := hr.trans hgap
    simp [interbandEnergyGap, bandEnergy, h] at hp
  have _hgap : e - other ≠ 0 := abs_pos.mp (hr.trans hgap)
  have hw : ContinuousOn (fun x => (f (e + x) : ℂ)) (Set.Icc (-radius) radius) := by
    apply Complex.continuous_ofReal.comp_continuousOn
    apply hf.comp (continuous_const.add continuous_id).continuousOn
    intro x hx
    change e - radius ≤ e + x ∧ e + x ≤ e + radius
    exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have _hscalar (Γ : ℝ) (hΓ : 0 < Γ) (y z : ℝ) (u v : ℂ) :
      IntervalIntegrable (fun x => (f (e + x) : ℂ) *
        scalarBastinBandPairContribution y z (e + x) Γ u v)
        MeasureTheory.volume (-radius) radius :=
    (occupation_offset hr hf).mul_continuousOn
      ((continuous_scalarBastinBandPairContribution_energy _ _ _ _ _ hΓ.ne').comp
        (continuous_const.add continuous_id)).continuousOn
  have _hi (Γ : ℝ) (hΓ : 0 < Γ) (a : TwoBand) : IntervalIntegrable
      (fun x => (f (e+x) : ℂ) * hallPair params a px py Γ (e+x))
      MeasureTheory.volume (-radius) radius :=
    (occupation_offset hr hf).mul_continuousOn
      ((continuous_scalarBastinBandPairContribution_energy _ _ _ _ _ hΓ.ne').comp
        (continuous_const.add continuous_id)).continuousOn
  have _hj (Γ : ℝ) (hΓ : 0 < Γ) (a : TwoBand) :=
    hallPair_integrable params a px py (e-radius) (e+radius) Γ f hΓ (by linarith) hf
  have ht := tendsto_integral_weighted_scalarBastinBandPairContribution_targetCentered_re
    other e radius (hallBlock params b px py) (-hallBlock params b px py) f hr hgap hf
  have hs := Complex.continuous_re.continuousAt.tendsto.comp
    (tendsto_integral_weighted_scalarBastinBandPairContribution_sourceCentered_zero
      e other radius (hallBlock params (oppositeBand b) px py) (-hallBlock params (oppositeBand b) px py)
      (fun x => (f (e + x) : ℂ)) hr hgap hw)
  change Tendsto (fun Γ : ℝ => (∫ x in -radius..radius,
    (f (e+x) : ℂ) * hallPair params b px py Γ (e+x)).re) _
    (nhds (2 * Real.pi * ((hallBlock params b px py - -hallBlock params b px py).im /
      interbandEnergyGap params b px py ^ 2) * f e)) at ht
  rw [hallBlock_gap params b px py hE] at ht
  rw [show ∀ z : ℝ, 2 * Real.pi * -z = -2 * Real.pi * z by intro z; ring] at ht
  simp only [Function.comp_def, Complex.zero_re] at hs
  have _hpos (Γ : Set.Ioi (0 : ℝ)) (a : TwoBand) := _hi Γ Γ.property a
  have _hpos' (Γ : Set.Ioi (0 : ℝ)) (a : TwoBand) := _hj Γ Γ.property a
  have ha (Γ : Set.Ioi (0 : ℝ)) (a : TwoBand) : (∫ x in -radius..radius,
      (f (e + x) : ℂ) * hallPair params a px py Γ (e+x)) =
        ∫ E in e-radius..e+radius, (f E : ℂ) * hallPair params a px py Γ E := by
    simpa only [sub_eq_add_neg] using intervalIntegral.integral_comp_add_left
      (fun E => (f E : ℂ) * hallPair params a px py Γ E) e (a := -radius) (b := radius)
  have hs' : Tendsto (fun Γ : ℝ => (∫ x in -radius..radius, (f (e+x) : ℂ) *
      hallPair params (oppositeBand b) px py Γ (e+x)).re) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    simpa only [hallPair, oppositeBand_oppositeBand, e, other] using hs
  have htpos := ht.comp tendsto_width
  have hspos := hs'.comp tendsto_width
  simp only [Function.comp_def, ha] at htpos hspos
  have hlim := htpos.add hspos
  rw [add_zero] at hlim
  apply hlim.congr'
  refine Eventually.of_forall fun Γ => ?_
  have hΓ : 0 < (Γ : ℝ) := Γ.property
  dsimp only
  rw [pointResponse_eq_pairIntegrals params b _ _ _ _ _ _ hE hΓ (by linarith) hf, Complex.add_re]

/-- If the window contains both distinct bands with positive margins then *both* target
curvatures contribute. No regularity of the occupation outside this closed interval is
required. Endpoints at either pole and discontinuous occupations on the window are excluded. -/
theorem tendsto_antisymmetricCleanBastinPointResponse_bothBands
    (params : Parameters) (px py lower upper radius : ℝ) (f : ℝ → ℝ)
    (hr : 0 < radius) (hgap : 2 * radius < |interbandEnergyGap params .lower px py|)
    (hlo : ∀ b, lower ≤ bandEnergy params b px py - radius)
    (hhi : ∀ b, bandEnergy params b px py + radius ≤ upper)
    (hf : ContinuousOn f (Set.Icc lower upper)) :
    Tendsto (fun Γ : Set.Ioi (0 : ℝ) => (antisymmetricCleanBastinPointResponse { params with broadening := Γ }
      0 1 px py lower upper (fun E => (f E : ℂ)) Γ.property
        (occupation_window (by linarith [hlo .lower, hhi .lower]) hf)).re) atBot
      (nhds (-2 * Real.pi * params.signedCharge ^ 2 *
        ∑ b : TwoBand, berryCurvature params b px py * f (bandEnergy params b px py))) := by
  let e (b : TwoBand) := bandEnergy params b px py
  have hE : spinOrbitEnergy params px py ≠ 0 := by
    intro h
    simp [interbandEnergyGap, bandEnergy, h] at hgap
    linarith
  have hab : lower ≤ upper := by linarith [hlo .lower, hhi .lower]
  let w := Set.IccExtend hab (fun x : Set.Icc lower upper => (f x : ℂ))
  have hw : Continuous w := (Complex.continuous_ofReal.comp hf.domRestrict).Icc_extend'
  have heq {x : ℝ} (hx : x ∈ Set.Icc lower upper) : w x = (f x : ℂ) :=
    Set.IccExtend_of_mem _ _ hx
  have _hi (Γ : ℝ) (hΓ : 0 < Γ) (a : TwoBand) :=
    hallPair_integrable params a px py lower upper Γ f hΓ hab hf
  have _hw (Γ : ℝ) (hΓ : 0 < Γ) (a : TwoBand) : IntervalIntegrable
      (fun E => w E * hallPair params a px py Γ E) MeasureTheory.volume lower upper :=
    (hw.mul (continuous_scalarBastinBandPairContribution_energy _ _ _ _ _ hΓ.ne')).intervalIntegrable _ _
  have hb (b : TwoBand) : Tendsto (fun Γ : ℝ => (∫ E in lower..upper,
      (f E : ℂ) * hallPair params b px py Γ E).re) (nhdsWithin 0 (Set.Ioi 0))
      (nhds (-2 * Real.pi * (params.signedCharge ^ 2 * berryCurvature params b px py) * f (e b))) := by
    have hsep : 2 * radius < |e (oppositeBand b) - e b| := by
      cases b with
      | lower => rwa [abs_sub_comm]
      | upper => exact hgap
    have ht := Complex.continuous_re.continuousAt.tendsto.comp
      (tendsto_integral_weighted_scalarBastinBandPairContribution_interband
        (e (oppositeBand b)) (e b) lower upper radius (hallBlock params b px py)
        (-hallBlock params b px py) w hr hsep
        (by rw [← min_sub_sub_right]; exact le_min (hlo _) (hlo _))
        (by rw [← max_add_add_right]; exact max_le (hhi _) (hhi _)) hw)
    have hbe : e b ∈ Set.Icc lower upper :=
      ⟨by dsimp [e]; linarith [hlo b], by dsimp [e]; linarith [hhi b]⟩
    have hg : e b - e (oppositeBand b) ≠ 0 := by
      rw [← abs_pos, abs_sub_comm]
      exact lt_trans (by positivity) hsep
    simp only [Function.comp_def, heq hbe, interbandPoleLimit_re _ _ _ _ hg] at ht
    change Tendsto (fun Γ : ℝ => (∫ E in lower..upper, w E * hallPair params b px py Γ E).re)
      _ (nhds (2 * Real.pi * ((hallBlock params b px py - -hallBlock params b px py).im /
        interbandEnergyGap params b px py ^ 2) * f (e b))) at ht
    rw [hallBlock_gap params b px py hE] at ht
    rw [show ∀ z : ℝ, 2 * Real.pi * -z = -2 * Real.pi * z by intro z; ring] at ht
    apply ht.congr'
    have hpos : ∀ᶠ Γ in nhdsWithin (0 : ℝ) (Set.Ioi 0), 0 < Γ := self_mem_nhdsWithin
    refine hpos.mono ?_
    intro Γ hΓ
    have _hw' := _hw Γ hΓ b
    have _hi' := _hi Γ hΓ b
    apply congrArg Complex.re
    apply intervalIntegral.integral_congr
    intro x hx
    rw [Set.uIcc_of_le hab] at hx
    exact congrArg (· * hallPair params b px py Γ x) (heq hx)
  rw [show -2 * Real.pi * params.signedCharge ^ 2 *
      (∑ b : TwoBand, berryCurvature params b px py * f (bandEnergy params b px py)) =
      -2 * Real.pi * (params.signedCharge ^ 2 * berryCurvature params .lower px py) * f (e .lower) +
      -2 * Real.pi * (params.signedCharge ^ 2 * berryCurvature params .upper px py) * f (e .upper) by
    rw [sum_band]
    dsimp [e]
    ring]
  have _hpos (Γ : Set.Ioi (0 : ℝ)) (a : TwoBand) := _hi Γ Γ.property a
  have ht := ((hb .lower).add (hb .upper)).comp tendsto_width
  simp only [Function.comp_def] at ht
  apply ht.congr'
  refine Eventually.of_forall fun Γ => ?_
  have hΓ : 0 < (Γ : ℝ) := Γ.property
  dsimp only
  rw [pointResponse_eq_pairIntegrals params .lower _ _ _ _ _ _ hE hΓ hab hf, Complex.add_re, oppositeBand_lower]

end

end QuantumTheory.Models.RashbaExchange
