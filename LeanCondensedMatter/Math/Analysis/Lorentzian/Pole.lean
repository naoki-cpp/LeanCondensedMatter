import LeanCondensedMatter.Math.Analysis.Lorentzian.Kernel
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

set_option linter.style.header false

/-!
# Regular-factor extraction for a Lorentzian pole

This module packages the model-independent analytic core behind isolated-pole Kubo–Bastin limits.
For a complex regular factor `F(offset, broadening)`, a fixed positive symmetric window and
continuity on the closed positive-broadening rectangle suffice to extract its value at the
pole,

```text
∫ L_η(x) F(x, η) dx  →  π F(0, 0)
```

as `η → 0⁺`.

The proof uses only ordinary Mathlib continuity/integrability/norm hypotheses together with the
Lorentzian mass and nested-window tail theorems from `Analysis.Lorentzian.Kernel`.  It does not mention bands,
Hamiltonians, current operators, occupations, conductivity conventions, or any concrete model.
-/

namespace Lorentzian

noncomputable section

open Filter MeasureTheory
open scoped Interval Topology

private noncomputable def regularFactorError
    (factor : ℝ × ℝ → ℂ) (offset broadening : ℝ) : ℂ :=
  factor (offset, broadening) - factor (0, 0)

private noncomputable def regularFactorErrorIntegrand
    (factor : ℝ × ℝ → ℂ) (broadening offset : ℝ) : ℂ :=
  (spectralKernel offset broadening : ℂ) *
    regularFactorError factor offset broadening

private noncomputable def regularFactorErrorIntegral
    (factor : ℝ × ℝ → ℂ) (radius broadening : ℝ) : ℂ :=
  ∫ offset in -radius..radius,
    regularFactorErrorIntegrand factor broadening offset

private noncomputable def regularFactorOuterErrorIntegral
    (factor : ℝ × ℝ → ℂ)
    (innerRadius outerRadius broadening : ℝ) : ℂ :=
  (∫ offset in -outerRadius..-innerRadius,
      regularFactorErrorIntegrand factor broadening offset) +
    ∫ offset in innerRadius..outerRadius,
      regularFactorErrorIntegrand factor broadening offset

private theorem exists_delta_norm_regularFactor_sub_pole_lt_of_coordinates
    (factor : ℝ × ℝ → ℂ) (radius etaMax ε : ℝ)
    (hcontinuous : ContinuousWithinAt factor
      (Set.Icc (-radius) radius ×ˢ Set.Icc (0 : ℝ) etaMax) (0, 0))
    (hε : 0 < ε) :
    ∃ δ > 0, ∀ offset broadening : ℝ,
      (offset, broadening) ∈
        Set.Icc (-radius) radius ×ˢ Set.Icc (0 : ℝ) etaMax →
      |offset| < δ → |broadening| < δ →
        ‖factor (offset, broadening) - factor (0, 0)‖ < ε := by
  rw [Metric.continuousWithinAt_iff] at hcontinuous
  rcases hcontinuous ε hε with ⟨δ, hδ, hclose⟩
  refine ⟨δ, hδ, ?_⟩
  intro offset broadening hmem hoffset hbroadening
  have hdist : dist (offset, broadening) (0, 0) < δ := by
    rw [Prod.dist_eq]
    simp only [Real.dist_eq, sub_zero]
    exact max_lt hoffset hbroadening
  have h := hclose hmem hdist
  simpa [dist_eq_norm] using h

private theorem continuousOn_regularFactorErrorIntegrand
    (factor : ℝ × ℝ → ℂ) (radius broadening : ℝ)
    (hslice : ContinuousOn (fun offset : ℝ => factor (offset, broadening))
      (Set.Icc (-radius) radius))
    (hbroadening : broadening ≠ 0) :
    ContinuousOn
      (regularFactorErrorIntegrand factor broadening)
      (Set.Icc (-radius) radius) := by
  have hkernelReal :=
    continuous_spectralKernel_fixed_broadening broadening hbroadening
  have hkernelComplex : Continuous
      (fun offset : ℝ => (spectralKernel offset broadening : ℂ)) :=
    Complex.continuous_ofReal.comp hkernelReal
  have herror : ContinuousOn
      (fun offset : ℝ => factor (offset, broadening) - factor (0, 0))
      (Set.Icc (-radius) radius) :=
    hslice.sub continuousOn_const
  unfold regularFactorErrorIntegrand regularFactorError
  exact hkernelComplex.continuousOn.mul herror

private theorem norm_integral_spectralKernel_mul_regularFactorError_le
    (factor : ℝ × ℝ → ℂ) (innerRadius broadening tolerance : ℝ)
    (hinner : 0 ≤ innerRadius) (hbroadening : 0 < broadening)
    (herror : ∀ offset : ℝ, |offset| ≤ innerRadius →
      ‖regularFactorError factor offset broadening‖ ≤ tolerance) :
    ‖∫ offset in -innerRadius..innerRadius,
        regularFactorErrorIntegrand factor broadening offset‖ ≤
      tolerance *
        (∫ offset in -innerRadius..innerRadius,
          spectralKernel offset broadening) := by
  apply norm_integral_le_mul_integral_spectralKernel
    (regularFactorErrorIntegrand factor broadening) (-innerRadius) innerRadius
    broadening tolerance (by linarith) hbroadening.ne'
  intro offset hoffset
  apply norm_spectralKernel_mul_le offset broadening tolerance
    (regularFactorError factor offset broadening) hbroadening.le
  exact herror offset (abs_le.mpr ⟨le_of_lt hoffset.1, hoffset.2⟩)

/-- The two outer Lorentzian windows together give the mass outside the inner window. -/
private theorem outer_spectralKernel_integrals_eq_tailMass
    (innerRadius outerRadius broadening : ℝ) (hbroadening : broadening ≠ 0) :
    (∫ offset in -outerRadius..-innerRadius,
        spectralKernel offset broadening) +
      (∫ offset in innerRadius..outerRadius,
        spectralKernel offset broadening) =
      spectralTailMass innerRadius outerRadius broadening := by
  have hleft := intervalIntegrable_spectralKernel
    (-outerRadius) (-innerRadius) broadening hbroadening
  have hmiddle := intervalIntegrable_spectralKernel
    (-innerRadius) innerRadius broadening hbroadening
  have hright := intervalIntegrable_spectralKernel
    innerRadius outerRadius broadening hbroadening
  have hwhole := intervalIntegral.integral_add_adjacent_intervals
    (hleft.trans hmiddle) hright
  have hleftMiddle := intervalIntegral.integral_add_adjacent_intervals hleft hmiddle
  unfold spectralTailMass
  linarith

private theorem norm_regularFactorOuterErrorIntegral_le
    (factor : ℝ × ℝ → ℂ)
    (innerRadius outerRadius broadening C : ℝ)
    (hinner : 0 ≤ innerRadius) (hnested : innerRadius ≤ outerRadius)
    (hbroadening : 0 < broadening)
    (herror : ∀ offset : ℝ, innerRadius ≤ |offset| → |offset| ≤ outerRadius →
      ‖regularFactorError factor offset broadening‖ ≤ C) :
    ‖regularFactorOuterErrorIntegral
        factor innerRadius outerRadius broadening‖ ≤
      C * spectralTailMass innerRadius outerRadius broadening := by
  have bound {a b : ℝ} (hab : a ≤ b)
      (hwindow : ∀ x ∈ Set.Ioc a b, innerRadius ≤ |x| ∧ |x| ≤ outerRadius) :
      ‖∫ x in a..b, regularFactorErrorIntegrand factor broadening x‖ ≤
        C * (∫ x in a..b, spectralKernel x broadening) := by
    apply norm_integral_le_mul_integral_spectralKernel _ a b broadening C hab hbroadening.ne'
    intro x hx
    exact norm_spectralKernel_mul_le x broadening C
      (regularFactorError factor x broadening) hbroadening.le
      (herror x (hwindow x hx).1 (hwindow x hx).2)
  unfold regularFactorOuterErrorIntegral
  rw [← outer_spectralKernel_integrals_eq_tailMass _ _ _ hbroadening.ne', mul_add]
  refine (norm_add_le _ _).trans (add_le_add (bound (neg_le_neg hnested) ?_) (bound hnested ?_))
  · intro x hx
    rw [abs_of_nonpos (hx.2.trans (neg_nonpos.mpr hinner))]
    constructor <;> linarith [hx.1, hx.2]
  · intro x hx
    rw [abs_of_nonneg (hinner.trans hx.1.le)]
    exact ⟨hx.1.le, hx.2⟩

private theorem regularFactorErrorIntegral_eq_outer_add_inner
    (factor : ℝ × ℝ → ℂ)
    (innerRadius outerRadius broadening : ℝ)
    (hinner : 0 ≤ innerRadius) (hnested : innerRadius ≤ outerRadius)
    (hbroadening : broadening ≠ 0)
    (hslice : ContinuousOn (fun offset : ℝ => factor (offset, broadening))
      (Set.Icc (-outerRadius) outerRadius)) :
    regularFactorErrorIntegral factor outerRadius broadening =
      regularFactorOuterErrorIntegral
          factor innerRadius outerRadius broadening +
        (∫ offset in -innerRadius..innerRadius,
          regularFactorErrorIntegrand factor broadening offset) := by
  have houterNonneg : 0 ≤ outerRadius := le_trans hinner hnested
  have hcont := continuousOn_regularFactorErrorIntegrand
    factor outerRadius broadening hslice hbroadening
  have integrable {a b : ℝ} (ha : -outerRadius ≤ a) (hab : a ≤ b) (hb : b ≤ outerRadius) :
      IntervalIntegrable (regularFactorErrorIntegrand factor broadening) volume a b :=
    (hcont.mono (Set.Icc_subset_Icc ha hb)).intervalIntegrable_of_Icc hab
  have hleft := integrable le_rfl (neg_le_neg hnested) ((neg_nonpos.mpr hinner).trans houterNonneg)
  have hmiddle := integrable (neg_le_neg hnested) (neg_le_self hinner) hnested
  have hright := integrable ((neg_nonpos.mpr houterNonneg).trans hinner) hnested le_rfl
  have hleftMiddle := intervalIntegral.integral_add_adjacent_intervals hleft hmiddle
  have hwhole := intervalIntegral.integral_add_adjacent_intervals (hleft.trans hmiddle) hright
  unfold regularFactorErrorIntegral
  rw [← hwhole, ← hleftMiddle]
  unfold regularFactorOuterErrorIntegral
  ring

private theorem tendsto_regularFactorErrorIntegral_zero
    (factor : ℝ × ℝ → ℂ) (radius etaMax : ℝ)
    (hradiusPos : 0 < radius) (hetaMax : 0 < etaMax)
    (hcontinuous : ContinuousWithinAt factor
      (Set.Icc (-radius) radius ×ˢ Set.Icc (0 : ℝ) etaMax) (0, 0))
    (hslice : ∀ broadening : ℝ, 0 < broadening → broadening ≤ etaMax →
      ContinuousOn (fun offset : ℝ => factor (offset, broadening))
        (Set.Icc (-radius) radius))
    (hbound : ∃ C : ℝ, 0 ≤ C ∧
      ∀ p ∈ Set.Icc (-radius) radius ×ˢ Set.Icc (0 : ℝ) etaMax,
        ‖factor p - factor (0, 0)‖ ≤ C) :
    Tendsto
      (fun broadening : ℝ =>
        regularFactorErrorIntegral factor radius broadening)
      (nhdsWithin 0 (Set.Ioi 0))
      (nhds 0) := by
  rcases hbound with ⟨C, hCnonneg, hC⟩
  apply Metric.tendsto_nhds.2
  intro ε hε
  let tolerance : ℝ := ε / (4 * (Real.pi + 1))
  have hpiOnePos : 0 < Real.pi + 1 := by positivity
  have htolerancePos : 0 < tolerance := by
    dsimp [tolerance]
    positivity
  rcases exists_delta_norm_regularFactor_sub_pole_lt_of_coordinates
      factor radius etaMax tolerance hcontinuous htolerancePos with ⟨δ, hδ, hlocal⟩
  let innerRadius : ℝ := min (radius / 2) (δ / 2)
  have hinnerPos : 0 < innerRadius := by
    dsimp [innerRadius]
    exact lt_min_iff.mpr ⟨half_pos hradiusPos, half_pos hδ⟩
  have hinnerNonneg : 0 ≤ innerRadius := hinnerPos.le
  have hnested : innerRadius ≤ radius := by
    dsimp [innerRadius]
    exact (min_le_left _ _).trans (by linarith)
  have hinnerLtDelta : innerRadius < δ := by
    dsimp [innerRadius]
    exact lt_of_le_of_lt (min_le_right _ _) (by linarith)
  let etaRadius : ℝ := min δ etaMax
  have hetaRadiusPos : 0 < etaRadius := by
    dsimp [etaRadius]
    exact lt_min_iff.mpr ⟨hδ, hetaMax⟩
  have hwithin_le : nhdsWithin 0 (Set.Ioi 0) ≤ nhds (0 : ℝ) :=
    inf_le_left
  have hetaSmall : ∀ᶠ broadening : ℝ in nhdsWithin 0 (Set.Ioi 0),
      broadening < etaRadius :=
    hwithin_le (Iio_mem_nhds hetaRadiusPos)
  have hetaPos : ∀ᶠ broadening : ℝ in nhdsWithin 0 (Set.Ioi 0),
      0 < broadening := by
    change Set.Ioi (0 : ℝ) ∈ nhdsWithin 0 (Set.Ioi 0)
    exact self_mem_nhdsWithin
  let tailTolerance : ℝ := ε / (4 * (C + 1))
  have hCOnePos : 0 < C + 1 := by linarith
  have htailTolerancePos : 0 < tailTolerance := by
    dsimp [tailTolerance]
    exact div_pos hε (mul_pos (by norm_num) hCOnePos)
  have htail := tendsto_spectralTailMass_zero
    innerRadius radius hinnerPos hradiusPos
  have htailClose : ∀ᶠ broadening : ℝ in nhdsWithin 0 (Set.Ioi 0),
      dist (spectralTailMass innerRadius radius broadening) 0 <
        tailTolerance :=
    (Metric.tendsto_nhds.1 htail) tailTolerance htailTolerancePos
  filter_upwards [hetaPos, hetaSmall, htailClose] with broadening hbroadening hsmall htailCloseAt
  have hbroadeningLtDelta : broadening < δ :=
    lt_of_lt_of_le hsmall (min_le_left _ _)
  have hbroadeningLtEtaMax : broadening < etaMax :=
    lt_of_lt_of_le hsmall (min_le_right _ _)
  have hlocalAt : ∀ offset : ℝ, |offset| ≤ innerRadius →
      ‖regularFactorError factor offset broadening‖ ≤ tolerance := by
    intro offset hoffset
    have hmem : (offset, broadening) ∈
        Set.Icc (-radius) radius ×ˢ Set.Icc (0 : ℝ) etaMax :=
      ⟨abs_le.mp (hoffset.trans hnested),
        ⟨hbroadening.le, hbroadeningLtEtaMax.le⟩⟩
    have h := hlocal offset broadening hmem
      (lt_of_le_of_lt hoffset hinnerLtDelta)
      (by simpa [abs_of_pos hbroadening] using hbroadeningLtDelta)
    simpa [regularFactorError] using h.le
  have hannulusAt : ∀ offset : ℝ,
      innerRadius ≤ |offset| → |offset| ≤ radius →
      ‖regularFactorError factor offset broadening‖ ≤ C := by
    intro offset _ hoffsetOuter
    apply hC (offset, broadening)
    refine ⟨abs_le.mp hoffsetOuter, ?_⟩
    exact ⟨hbroadening.le, hbroadeningLtEtaMax.le⟩
  have hsplit := regularFactorErrorIntegral_eq_outer_add_inner
    factor innerRadius radius broadening hinnerNonneg hnested hbroadening.ne'
      (hslice broadening hbroadening hbroadeningLtEtaMax.le)
  have hboundAt :
      ‖regularFactorErrorIntegral factor radius broadening‖ ≤
        tolerance *
            (∫ offset in -innerRadius..innerRadius,
              spectralKernel offset broadening) +
          C * spectralTailMass innerRadius radius broadening := by
    rw [hsplit]
    calc
      ‖regularFactorOuterErrorIntegral
          factor innerRadius radius broadening +
        (∫ offset in -innerRadius..innerRadius,
          regularFactorErrorIntegrand factor broadening offset)‖ ≤
          _ + _ := norm_add_le _ _
      _ ≤ _ + _ := add_le_add
          (norm_regularFactorOuterErrorIntegral_le
            factor innerRadius radius broadening C hinnerNonneg hnested
            hbroadening hannulusAt)
          (norm_integral_spectralKernel_mul_regularFactorError_le
            factor innerRadius broadening tolerance hinnerNonneg hbroadening hlocalAt)
      _ = _ := add_comm _ _
  have hmassLtPi :=
    integral_spectralKernel_symmetric_lt_pi innerRadius broadening
  have hinnerTermLt :
      tolerance *
          (∫ offset in -innerRadius..innerRadius,
            spectralKernel offset broadening) < ε / 4 := by
    calc
      tolerance *
          (∫ offset in -innerRadius..innerRadius,
            spectralKernel offset broadening) <
        tolerance * (Real.pi + 1) :=
          mul_lt_mul_of_pos_left (by linarith [hmassLtPi]) htolerancePos
      _ = ε / 4 := by
        dsimp [tolerance]
        field_simp [ne_of_gt hpiOnePos]
  have htailLt :
      spectralTailMass innerRadius radius broadening < tailTolerance := by
    exact lt_of_le_of_lt (le_abs_self _) (by
      simpa [Real.dist_eq] using htailCloseAt)
  have houterTermLe :
      C * spectralTailMass innerRadius radius broadening ≤ ε / 4 := by
    calc
      C * spectralTailMass innerRadius radius broadening ≤
          C * tailTolerance :=
        mul_le_mul_of_nonneg_left (le_of_lt htailLt) hCnonneg
      _ ≤ (C + 1) * tailTolerance :=
        mul_le_mul_of_nonneg_right (by linarith) htailTolerancePos.le
      _ = ε / 4 := by
        dsimp [tailTolerance]
        field_simp [ne_of_gt hCOnePos]
  have hnormLt : ‖regularFactorErrorIntegral factor radius broadening‖ < ε := by
    linarith only [hboundAt, hinnerTermLt, houterTermLe, hε]
  simpa [dist_eq_norm] using hnormLt

private theorem integral_spectralKernel_mul_eq_error_add_mass_smul_pole
    (factor : ℝ × ℝ → ℂ) (radius broadening : ℝ)
    (hradius : 0 ≤ radius)
    (hbroadening : broadening ≠ 0)
    (hslice : ContinuousOn (fun offset : ℝ => factor (offset, broadening))
      (Set.Icc (-radius) radius)) :
    (∫ offset in -radius..radius,
        (spectralKernel offset broadening : ℂ) * factor (offset, broadening)) =
      regularFactorErrorIntegral factor radius broadening +
        (∫ offset in -radius..radius,
          spectralKernel offset broadening) • factor (0, 0) := by
  have herrorInt := (continuousOn_regularFactorErrorIntegrand
    factor radius broadening hslice hbroadening).intervalIntegrable_of_Icc
      (μ := MeasureTheory.volume) (neg_le_self hradius)
  have hkernelCont :=
    continuous_spectralKernel_fixed_broadening broadening hbroadening
  have hpoleInt : IntervalIntegrable
      (fun offset : ℝ =>
        spectralKernel offset broadening • factor (0, 0))
      MeasureTheory.volume (-radius) radius := by
    exact (hkernelCont.smul continuous_const).intervalIntegrable
      (μ := MeasureTheory.volume) (-radius) radius
  calc
    (∫ offset in -radius..radius,
        (spectralKernel offset broadening : ℂ) * factor (offset, broadening)) =
      ∫ offset in -radius..radius,
        regularFactorErrorIntegrand factor broadening offset +
          spectralKernel offset broadening • factor (0, 0) := by
        apply intervalIntegral.integral_congr
        intro offset _
        unfold regularFactorErrorIntegrand regularFactorError
        change
          (spectralKernel offset broadening : ℂ) * factor (offset, broadening) =
            (spectralKernel offset broadening : ℂ) *
                (factor (offset, broadening) - factor (0, 0)) +
              (spectralKernel offset broadening : ℂ) * factor (0, 0)
        ring
    _ = (∫ offset in -radius..radius,
          regularFactorErrorIntegrand factor broadening offset) +
        ∫ offset in -radius..radius,
          spectralKernel offset broadening • factor (0, 0) := by
        exact intervalIntegral.integral_add herrorInt hpoleInt
    _ = regularFactorErrorIntegral factor radius broadening +
        (∫ offset in -radius..radius,
          spectralKernel offset broadening) • factor (0, 0) := by
        unfold regularFactorErrorIntegral
        rw [intervalIntegral.integral_smul_const]

/-- A Lorentzian approximate identity extracts the pole value for a complex factor
continuous at the origin relative to a nonnegative-broadening rectangle, with continuous
positive-broadening energy slices and a uniform bound on that rectangle.
The positive upper regulator bound `etaMax` is arbitrary. -/
private theorem tendsto_integral_spectralKernel_mul_of_bounded
    (factor : ℝ × ℝ → ℂ) (radius etaMax : ℝ)
    (hradiusPos : 0 < radius) (hetaMax : 0 < etaMax)
    (hcontinuous : ContinuousWithinAt factor
      (Set.Icc (-radius) radius ×ˢ Set.Icc (0 : ℝ) etaMax) (0, 0))
    (hslice : ∀ broadening : ℝ, 0 < broadening → broadening ≤ etaMax →
      ContinuousOn (fun offset : ℝ => factor (offset, broadening))
        (Set.Icc (-radius) radius))
    (hbound : ∃ C : ℝ, 0 ≤ C ∧
      ∀ p ∈ Set.Icc (-radius) radius ×ˢ Set.Icc (0 : ℝ) etaMax,
        ‖factor p - factor (0, 0)‖ ≤ C) :
    Tendsto
      (fun broadening : ℝ =>
        ∫ offset in -radius..radius,
          (spectralKernel offset broadening : ℂ) * factor (offset, broadening))
      (nhdsWithin 0 (Set.Ioi 0))
      (nhds (Real.pi • factor (0, 0))) := by
  have herror := tendsto_regularFactorErrorIntegral_zero
    factor radius etaMax hradiusPos hetaMax hcontinuous hslice hbound
  have hmass := tendsto_integral_spectralKernel_symmetric radius hradiusPos
  have hsum := herror.add (hmass.smul_const (factor (0, 0)))
  rw [zero_add] at hsum
  apply hsum.congr'
  filter_upwards [eventually_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds hetaMax)]
    with broadening hpos hsmall
  exact (integral_spectralKernel_mul_eq_error_add_mass_smul_pole
    factor radius broadening hradiusPos.le (ne_of_gt hpos)
      (hslice broadening hpos (le_of_lt hsmall))).symm

/-- The fixed-window convolution with the Lorentzian spectral kernel extracts the
value at the pole for a factor continuous on a compact nonnegative-broadening
rectangle of some positive width. No negative-broadening continuity is needed. -/
theorem tendsto_integral_spectralKernel_mul
    (factor : ℝ × ℝ → ℂ) (radius : ℝ)
    (hradiusPos : 0 < radius)
    (hrectangle : ∃ etaMax : ℝ, 0 < etaMax ∧
      ContinuousOn factor
        (Set.Icc (-radius) radius ×ˢ Set.Icc (0 : ℝ) etaMax)) :
    Tendsto
      (fun broadening : ℝ =>
        ∫ offset in -radius..radius,
          (spectralKernel offset broadening : ℂ) * factor (offset, broadening))
      (nhdsWithin 0 (Set.Ioi 0))
      (nhds (Real.pi • factor (0, 0))) := by
  rcases hrectangle with ⟨etaMax, hetaMax, hrectangle⟩
  have hcontinuous : ContinuousWithinAt factor
      (Set.Icc (-radius) radius ×ˢ Set.Icc (0 : ℝ) etaMax) (0, 0) := by
    apply hrectangle
    exact ⟨⟨by linarith, hradiusPos.le⟩, ⟨le_refl 0, hetaMax.le⟩⟩
  have hslice : ∀ broadening : ℝ, 0 < broadening → broadening ≤ etaMax →
      ContinuousOn (fun offset : ℝ => factor (offset, broadening))
        (Set.Icc (-radius) radius) := by
    intro broadening hpos hle
    have hpath : ContinuousOn (fun offset : ℝ => (offset, broadening))
        (Set.Icc (-radius) radius) := by fun_prop
    exact hrectangle.comp hpath (by
      intro offset hoffset
      exact ⟨hoffset, ⟨hpos.le, hle⟩⟩)
  have hcompact : IsCompact
      (Set.Icc (-radius) radius ×ˢ Set.Icc (0 : ℝ) etaMax) :=
    isCompact_Icc.prod isCompact_Icc
  have hbound : ∃ C : ℝ, 0 ≤ C ∧
      ∀ p ∈ Set.Icc (-radius) radius ×ˢ Set.Icc (0 : ℝ) etaMax,
        ‖factor p - factor (0, 0)‖ ≤ C := by
    have hconstant : ContinuousOn (fun _ : ℝ × ℝ => factor (0, 0))
        (Set.Icc (-radius) radius ×ˢ Set.Icc (0 : ℝ) etaMax) :=
      continuousOn_const
    rcases hcompact.exists_bound_of_continuousOn
      (hrectangle.sub hconstant) with ⟨C, hC⟩
    refine ⟨max C 0, le_max_right _ _, ?_⟩
    intro p hp
    exact le_trans (hC p hp) (le_max_left _ _)
  exact tendsto_integral_spectralKernel_mul_of_bounded
    factor radius etaMax hradiusPos hetaMax hcontinuous hslice hbound

/-- Positive densities with known total mass and uniform vanishing away from one point
extract the value of a jointly continuous test function there. The parameter of the
test function may run on a different, converging trajectory of the same filter. -/
theorem tendsto_integral_mul_of_concentration
    {ι X : Type*} [TopologicalSpace X] (l : Filter ι) (a b x₀ : ℝ) (hab : a ≤ b)
    (ρ : ι → ℝ → ℝ) (mass : ℝ)
    (hρ : ∀ᶠ q in l, Continuous (ρ q) ∧ ∀ x ∈ Set.Icc a b, 0 ≤ ρ q x)
    (hmass : Tendsto (fun q => ∫ x in a..b, ρ q x) l (nhds mass))
    (hoff : ∀ δ > 0, ∀ ε > 0, ∀ᶠ q in l, ∀ x ∈ Set.Icc a b, δ ≤ dist x x₀ → ρ q x ≤ ε)
    (u : ι → X) (u₀ : X) (hu : Tendsto u l (nhds u₀))
    (f : X × ℝ → ℂ) (hf : Continuous f) :
    Tendsto (fun q => ∫ x in a..b, (ρ q x : ℂ) * f (u q, x)) l
      (nhds ((mass : ℂ) * f (u₀, x₀))) := by
  let F := f (u₀, x₀)
  let e (q : ι) (x : ℝ) := (ρ q x : ℂ) * (f (u q, x) - F)
  have hε₀ : Tendsto (fun q => ∫ x in a..b, e q x) l (nhds 0) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    let D := |mass| + (b-a) + 1
    have hD : 0 < D := by dsimp [D]; linarith [abs_nonneg mass]
    let τ := ε / (2*D)
    have hτ : 0 < τ := by dsimp [τ]; positivity
    let g (z : X × ℝ) := ‖f z - F‖
    have hg : Continuous g := (hf.sub continuous_const).norm
    obtain ⟨B, hB⟩ := ((isCompact_Icc (a := a) (b := b)).image (show Continuous fun x : ℝ => g (u₀,x) by fun_prop)).bddAbove
    let C := max B 0 + 1
    have hC : 0 < C := by dsimp [C]; positivity
    have hglobal : ∀ᶠ q in l, ∀ x ∈ Set.Icc a b, g (u q,x) < C := by
      refine hu.eventually (p := fun z => ∀ x ∈ Set.Icc a b, g (z,x) < C) ?_
      apply isCompact_Icc.eventually_forall_of_forall_eventually (P := fun z x => g (z,x) < C)
      intro x hx
      have hb : g (u₀,x) ≤ B := hB ⟨x,hx,rfl⟩
      have hc : g (u₀,x) < C := (hb.trans (le_max_left B 0)).trans_lt (lt_add_one _)
      exact (hg.continuousAt (x := (u₀,x))).eventually (Iio_mem_nhds hc)
    have hval : g (u₀,x₀) < τ := by simpa only [g, F, sub_self, norm_zero] using hτ
    have hlocal : ∀ᶠ z : X × ℝ in nhds (u₀,x₀), g z < τ :=
      (hg.continuousAt (x := (u₀,x₀))).eventually (Iio_mem_nhds hval)
    rw [nhds_prod_eq, Filter.eventually_prod_iff] at hlocal
    obtain ⟨U,hU,S,hS,hUS⟩ := hlocal
    obtain ⟨δ,hδ,hδS⟩ := Metric.mem_nhds_iff.mp hS
    have hM : ∀ᶠ q in l, (∫ x in a..b, ρ q x) < |mass| + 1 :=
      hmass.eventually (Iio_mem_nhds ((le_abs_self mass).trans_lt (lt_add_one _)))
    filter_upwards [hρ, hglobal, hu hU, hoff δ hδ (τ/C) (div_pos hτ hC), hM] with q hq hG hUq hfar hMq
    rw [dist_zero_right]
    have hd (x : ℝ) (hx : x ∈ Set.Ioc a b) : ‖e q x‖ ≤ τ * ρ q x + τ := by
      have hx' : x ∈ Set.Icc a b := ⟨hx.1.le,hx.2⟩
      have hρx := hq.2 x hx'
      have he : ‖e q x‖ = ρ q x * g (u q,x) := by
        simp only [e, g, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hρx]
      rw [he]
      by_cases hnear : dist x x₀ < δ
      · exact (mul_le_mul_of_nonneg_left (hUS hUq (hδS hnear)).le hρx).trans
          (by rw [mul_comm (ρ q x)]; exact le_add_of_nonneg_right hτ.le)
      · have hb := mul_le_mul (hfar x hx' (le_of_not_gt hnear)) (hG x hx').le (norm_nonneg _) (by positivity)
        rw [div_mul_cancel₀ _ hC.ne'] at hb
        exact hb.trans (le_add_of_nonneg_left (mul_nonneg hτ.le hρx))
    have hi : ‖∫ x in a..b, e q x‖ ≤ ∫ x in a..b, τ * ρ q x + τ :=
      intervalIntegral.norm_integral_le_of_norm_le hab (.of_forall hd)
        (((hq.1.const_mul τ).add_const τ).intervalIntegrable a b)
    rw [intervalIntegral.integral_add ((hq.1.const_mul τ).intervalIntegrable a b)
      (continuous_const.intervalIntegrable a b), intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const, smul_eq_mul] at hi
    refine hi.trans_lt ?_
    calc
      _ ≤ τ * D := by dsimp only [D]; linarith [mul_le_mul_of_nonneg_left hMq.le hτ.le]
      _ = ε / 2 := by
        dsimp only [τ]
        rw [← div_div, div_mul_cancel₀ _ hD.ne']
      _ < ε := by linarith
  have htarget := hε₀.add ((Complex.continuous_ofReal.tendsto mass).comp hmass |>.mul_const F)
  simp only [Function.comp_def, zero_add] at htarget
  apply htarget.congr'
  filter_upwards [hρ] with q hq
  have h1 : Continuous fun x : ℝ => (ρ q x : ℂ) := Complex.continuous_ofReal.comp hq.1
  have h2 : Continuous fun x : ℝ => f (u q,x) := by fun_prop
  simp only [e, mul_sub]
  have hi1 : IntervalIntegrable (fun x => (ρ q x : ℂ) * f (u q,x)) volume a b :=
    (h1.mul h2).intervalIntegrable a b
  have hi2 : IntervalIntegrable (fun x => (ρ q x : ℂ) * F) volume a b :=
    (h1.mul_const F).intervalIntegrable a b
  rw [intervalIntegral.integral_sub hi1 hi2, intervalIntegral.integral_mul_const,
    intervalIntegral.integral_ofReal, sub_add_cancel]

end

end Lorentzian
