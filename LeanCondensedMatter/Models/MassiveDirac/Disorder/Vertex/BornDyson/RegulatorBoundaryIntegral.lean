import LeanCondensedMatter.Transport.Analysis.ContinuumMeasure
import LeanCondensedMatter.Models.MassiveDirac.Disorder.Vertex.BornDyson.RegulatorBoundary
import LeanCondensedMatter.Models.MassiveDirac.TransportDomain
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

set_option linter.style.header false

/-!
# Integrated external-regulator boundary of the Born-Dyson current rung

The fixed-radial-momentum `η → 0⁺` limits are owned upstream by
`Disorder.Vertex.BornDyson.RegulatorBoundary`. This module owns the integrated boundary: an internal
dominated-convergence bridge, shared radial factorization of the current-rung entries, and
compact domination from a nonvanishing boundary denominator. The
model-specific real-renormalization condition and the denominator nonvanishing result it protects
are consumed from the zero-broadening Born-Dyson propagator boundary.

The cutoff and disorder strength remain fixed. No weak-disorder, ultraviolet, solved-ladder,
conductivity, or simultaneous-limit statement is introduced here.
-/

namespace QuantumTheory.Models.MassiveDirac

noncomputable section

open Filter MeasureTheory Set
open QuantumTheory.Transport
open scoped Interval

/-- The common radial weight is continuous on a pole-free integration interval. -/
theorem continuousOn_bornDysonBoundaryRadialWeight
    (v m probeEnergy disorderStrength hbar pMax : ℝ) [NeZero hbar]
    (hden : ∀ p ∈ [[(0 : ℝ), pMax]],
      finiteCutoffContinuumBornDysonRetardedAdvancedDenominatorProductZeroBroadeningBoundary
        v m p probeEnergy disorderStrength hbar pMax ≠ 0) :
    ContinuousOn (fun p : ℝ =>
      (weightedMomentumMeasurePrefactor disorderStrength hbar : ℂ) * (p : ℂ) *
        ((2 * Real.pi : ℝ) : ℂ) *
        (finiteCutoffContinuumBornDysonRetardedAdvancedDenominatorProductZeroBroadeningBoundary
          v m p probeEnergy disorderStrength hbar pMax)⁻¹) [[(0 : ℝ), pMax]] := by
  have hc : Continuous (fun p : ℝ =>
      finiteCutoffContinuumBornDysonRetardedAdvancedDenominatorProductZeroBroadeningBoundary
        v m p probeEnergy disorderStrength hbar pMax) := by
    unfold finiteCutoffContinuumBornDysonRetardedAdvancedDenominatorProductZeroBroadeningBoundary
      finiteCutoffContinuumBornDysonDenominatorZeroBroadeningBoundary
    fun_prop
  have hinv := hc.continuousOn.inv₀ hden
  have hw : ContinuousOn (fun p : ℝ =>
      (weightedMomentumMeasurePrefactor disorderStrength hbar : ℂ) * (p : ℂ)) [[(0 : ℝ), pMax]] :=
    (Complex.continuous_ofReal.const_mul _).continuousOn
  exact (hw.mul continuousOn_const).mul hinv

private theorem continuousOn_boundaryCurrentRung
    (i j : Fin 2) (v m probeEnergy disorderStrength hbar pMax : ℝ) [NeZero hbar]
    (hden : ∀ p ∈ [[(0 : ℝ), pMax]],
      finiteCutoffContinuumBornDysonRetardedAdvancedDenominatorProductZeroBroadeningBoundary
        v m p probeEnergy disorderStrength hbar pMax ≠ 0) :
    ContinuousOn (fun p =>
      finiteCutoffContinuumBornDysonRetardedAdvancedCurrentRungRadialIntegrandZeroBroadeningBoundary
        i j v m p probeEnergy disorderStrength hbar pMax) [[(0 : ℝ), pMax]] := by
  have hw := continuousOn_bornDysonBoundaryRadialWeight v m probeEnergy disorderStrength hbar pMax hden
  have heq : Set.EqOn (fun p =>
      finiteCutoffContinuumBornDysonRetardedAdvancedCurrentRungRadialIntegrandZeroBroadeningBoundary
        i j v m p probeEnergy disorderStrength hbar pMax)
      (fun p : ℝ =>
      (weightedMomentumMeasurePrefactor disorderStrength hbar : ℂ) * (p : ℂ) *
        ((2 * Real.pi : ℝ) : ℂ) *
        (finiteCutoffContinuumBornDysonRetardedAdvancedDenominatorProductZeroBroadeningBoundary
          v m p probeEnergy disorderStrength hbar pMax)⁻¹ *
        finiteCutoffContinuumBornDysonRetardedAdvancedAngularNumeratorZeroBroadeningBoundary
          i j v m probeEnergy disorderStrength hbar pMax) [[(0 : ℝ), pMax]] := by
    intro p hp
    simp only [finiteCutoffContinuumBornDysonRetardedAdvancedCurrentRungRadialIntegrandZeroBroadeningBoundary,
      ite_eq_left (hden p hp), mul_assoc]
  refine ContinuousOn.congr ?_ heq
  exact hw.mul continuousOn_const

open scoped Classical in
/-- The fixed-disorder boundary coefficient uses the radial integral when the whole
window is free of poles. Extend it by zero for use in one-sided disorder limits. -/
noncomputable def finiteCutoffContinuumBornDysonRetardedAdvancedCurrentRungCoefficientZeroBroadeningBoundary
    (i j : Fin 2)
    (v m probeEnergy disorderStrength hbar pMax : ℝ) [NeZero hbar] : ℂ :=
  if hden : ∀ p ∈ [[(0 : ℝ), pMax]],
      finiteCutoffContinuumBornDysonRetardedAdvancedDenominatorProductZeroBroadeningBoundary
        v m p probeEnergy disorderStrength hbar pMax ≠ 0 then
    have _hi := (continuousOn_boundaryCurrentRung
      i j v m probeEnergy disorderStrength hbar pMax hden).intervalIntegrable (μ := volume)
    ∫ p in (0 : ℝ)..pMax,
      finiteCutoffContinuumBornDysonRetardedAdvancedCurrentRungRadialIntegrandZeroBroadeningBoundary
        i j v m p probeEnergy disorderStrength hbar pMax
  else 0

/-- All zero-broadening current-rung entries share the same radial integral; their angular
numerators are independent of radial momentum. The denominator must be nonzero throughout
the radial interval, including the endpoints. -/
theorem finiteCutoffContinuumBornDysonRetardedAdvancedCurrentRungCoefficientZeroBroadeningBoundary_eq_angularNumerator_mul_integral
    (i j : Fin 2) (v m probeEnergy disorderStrength hbar pMax : ℝ) [NeZero hbar]
    (hden : ∀ p ∈ [[(0 : ℝ), pMax]],
      finiteCutoffContinuumBornDysonRetardedAdvancedDenominatorProductZeroBroadeningBoundary
        v m p probeEnergy disorderStrength hbar pMax ≠ 0) :
    finiteCutoffContinuumBornDysonRetardedAdvancedCurrentRungCoefficientZeroBroadeningBoundary
        i j v m probeEnergy disorderStrength hbar pMax =
      finiteCutoffContinuumBornDysonRetardedAdvancedAngularNumeratorZeroBroadeningBoundary
          i j v m probeEnergy disorderStrength hbar pMax *
        ∫ p in (0 : ℝ)..pMax,
          (weightedMomentumMeasurePrefactor disorderStrength hbar : ℂ) * (p : ℂ) *
            ((2 * Real.pi : ℝ) : ℂ) *
            (finiteCutoffContinuumBornDysonRetardedAdvancedDenominatorProductZeroBroadeningBoundary
              v m p probeEnergy disorderStrength hbar pMax)⁻¹ := by
  have hi := (continuousOn_bornDysonBoundaryRadialWeight
    v m probeEnergy disorderStrength hbar pMax hden).intervalIntegrable (μ := volume)
  have _hi := hi.const_mul
    (finiteCutoffContinuumBornDysonRetardedAdvancedAngularNumeratorZeroBroadeningBoundary
      i j v m probeEnergy disorderStrength hbar pMax)
  have _hr := (continuousOn_boundaryCurrentRung
    i j v m probeEnergy disorderStrength hbar pMax hden).intervalIntegrable (μ := volume)
  rw [finiteCutoffContinuumBornDysonRetardedAdvancedCurrentRungCoefficientZeroBroadeningBoundary,
    dite_eq_left hden]
  dsimp only
  rw [← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro p hp
  dsimp only
  rw [finiteCutoffContinuumBornDysonRetardedAdvancedCurrentRungRadialIntegrandZeroBroadeningBoundary,
    ite_eq_left (hden p hp)]
  ring

/-- Canonical zero-broadening boundary of the source-`σₓ` current rung. -/
noncomputable def finiteCutoffContinuumBornDysonCurrentRungVectorZeroBroadeningBoundary
    (v m probeEnergy disorderStrength hbar pMax : ℝ) [NeZero hbar] : Fin 2 → ℂ :=
  fun output =>
    finiteCutoffContinuumBornDysonRetardedAdvancedCurrentRungCoefficientZeroBroadeningBoundary
      output 0 v m probeEnergy disorderStrength hbar pMax

private theorem eventually_norm_finiteCutoffContinuumBornDysonDenominator_lower_bound
    (side : SpectralSide)
    (v m probeEnergy disorderStrength hbar pMax : ℝ) [NeZero hbar]
    (hpMax : 0 ≤ pMax) (hvelocity : v ≠ 0) (hmetal : |m| < probeEnergy)
    (hcutoff : probeEnergy ^ 2 - m ^ 2 < v ^ 2 * pMax ^ 2)
    (hden : ∀ p ∈ Set.Icc (0 : ℝ) pMax,
      finiteCutoffContinuumBornDysonDenominatorZeroBroadeningBoundary
        side v m p probeEnergy disorderStrength hbar pMax ≠ 0) :
    ∃ c : ℝ, 0 < c ∧
      ∀ᶠ broadening : ℝ in nhdsWithin 0 (Set.Ioi 0),
        ∀ p ∈ Set.Icc (0 : ℝ) pMax,
          c ≤ ‖finiteCutoffContinuumBornDysonDenominator
            side v m p 0 probeEnergy broadening disorderStrength hbar pMax‖ := by
  have hcont : Continuous (fun p : ℝ =>
      ‖finiteCutoffContinuumBornDysonDenominatorZeroBroadeningBoundary
        side v m p probeEnergy disorderStrength hbar pMax‖) := by
    unfold finiteCutoffContinuumBornDysonDenominatorZeroBroadeningBoundary
    fun_prop
  obtain ⟨pMin, hpMin, hmin⟩ :=
    isCompact_Icc.exists_isMinOn (nonempty_Icc.2 hpMax) hcont.continuousOn
  let δ : ℝ :=
    ‖finiteCutoffContinuumBornDysonDenominatorZeroBroadeningBoundary
      side v m pMin probeEnergy disorderStrength hbar pMax‖
  have hδ : 0 < δ := by
    dsimp [δ]
    exact norm_pos_iff.mpr (hden pMin hpMin)
  have hzero :=
    tendsto_finiteCutoffContinuumBornDysonDenominator_broadening_zero
      side v m 0 probeEnergy disorderStrength hbar pMax hvelocity hmetal hcutoff
  have hclose :
      ∀ᶠ broadening : ℝ in nhdsWithin 0 (Set.Ioi 0),
        dist
          (finiteCutoffContinuumBornDysonDenominator
            side v m 0 0 probeEnergy broadening disorderStrength hbar pMax)
          (finiteCutoffContinuumBornDysonDenominatorZeroBroadeningBoundary
            side v m 0 probeEnergy disorderStrength hbar pMax) < δ / 2 :=
    (Metric.tendsto_nhds.1 hzero) (δ / 2) (half_pos hδ)
  let c : ℝ := δ / 2
  refine ⟨c, by dsimp [c]; exact half_pos hδ, ?_⟩
  filter_upwards [hclose] with broadening hcloseAt
  intro p hp
  let D0 := finiteCutoffContinuumBornDysonDenominatorZeroBroadeningBoundary
    side v m p probeEnergy disorderStrength hbar pMax
  let D := finiteCutoffContinuumBornDysonDenominator
    side v m p 0 probeEnergy broadening disorderStrength hbar pMax
  have hdiff :
      D - D0 =
        finiteCutoffContinuumBornDysonDenominator
            side v m 0 0 probeEnergy broadening disorderStrength hbar pMax -
          finiteCutoffContinuumBornDysonDenominatorZeroBroadeningBoundary
            side v m 0 probeEnergy disorderStrength hbar pMax := by
    dsimp [D, D0]
    unfold finiteCutoffContinuumBornDysonDenominator massiveDiracDenominator
      finiteCutoffContinuumBornDysonDenominatorZeroBroadeningBoundary
    ring_nf
  have herr : ‖D - D0‖ < c := by
    rw [hdiff]
    simpa [c, dist_eq_norm] using hcloseAt
  have htri : ‖D0‖ ≤ ‖D - D0‖ + ‖D‖ := by
    simpa only [sub_add_cancel, norm_sub_rev] using
      (norm_add_le (D0 - D) D)
  have hboundaryLower : δ ≤ ‖D0‖ := by
    simpa [δ, D0] using hmin hp
  dsimp [c] at herr ⊢
  linarith [hboundaryLower, htri]

/-- If the fixed-cutoff zero-broadening RA denominator product is nonzero on the whole radial
interval, the normalized finite-cutoff current-rung integral converges as `η → 0⁺` without requiring
callers to supply separate measurability or domination hypotheses. -/
theorem tendsto_finiteCutoffContinuumBornDysonRetardedAdvancedCurrentRungCoefficient_broadening_zero_of_boundary_denominator_nonzero
    (i j : Fin 2)
    (v m probeEnergy disorderStrength hbar pMax : ℝ) [NeZero hbar]
    (hpMax : 0 ≤ pMax) (hdisorder : 0 ≤ disorderStrength)
    (hvelocity : v ≠ 0) (hmetal : |m| < probeEnergy)
    (hcutoff : probeEnergy ^ 2 - m ^ 2 < v ^ 2 * pMax ^ 2)
    (hden : ∀ p ∈ Set.Icc (0 : ℝ) pMax,
      finiteCutoffContinuumBornDysonRetardedAdvancedDenominatorProductZeroBroadeningBoundary
        v m p probeEnergy disorderStrength hbar pMax ≠ 0) :
    Tendsto
      (fun broadening : ℝ =>
        finiteCutoffContinuumBornDysonRetardedAdvancedCurrentRungCoefficient
          i j v m probeEnergy broadening disorderStrength hbar pMax)
      (nhdsWithin 0 (Set.Ioi 0))
      (nhds
        (finiteCutoffContinuumBornDysonRetardedAdvancedCurrentRungCoefficientZeroBroadeningBoundary
          i j v m probeEnergy disorderStrength hbar pMax)) := by
  obtain ⟨cR, hcR, hRlower⟩ :=
    eventually_norm_finiteCutoffContinuumBornDysonDenominator_lower_bound
      .retarded v m probeEnergy disorderStrength hbar pMax
      hpMax hvelocity hmetal hcutoff (fun p hp => left_ne_zero_of_mul (hden p hp))
  obtain ⟨cA, hcA, hAlower⟩ :=
    eventually_norm_finiteCutoffContinuumBornDysonDenominator_lower_bound
      .advanced v m probeEnergy disorderStrength hbar pMax
      hpMax hvelocity hmetal hcutoff (fun p hp => right_ne_zero_of_mul (hden p hp))
  let numeratorBoundary : ℂ :=
    finiteCutoffContinuumBornDysonRetardedAdvancedAngularNumeratorZeroBroadeningBoundary
      i j v m probeEnergy disorderStrength hbar pMax
  have hnum :=
    tendsto_finiteCutoffContinuumBornDysonRetardedAdvancedAngularNumerator_broadening_zero
      i j v m probeEnergy disorderStrength hbar pMax hvelocity hmetal hcutoff
  have hnumClose :
      ∀ᶠ broadening : ℝ in nhdsWithin 0 (Set.Ioi 0),
        dist
          (finiteCutoffContinuumBornDysonRetardedAdvancedAngularNumerator
            i j v m probeEnergy broadening disorderStrength hbar pMax)
          numeratorBoundary < 1 := by
    simpa [numeratorBoundary] using (Metric.tendsto_nhds.1 hnum) 1 zero_lt_one
  let cDen : ℝ := cR * cA
  have hcDen : 0 < cDen := mul_pos hcR hcA
  let boundValue : ℝ :=
    ‖((weightedMomentumMeasurePrefactor disorderStrength hbar : ℝ) : ℂ)‖ * pMax *
      ‖(((2 * Real.pi : ℝ) : ℂ))‖ * cDen⁻¹ * (‖numeratorBoundary‖ + 1)
  let F := fun broadening p =>
    finiteCutoffContinuumBornDysonRetardedAdvancedCurrentRungRadialIntegrand
      i j v m p probeEnergy broadening disorderStrength hbar pMax
  have hc (broadening : ℝ) (hbroadening : broadening ≠ 0) : Continuous (F broadening) :=
    continuous_finiteBroadeningBornCurrentRungRadialIntegrand
      i j v m probeEnergy broadening disorderStrength hbar pMax hbroadening hdisorder hpMax
  have hBound :
      ∀ᶠ broadening : ℝ in nhdsWithin 0 (Set.Ioi 0),
        ∀ᵐ p ∂(volume : Measure ℝ), p ∈ Set.uIoc (0 : ℝ) pMax →
          ‖F broadening p‖ ≤ boundValue := by
    filter_upwards [self_mem_nhdsWithin, hRlower, hAlower, hnumClose] with
      broadening hbroadening hRlowerAt hAlowerAt hnumCloseAt
    rw [Set.uIoc_of_le hpMax]
    refine Eventually.of_forall fun p hp' => ?_
    have hp : p ∈ Set.Icc (0 : ℝ) pMax := Set.Ioc_subset_Icc_self hp'
    dsimp only [F]
    have hproductLower :
        cDen ≤
          ‖finiteCutoffContinuumBornDysonRetardedAdvancedDenominatorProduct
            v m p probeEnergy broadening disorderStrength hbar pMax‖ := by
      dsimp only [cDen]
      rw [finiteCutoffContinuumBornDysonRetardedAdvancedDenominatorProduct, norm_mul]
      exact mul_le_mul (hRlowerAt p hp) (hAlowerAt p hp)
        (le_of_lt hcA) (norm_nonneg _)
    have hne := norm_pos_iff.mp (lt_of_lt_of_le hcDen hproductLower)
    have hinvBound :
        ‖(finiteCutoffContinuumBornDysonRetardedAdvancedDenominatorProduct
          v m p probeEnergy broadening disorderStrength hbar pMax)⁻¹‖ ≤ cDen⁻¹ := by
      rw [norm_inv]
      exact (inv_le_inv₀ (lt_of_lt_of_le hcDen hproductLower) hcDen).2 hproductLower
    let numerator :=
      finiteCutoffContinuumBornDysonRetardedAdvancedAngularNumerator
        i j v m probeEnergy broadening disorderStrength hbar pMax
    have hnumBound : ‖numerator‖ ≤ ‖numeratorBoundary‖ + 1 := by
      have htri := norm_add_le (numerator - numeratorBoundary) numeratorBoundary
      rw [sub_add_cancel] at htri
      have hnumErr : ‖numerator - numeratorBoundary‖ < 1 := by
        simpa only [numerator, dist_eq_norm] using hnumCloseAt
      linarith
    dsimp only [numerator] at hnumBound
    have hpNorm : ‖(p : ℂ)‖ ≤ pMax := by
      simpa only [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hp.1] using hp.2
    rw [finiteCutoffContinuumBornDysonRetardedAdvancedCurrentRungRadialIntegrand,
      finiteCutoffContinuumBornDysonRetardedAdvancedAngularCoefficient_eq_denominatorForm
        i j v m p probeEnergy broadening disorderStrength hbar pMax hne]
    simp only [norm_mul]
    dsimp [boundValue]
    simp only [← mul_assoc]
    gcongr
  have hnonzero : ∀ p ∈ [[(0 : ℝ), pMax]],
      finiteCutoffContinuumBornDysonRetardedAdvancedDenominatorProductZeroBroadeningBoundary
        v m p probeEnergy disorderStrength hbar pMax ≠ 0 := by
    rwa [Set.uIcc_of_le hpMax]
  have _hi := (continuousOn_boundaryCurrentRung
    i j v m probeEnergy disorderStrength hbar pMax hnonzero).intervalIntegrable (μ := volume)
  have _hf (b : ℝ) (hb : b ≠ 0) := (hc b hb).intervalIntegrable (μ := volume) 0 pMax
  rw [finiteCutoffContinuumBornDysonRetardedAdvancedCurrentRungCoefficientZeroBroadeningBoundary,
    dite_eq_left hnonzero]
  dsimp only
  refine Tendsto.congr' ?_ (intervalIntegral.tendsto_integral_filter_of_dominated_convergence
    (F := F) (fun _ => boundValue) ?_ hBound intervalIntegrable_const ?_)
  · filter_upwards [self_mem_nhdsWithin] with b hb
    exact (finiteCutoffContinuumBornDysonRetardedAdvancedCurrentRungCoefficient_eq_integral
      i j v m probeEnergy b disorderStrength hbar pMax (ne_of_gt hb) hdisorder hpMax).symm
  · filter_upwards [self_mem_nhdsWithin] with b hb
    exact (hc b (ne_of_gt hb)).stronglyMeasurable.aestronglyMeasurable
  · rw [Set.uIoc_of_le hpMax]
    exact Eventually.of_forall fun p hp =>
      tendsto_finiteCutoffContinuumBornDysonRetardedAdvancedCurrentRungRadialIntegrand_broadening_zero
        i j v m p probeEnergy disorderStrength hbar pMax
        hvelocity hmetal hcutoff (hden p (Set.Ioc_subset_Icc_self hp))

/-- Real Born renormalization below one keeps both boundary denominators nonzero,
so the finite-η canonical current-rung vector converges at fixed disorder. -/
theorem tendsto_finiteCutoffContinuumBornDysonCurrentRungVector_broadening_zero_of_boundary_realRenormalization_lt_one
    (regime : FixedCutoffMetallicBornRegime)
    (hrenorm :
      finiteCutoffContinuumBornBoundaryRealRenormalization
        regime.v regime.m regime.probeEnergy regime.disorderStrength regime.hbar regime.pMax < 1) :
    Tendsto
      (fun broadening : ℝ =>
        finiteCutoffContinuumBornDysonCurrentRungVector
          regime.v regime.m regime.probeEnergy broadening regime.disorderStrength regime.hbar regime.pMax)
      (nhdsWithin 0 (Set.Ioi 0))
      (nhds
        (finiteCutoffContinuumBornDysonCurrentRungVectorZeroBroadeningBoundary
          regime.v regime.m regime.probeEnergy regime.disorderStrength regime.hbar regime.pMax)) := by
  rw [tendsto_pi_nhds]
  intro output
  have hvelocity := regime.velocity_ne_zero
  rcases regime with ⟨v, m, probeEnergy, disorderStrength, hbar, pMax, hpMax, hhbar,
    hdisorder, hmetal, hcutoff⟩
  letI : NeZero hbar := ⟨hhbar⟩
  apply
    tendsto_finiteCutoffContinuumBornDysonRetardedAdvancedCurrentRungCoefficient_broadening_zero_of_boundary_denominator_nonzero
      output 0 v m probeEnergy disorderStrength hbar pMax hpMax hdisorder.le
      hvelocity hmetal hcutoff
  intro p _
  exact
    finiteCutoffContinuumBornDysonRetardedAdvancedDenominatorProductZeroBroadeningBoundary_ne_zero
      v m p probeEnergy disorderStrength hbar pMax
      hvelocity hdisorder hmetal hcutoff hrenorm

end

end QuantumTheory.Models.MassiveDirac
