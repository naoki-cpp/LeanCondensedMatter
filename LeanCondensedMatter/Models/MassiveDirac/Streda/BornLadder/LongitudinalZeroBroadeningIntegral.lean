import LeanCondensedMatter.Math.Analysis.Calculus.EntrywiseIntegral
import LeanCondensedMatter.Math.LinearAlgebra.Matrix.FinTwoCharpoly
import LeanCondensedMatter.Math.Analysis.Fourier.PauliHarmonics
import LeanCondensedMatter.Transport.Analysis.ContinuumMeasure
import LeanCondensedMatter.Models.MassiveDirac.Streda.BornLadder.LongitudinalSameSide
import LeanCondensedMatter.Transport.Disorder.InPlaneLadder
import LeanCondensedMatter.Models.MassiveDirac.Streda.BornLadder.RadialDenominator
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

set_option linter.style.header false

/-!
# Zero-broadening longitudinal Středa radial integral

The ordered measured-`x`, source-`x` response composes the integrated RA current rung with the
canonical same-side RR/AA radial remainder. This gives its fixed-disorder `η → 0⁺` boundary without
a second Středa DCT layer or reopening the same-side endpoint analysis.
-/

namespace QuantumTheory.Models.MassiveDirac

noncomputable section

open Filter MeasureTheory QuantumTheory.Transport
open scoped Interval

private def finiteBroadeningLongitudinalMomentumEndpointForm
    (e v m probeEnergy broadening disorderStrength hbar pMax : ℝ) : ℂ :=
  let q : ℂ := (((-e : ℝ) : ℂ)) * (((v : ℝ) : ℂ))
  let pref : ℂ :=
    (weightedMomentumMeasurePrefactor disorderStrength hbar : ℂ)
  let solved := finiteCutoffContinuumBornDysonLadderSolvedVector
    v m probeEnergy broadening disorderStrength hbar pMax
  let rung := finiteCutoffContinuumBornDysonCurrentRungVector
    v m probeEnergy broadening disorderStrength hbar pMax
  2 * q ^ 2 * pref⁻¹ * ((Matrix.planarRotationBlock rung).mulVec solved) 0 -
    (((2 * Real.pi : ℝ) : ℂ)) * q ^ 2 *
      (finiteBroadeningSameSideRadialEndpoint
          .retarded v m probeEnergy broadening disorderStrength hbar pMax +
        finiteBroadeningSameSideRadialEndpoint
          .advanced v m probeEnergy broadening disorderStrength hbar pMax)

/-- Fixed-disorder zero-broadening boundary of the canonical longitudinal Středa momentum integral. -/
def finiteCutoffContinuumBornDysonLongitudinalRetardedAdvancedDressedSurfaceMomentumIntegralZeroBroadeningBoundary
    (e v m probeEnergy disorderStrength hbar pMax : ℝ) : ℂ :=
  let q : ℂ := (((-e : ℝ) : ℂ)) * (((v : ℝ) : ℂ))
  let pref : ℂ :=
    (weightedMomentumMeasurePrefactor disorderStrength hbar : ℂ)
  let solved := finiteCutoffContinuumBornDysonLadderSolvedVectorZeroBroadeningBoundary
    v m probeEnergy disorderStrength hbar pMax
  let rung := finiteCutoffContinuumBornDysonCurrentRungVectorZeroBroadeningBoundary
    v m probeEnergy disorderStrength hbar pMax
  2 * q ^ 2 * pref⁻¹ * ((Matrix.planarRotationBlock rung).mulVec solved) 0 -
    (((2 * Real.pi : ℝ) : ℂ)) * q ^ 2 *
      (zeroBroadeningSameSideRadialEndpoint
          .retarded v m probeEnergy disorderStrength hbar pMax +
        zeroBroadeningSameSideRadialEndpoint
          .advanced v m probeEnergy disorderStrength hbar pMax)

private theorem finiteCutoffContinuumBornDysonRetardedAdvancedDressedSurfaceMomentumIntegral_x_eq_endpointForm
    (e v m probeEnergy broadening disorderStrength hbar pMax : ℝ)
    (hpMax : 0 ≤ pMax) (hvelocity : v ≠ 0) (hhbar : hbar ≠ 0)
    (hbroadening : broadening ≠ 0) (hdisorder : 0 < disorderStrength) :
    finiteCutoffContinuumBornDysonRetardedAdvancedDressedSurfaceMomentumIntegral
        0 0 e v m probeEnergy broadening disorderStrength hbar pMax =
      finiteBroadeningLongitudinalMomentumEndpointForm
        e v m probeEnergy broadening disorderStrength hbar pMax := by
  let q : ℂ := (((-e : ℝ) : ℂ)) * (((v : ℝ) : ℂ))
  let pref : ℂ :=
    (weightedMomentumMeasurePrefactor disorderStrength hbar : ℂ)
  let solved := finiteCutoffContinuumBornDysonLadderSolvedVector
    v m probeEnergy broadening disorderStrength hbar pMax
  let radialRung : ℝ → (Fin 2 → ℂ) := fun p output =>
    finiteCutoffContinuumBornDysonRetardedAdvancedCurrentRungRadialIntegrand
      output 0 v m p probeEnergy broadening disorderStrength hbar pMax
  let same : SpectralSide → ℝ → ℂ := fun side p =>
    (p : ℂ) * (finiteCutoffContinuumBornDysonDenominator
      side v m p 0 probeEnergy broadening disorderStrength hbar pMax)⁻¹ ^ 2 *
      (finiteCutoffContinuumBornEffectiveEnergy
          side v m probeEnergy broadening disorderStrength hbar pMax ^ 2 -
        finiteCutoffContinuumBornEffectiveMass
          side v m probeEnergy broadening disorderStrength hbar pMax ^ 2)
  have hpref : pref ≠ 0 := by
    dsimp [pref, weightedMomentumMeasurePrefactor]
    exact_mod_cast mul_ne_zero (ne_of_gt hdisorder)
      (momentumMeasurePrefactor_pos hbar hhbar).ne'
  have hpointwise : ∀ p : ℝ,
      finiteCutoffContinuumBornDysonRetardedAdvancedDressedSurfaceRadialIntegrand
          0 0 e v m p probeEnergy broadening disorderStrength hbar pMax =
        2 * q ^ 2 * pref⁻¹ * ((Matrix.planarRotationBlock (radialRung p)).mulVec solved) 0 -
          (((2 * Real.pi : ℝ) : ℂ)) * q ^ 2 * (same .retarded p + same .advanced p) := by
    intro p
    rw [finiteCutoffContinuumBornDysonRetardedAdvancedDressedSurfaceRadialIntegrand_eq_radialCoefficient,
      finiteCutoffContinuumBornDysonRetardedAdvancedDressedSurfaceAngularTraceRadialCoefficient_x_eq_denominatorForm]
    simp only [Matrix.planarRotationBlock_mulVec_zero, finiteCutoffContinuumBornDysonRetardedAdvancedDressedSourceCurrentCoefficientVector,
      Matrix.transpose_apply, Matrix.planarRotationBlock_apply_zero_zero, Matrix.planarRotationBlock_apply_one_zero]
    dsimp [q, solved, radialRung, same]
    rw [finiteCutoffContinuumBornDysonRetardedAdvancedCurrentRungRadialIntegrand,
      finiteCutoffContinuumBornDysonRetardedAdvancedCurrentRungRadialIntegrand,
      finiteCutoffContinuumBornDysonRetardedAdvancedAngularCoefficient_eq_denominatorForm,
      finiteCutoffContinuumBornDysonRetardedAdvancedAngularCoefficient_eq_denominatorForm]
    simp only [finiteCutoffContinuumBornDysonRetardedAdvancedAngularNumerator,
      Matrix.planarRotationBlock_apply_zero_zero, Matrix.planarRotationBlock_apply_one_zero,
      InternalSpace.pauliSandwichInPlaneCoefficients]
    rw [finiteCutoffContinuumBornDysonRetardedAdvancedDenominatorProduct_eq_mul, mul_inv_rev]
    dsimp only [pref] at hpref ⊢
    set dRinv : ℂ :=
      (finiteCutoffContinuumBornDysonDenominator
        .retarded v m p 0 probeEnergy broadening disorderStrength hbar pMax)⁻¹
    set dAinv : ℂ :=
      (finiteCutoffContinuumBornDysonDenominator
        .advanced v m p 0 probeEnergy broadening disorderStrength hbar pMax)⁻¹
    field_simp [hpref]
    push_cast
    ring_nf
  have hRadialRung (output : Fin 2) :
      IntervalIntegrable (fun p => radialRung p output) volume 0 pMax :=
    (continuous_finiteBroadeningBornCurrentRungRadialIntegrand
      output 0 v m probeEnergy broadening disorderStrength hbar pMax
      hbroadening hdisorder.le hpMax).intervalIntegrable (μ := volume) 0 pMax
  obtain ⟨hActionInt, hActionEq⟩ := Matrix.planarRotationBlock_mulVec_intervalIntegrable_and_integral_eq (μ := volume)
    radialRung solved 0 pMax hRadialRung 0
  obtain ⟨hrr, hrrEq⟩ := finiteBroadeningSameSide_integrable_and_integral_eq_endpoint
    .retarded v m probeEnergy broadening disorderStrength hbar pMax
    hvelocity hbroadening hdisorder.le hpMax
  obtain ⟨haa, haaEq⟩ := finiteBroadeningSameSide_integrable_and_integral_eq_endpoint
    .advanced v m probeEnergy broadening disorderStrength hbar pMax
    hvelocity hbroadening hdisorder.le hpMax
  unfold finiteCutoffContinuumBornDysonRetardedAdvancedDressedSurfaceMomentumIntegral
  have hintegral :
      (∫ p in (0 : ℝ)..pMax,
        finiteCutoffContinuumBornDysonRetardedAdvancedDressedSurfaceRadialIntegrand
          0 0 e v m p probeEnergy broadening disorderStrength hbar pMax) =
      ∫ p in (0 : ℝ)..pMax,
        2 * q ^ 2 * pref⁻¹ * ((Matrix.planarRotationBlock (radialRung p)).mulVec solved) 0 -
          (((2 * Real.pi : ℝ) : ℂ)) * q ^ 2 * (same .retarded p + same .advanced p) := by
    apply intervalIntegral.integral_congr
    intro p _
    exact hpointwise p
  rw [hintegral, intervalIntegral.integral_sub (hActionInt.const_mul (2 * q ^ 2 * pref⁻¹))
    ((hrr.add haa).const_mul ((((2 * Real.pi : ℝ) : ℂ)) * q ^ 2)),
    intervalIntegral.integral_const_mul, hActionEq,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_add hrr haa]
  rw [hrrEq, haaEq]
  simp only [Matrix.planarRotationBlock_mulVec_zero, q, pref, solved, radialRung, finiteBroadeningLongitudinalMomentumEndpointForm,
      finiteCutoffContinuumBornDysonCurrentRungVector,
      finiteCutoffContinuumBornDysonRetardedAdvancedCurrentRungCoefficient]

/-- At fixed positive disorder and finite cutoff, the canonical longitudinal Středa momentum
integral converges directly to its zero-broadening boundary. -/
theorem tendsto_finiteCutoffContinuumBornDysonLongitudinalRetardedAdvancedDressedSurfaceMomentumIntegral_broadening_zero
    (e : ℝ) (regime : FixedCutoffMetallicBornRegime)
    (hrenorm : finiteCutoffContinuumBornBoundaryRealRenormalization
      regime.v regime.m regime.probeEnergy regime.disorderStrength regime.hbar regime.pMax < 1)
    (hdet : finiteCutoffContinuumBornDysonLadderDeterminantZeroBroadeningBoundary
      regime.v regime.m regime.probeEnergy regime.disorderStrength regime.hbar regime.pMax ≠ 0) :
    Tendsto
      (fun broadening : ℝ => finiteCutoffContinuumBornDysonRetardedAdvancedDressedSurfaceMomentumIntegral
        0 0 e regime.v regime.m regime.probeEnergy broadening regime.disorderStrength regime.hbar
        regime.pMax)
      (nhdsWithin 0 (Set.Ioi 0))
      (nhds (finiteCutoffContinuumBornDysonLongitudinalRetardedAdvancedDressedSurfaceMomentumIntegralZeroBroadeningBoundary
        e regime.v regime.m regime.probeEnergy regime.disorderStrength regime.hbar regime.pMax)) := by
  have hRung :=
    tendsto_finiteCutoffContinuumBornDysonCurrentRungVector_broadening_zero_of_boundary_realRenormalization_lt_one
      regime hrenorm
  have hSolved :=
    tendsto_finiteCutoffContinuumBornDysonLadderSolvedVector_broadening_zero_of_boundary_realRenormalization_lt_one
      regime hrenorm hdet
  rcases regime with ⟨v, m, probeEnergy, disorderStrength, hbar, pMax, hpMax, hvelocity, hhbar,
    hdisorder, hmetal, hcutoff⟩
  have hAction := Matrix.tendsto_planarRotationBlock_mulVec hRung hSolved
  have hden (side : SpectralSide) (p : ℝ) :=
    finiteCutoffContinuumBornDysonDenominatorZeroBroadeningBoundary_ne_zero
      side v m p probeEnergy disorderStrength hbar pMax
      hvelocity hhbar hdisorder hmetal hcutoff hrenorm
  have hRR := tendsto_finiteBroadeningSameSideRadialEndpoint_broadening_zero
    .retarded v m probeEnergy disorderStrength hbar pMax hvelocity hmetal hcutoff
    (hden .retarded 0) (hden .retarded pMax)
  have hAA := tendsto_finiteBroadeningSameSideRadialEndpoint_broadening_zero
    .advanced v m probeEnergy disorderStrength hbar pMax hvelocity hmetal hcutoff
    (hden .advanced 0) (hden .advanced pMax)
  have htotal :=
    ((tendsto_pi_nhds.mp hAction 0).const_mul
      (2 * ((((-e : ℝ) : ℂ)) * (((v : ℝ) : ℂ))) ^ 2 *
        (weightedMomentumMeasurePrefactor disorderStrength hbar : ℂ)⁻¹)).sub
    ((hRR.add hAA).const_mul
      ((((2 * Real.pi : ℝ) : ℂ)) * ((((-e : ℝ) : ℂ)) * (((v : ℝ) : ℂ))) ^ 2))
  apply Tendsto.congr' ?_ (by
    simpa [finiteBroadeningLongitudinalMomentumEndpointForm,
      finiteCutoffContinuumBornDysonLongitudinalRetardedAdvancedDressedSurfaceMomentumIntegralZeroBroadeningBoundary] using htotal)
  filter_upwards [self_mem_nhdsWithin] with broadening hbroadening
  simpa [finiteBroadeningLongitudinalMomentumEndpointForm,
    Matrix.planarRotationBlock_mulVec_zero] using
    (finiteCutoffContinuumBornDysonRetardedAdvancedDressedSurfaceMomentumIntegral_x_eq_endpointForm
      e v m probeEnergy broadening disorderStrength hbar pMax hpMax hvelocity hhbar
      (ne_of_gt hbroadening) hdisorder).symm
end

end QuantumTheory.Models.MassiveDirac
