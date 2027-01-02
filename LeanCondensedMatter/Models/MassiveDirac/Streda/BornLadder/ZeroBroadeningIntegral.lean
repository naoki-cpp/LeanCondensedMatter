import LeanCondensedMatter.Math.LinearAlgebra.Matrix.FinTwoCharpoly
import LeanCondensedMatter.Math.LinearAlgebra.Matrix.PauliHarmonics
import LeanCondensedMatter.Transport.Analysis.ContinuumMeasure
import LeanCondensedMatter.Models.MassiveDirac.Streda.BornLadder.LongitudinalSameSide
import LeanCondensedMatter.Models.MassiveDirac.Streda.BornLadder.RadialDenominator
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

set_option linter.style.header false

/-!
# Fixed-disorder Středa momentum integrals

The first row (xx, xy) uses one integrated RA rung and solved ladder vector.
Only xx retains the same-side RR/AA endpoints after angular reduction.
Conductivity normalization and the antisymmetric Hall projection follow downstream.
-/

namespace QuantumTheory.Models.MassiveDirac.FiniteCutoffBornDyson

noncomputable section

open Filter MeasureTheory QuantumTheory.Transport
open scoped Interval

/-- Nonzero disorder gives a nonzero weighted integration prefactor. -/
theorem weightedPrefactor_ne {W hbar : ℝ} [NeZero hbar] (hW : W ≠ 0) :
    (weightedMomentumMeasurePrefactor W hbar : ℂ) ≠ 0 := by
  unfold weightedMomentumMeasurePrefactor
  exact_mod_cast mul_ne_zero hW (momentumMeasurePrefactor_pos hbar).ne'

private def momentumEndpoint
    (e v m probeEnergy broadening disorderStrength hbar pMax : ℝ) [NeZero hbar]
    (hW : disorderStrength ≠ 0) : ℂ × ℂ :=
  let q : ℂ := (((-e : ℝ) : ℂ)) * (((v : ℝ) : ℂ))
  let pref : ℂ :=
    (weightedMomentumMeasurePrefactor disorderStrength hbar : ℂ)
  have _hpref : pref ≠ 0 := weightedPrefactor_ne hW
  let solved := finiteCutoffContinuumBornDysonLadderSolvedVector
    v m probeEnergy broadening disorderStrength hbar pMax
  let rung := finiteCutoffContinuumBornDysonCurrentRungVector
    v m probeEnergy broadening disorderStrength hbar pMax
  let xx := 2 * q ^ 2 * pref⁻¹ * ((Matrix.planarRotationBlock rung).mulVec solved) 0 -
    (((2 * Real.pi : ℝ) : ℂ)) * q ^ 2 *
      (sameSideEndpoint
          .retarded v m probeEnergy broadening disorderStrength hbar pMax +
        sameSideEndpoint
          .advanced v m probeEnergy broadening disorderStrength hbar pMax)
  let xy := (-2 : ℂ) * q ^ 2 * pref⁻¹ * ((Matrix.planarRotationBlock rung).mulVec solved) 1
  (xx, xy)

/-- Ordered (xx, xy) momentum integrals on the zero-width boundary at fixed nonzero disorder. -/
def momentumBoundary
    (e v m probeEnergy disorderStrength hbar pMax : ℝ) [NeZero hbar]
    (hW : disorderStrength ≠ 0) : ℂ × ℂ :=
  let q : ℂ := (((-e : ℝ) : ℂ)) * (((v : ℝ) : ℂ))
  let pref : ℂ :=
    (weightedMomentumMeasurePrefactor disorderStrength hbar : ℂ)
  have _hpref : pref ≠ 0 := weightedPrefactor_ne hW
  let solved := finiteCutoffContinuumBornDysonLadderSolvedVectorZeroBroadeningBoundary
    v m probeEnergy disorderStrength hbar pMax
  let rung := finiteCutoffContinuumBornDysonCurrentRungVectorZeroBroadeningBoundary
    v m probeEnergy disorderStrength hbar pMax
  let xx := 2 * q ^ 2 * pref⁻¹ * ((Matrix.planarRotationBlock rung).mulVec solved) 0 -
    (((2 * Real.pi : ℝ) : ℂ)) * q ^ 2 *
      (sameSideBoundary
          .retarded v m probeEnergy disorderStrength hbar pMax +
        sameSideBoundary
          .advanced v m probeEnergy disorderStrength hbar pMax)
  let xy := (-2 : ℂ) * q ^ 2 * pref⁻¹ * ((Matrix.planarRotationBlock rung).mulVec solved) 1
  (xx, xy)

set_option maxHeartbeats 600000 in
-- The two radial identities use separate denominator normalizations and ring reductions.
private theorem momentumIntegral_eq_endpoint
    (e v m probeEnergy broadening disorderStrength hbar pMax : ℝ) [NeZero hbar]
    (hpMax : 0 ≤ pMax)
    (hbroadening : broadening ≠ 0) (hdisorder : 0 < disorderStrength) :
    (momentumIntegral 0 0 e v m probeEnergy broadening disorderStrength hbar pMax hbroadening hdisorder.le hpMax,
     momentumIntegral 0 1 e v m probeEnergy broadening disorderStrength hbar pMax hbroadening hdisorder.le hpMax) =
      momentumEndpoint e v m probeEnergy broadening disorderStrength hbar pMax hdisorder.ne' := by
  let q : ℂ := (((-e : ℝ) : ℂ)) * (((v : ℝ) : ℂ))
  let pref : ℂ :=
    (weightedMomentumMeasurePrefactor disorderStrength hbar : ℂ)
  let solved := finiteCutoffContinuumBornDysonLadderSolvedVector
    v m probeEnergy broadening disorderStrength hbar pMax
  let radialRung : ℝ → (Fin 2 → ℂ) := fun p output =>
    finiteCutoffContinuumBornDysonRetardedAdvancedCurrentRungRadialIntegrand
      output 0 v m p probeEnergy broadening disorderStrength hbar pMax
  have _hden (side : SpectralSide) (p : ℝ) : finiteCutoffContinuumBornDysonDenominator
      side v m p 0 probeEnergy broadening disorderStrength hbar pMax ≠ 0 :=
    finiteCutoffContinuumBornDysonDenominator_ne_zero
      side v m p 0 probeEnergy broadening disorderStrength hbar pMax hbroadening hdisorder.le hpMax
  let same : SpectralSide → ℝ → ℂ := fun side p =>
    (p : ℂ) * (finiteCutoffContinuumBornDysonDenominator
      side v m p 0 probeEnergy broadening disorderStrength hbar pMax)⁻¹ ^ 2 *
      (finiteCutoffContinuumBornEffectiveEnergy
          side v m probeEnergy broadening disorderStrength hbar pMax ^ 2 -
        finiteCutoffContinuumBornEffectiveMass
          side v m probeEnergy broadening disorderStrength hbar pMax ^ 2)
  have hpref : pref ≠ 0 := weightedPrefactor_ne hdisorder.ne'
  have hRadialRung (output : Fin 2) :
      IntervalIntegrable (fun p => radialRung p output) volume 0 pMax :=
    (continuous_finiteBroadeningBornCurrentRungRadialIntegrand
      output 0 v m probeEnergy broadening disorderStrength hbar pMax
      hbroadening hdisorder.le hpMax).intervalIntegrable (μ := volume) 0 pMax
  have hdenp (p : ℝ) : finiteCutoffContinuumBornDysonRetardedAdvancedDenominatorProduct
      v m p probeEnergy broadening disorderStrength hbar pMax ≠ 0 :=
    finiteCutoffContinuumBornDysonRetardedAdvancedDenominatorProduct_ne_zero
      v m p probeEnergy broadening disorderStrength hbar pMax hbroadening hdisorder.le hpMax
  have hreg (i : Fin 2) :=
    finiteCutoffContinuumBornDysonRetardedAdvancedCurrentRungCoefficient_eq_integral
      i 0 v m probeEnergy broadening disorderStrength hbar pMax hbroadening hdisorder.le hpMax
  apply Prod.ext
  · change momentumIntegral 0 0 e v m probeEnergy broadening disorderStrength hbar pMax hbroadening hdisorder.le hpMax = _
    have hpointwise : ∀ p : ℝ,
        radialIntegrand 0 0 e v m p probeEnergy broadening disorderStrength hbar pMax =
          2 * q ^ 2 * pref⁻¹ * ((Matrix.planarRotationBlock (radialRung p)).mulVec solved) 0 -
            (((2 * Real.pi : ℝ) : ℂ)) * q ^ 2 * (same .retarded p + same .advanced p) := by
      intro p
      rw [radialIntegrand, angularTraceIntegral_eq_radialCoefficient,
        radialCoefficient_xx_eq_denominatorForm e v m p probeEnergy broadening disorderStrength hbar pMax (hdenp p)]
      simp only [Matrix.planarRotationBlock_mulVec_zero, finiteCutoffContinuumBornDysonRetardedAdvancedDressedSourceCurrentCoefficientVector,
        Matrix.transpose_apply, Matrix.planarRotationBlock_apply_zero_zero, Matrix.planarRotationBlock_apply_one_zero]
      dsimp [q, solved, radialRung, same]
      rw [finiteCutoffContinuumBornDysonRetardedAdvancedCurrentRungRadialIntegrand,
        finiteCutoffContinuumBornDysonRetardedAdvancedCurrentRungRadialIntegrand,
        finiteCutoffContinuumBornDysonRetardedAdvancedAngularCoefficient_eq_denominatorForm
          0 0 v m p probeEnergy broadening disorderStrength hbar pMax (hdenp p),
        finiteCutoffContinuumBornDysonRetardedAdvancedAngularCoefficient_eq_denominatorForm
          1 0 v m p probeEnergy broadening disorderStrength hbar pMax (hdenp p)]
      simp only [finiteCutoffContinuumBornDysonRetardedAdvancedAngularNumerator,
        Matrix.planarRotationBlock_apply_zero_zero, Matrix.planarRotationBlock_apply_one_zero,
        InternalSpace.pauliSandwichInPlaneCoefficients]
      rw [finiteCutoffContinuumBornDysonRetardedAdvancedDenominatorProduct, mul_inv_rev]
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
    have hActionInt := ((hRadialRung 0).mul_const (solved 0)).sub
      ((hRadialRung 1).mul_const (solved 1))
    obtain ⟨hrr, hrrEq⟩ := sameSide_integrable_and_integral_eq_endpoint
      .retarded v m probeEnergy broadening disorderStrength hbar pMax
      hbroadening hdisorder.le hpMax
    obtain ⟨haa, haaEq⟩ := sameSide_integrable_and_integral_eq_endpoint
      .advanced v m probeEnergy broadening disorderStrength hbar pMax
      hbroadening hdisorder.le hpMax
    unfold momentumIntegral
    simp_rw [hpointwise, Matrix.planarRotationBlock_mulVec_zero]
    rw [intervalIntegral.integral_sub (hActionInt.const_mul (2 * q ^ 2 * pref⁻¹))
      ((hrr.add haa).const_mul ((((2 * Real.pi : ℝ) : ℂ)) * q ^ 2)),
      intervalIntegral.integral_const_mul,
      intervalIntegral.integral_sub ((hRadialRung 0).mul_const (solved 0))
        ((hRadialRung 1).mul_const (solved 1)),
      intervalIntegral.integral_mul_const, intervalIntegral.integral_mul_const,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_add hrr haa]
    rw [hrrEq, haaEq]
    simp only [Matrix.planarRotationBlock_mulVec_zero, q, pref, solved, radialRung, momentumEndpoint,
        finiteCutoffContinuumBornDysonCurrentRungVector,
        hreg]
  · change momentumIntegral 0 1 e v m probeEnergy broadening disorderStrength hbar pMax hbroadening hdisorder.le hpMax = _
    have hpointwise : ∀ p : ℝ,
        radialIntegrand 0 1 e v m p probeEnergy broadening disorderStrength hbar pMax =
          (-2 : ℂ) * q ^ 2 * pref⁻¹ * ((Matrix.planarRotationBlock (radialRung p)).mulVec solved) 1 := by
      intro p
      rw [radialIntegrand_xy_eq_denominatorForm e v m p probeEnergy broadening disorderStrength hbar pMax (hdenp p)]
      simp only [Matrix.planarRotationBlock_mulVec_one]
      dsimp [q, pref, solved, radialRung]
      rw [finiteCutoffContinuumBornDysonRetardedAdvancedCurrentRungRadialIntegrand,
        finiteCutoffContinuumBornDysonRetardedAdvancedCurrentRungRadialIntegrand,
        finiteCutoffContinuumBornDysonRetardedAdvancedAngularCoefficient_eq_denominatorForm
          0 0 v m p probeEnergy broadening disorderStrength hbar pMax (hdenp p),
        finiteCutoffContinuumBornDysonRetardedAdvancedAngularCoefficient_eq_denominatorForm
          1 0 v m p probeEnergy broadening disorderStrength hbar pMax (hdenp p)]
      unfold hallRadialNumerator
      dsimp only
      simp only [finiteCutoffContinuumBornDysonRetardedAdvancedDressedSourceCurrentCoefficientVector,
        Matrix.transpose_apply, Matrix.planarRotationBlock_apply_zero_zero, Matrix.planarRotationBlock_apply_one_zero]
      dsimp only [pref] at hpref ⊢
      field_simp [hpref, hdenp p]
      push_cast
      ring_nf
    unfold momentumIntegral
    simp_rw [hpointwise, Matrix.planarRotationBlock_mulVec_one]
    rw [intervalIntegral.integral_const_mul,
      intervalIntegral.integral_add ((hRadialRung 1).mul_const (solved 0))
        ((hRadialRung 0).mul_const (solved 1)),
      intervalIntegral.integral_mul_const, intervalIntegral.integral_mul_const]
    simp only [Matrix.planarRotationBlock_mulVec_one, q, pref, solved, radialRung, momentumEndpoint,
      finiteCutoffContinuumBornDysonCurrentRungVector,
      hreg]

/-- At fixed cutoff and positive disorder the ordered xx and xy integrals converge together. -/
theorem tendsto_momentumIntegral
    (e : ℝ) (regime : FixedCutoffMetallicBornRegime)
    (hrenorm : finiteCutoffContinuumBornBoundaryRealRenormalization
      regime.v regime.m regime.probeEnergy regime.disorderStrength regime.hbar regime.pMax < 1)
    (hdet : finiteCutoffContinuumBornDysonLadderDeterminantZeroBroadeningBoundary
      regime.v regime.m regime.probeEnergy regime.disorderStrength regime.hbar regime.pMax ≠ 0) :
    Tendsto (fun η : Set.Ioi (0 : ℝ) =>
      (momentumIntegral 0 0 e regime.v regime.m regime.probeEnergy η.1 regime.disorderStrength
        regime.hbar regime.pMax (show 0 < η.1 from η.2).ne' regime.disorder_pos.le regime.pMax.property,
       momentumIntegral 0 1 e regime.v regime.m regime.probeEnergy η.1 regime.disorderStrength
        regime.hbar regime.pMax (show 0 < η.1 from η.2).ne' regime.disorder_pos.le regime.pMax.property))
      atBot
      (nhds (momentumBoundary e regime.v regime.m regime.probeEnergy regime.disorderStrength
        regime.hbar regime.pMax regime.disorder_pos.ne')) := by
  have hRung :=
    tendsto_finiteCutoffContinuumBornDysonCurrentRungVector_broadening_zero_of_boundary_realRenormalization_lt_one
      regime hrenorm
  have hSolved :=
    tendsto_finiteCutoffContinuumBornDysonLadderSolvedVector_broadening_zero_of_boundary_realRenormalization_lt_one
      regime hrenorm hdet
  have hAction := Matrix.tendsto_planarRotationBlock_mulVec hRung hSolved
  have hden (side : SpectralSide) (p : ℝ) :=
    finiteCutoffContinuumBornDysonDenominatorZeroBroadeningBoundary_ne_zero
      side regime.v regime.m p regime.probeEnergy regime.disorderStrength regime.hbar regime.pMax
      regime.disorder_pos.ne' regime.metallic regime.cutoff_shell hrenorm
  have same (side : SpectralSide) := tendsto_sameSideEndpoint
    side regime.v regime.m regime.probeEnergy regime.disorderStrength regime.hbar regime.pMax
    regime.metallic regime.cutoff_shell
    (hden side regime.pMax)
  let q : ℂ := ((-e : ℝ) : ℂ) * (regime.v : ℂ)
  let pref : ℂ := weightedMomentumMeasurePrefactor regime.disorderStrength regime.hbar
  have _hpref : pref ≠ 0 := weightedPrefactor_ne regime.disorder_pos.ne'
  have hxx := ((tendsto_pi_nhds.mp hAction 0).const_mul (2 * q ^ 2 * pref⁻¹)).sub
    (((same .retarded).add (same .advanced)).const_mul (((2 * Real.pi : ℝ) : ℂ) * q ^ 2))
  have hxy := (tendsto_pi_nhds.mp hAction 1).const_mul ((-2 : ℂ) * q ^ 2 * pref⁻¹)
  apply Tendsto.congr' ?_ ((tendsto_comp_coe_Ioi_atBot (a := (0 : ℝ))).mpr (hxx.prodMk_nhds hxy))
  refine Eventually.of_forall fun η => ?_
  have hη : 0 < η.1 := η.2
  exact (momentumIntegral_eq_endpoint e regime.v regime.m regime.probeEnergy η regime.disorderStrength regime.hbar regime.pMax
    regime.pMax.property (ne_of_gt hη) regime.disorder_pos).symm

end

end QuantumTheory.Models.MassiveDirac.FiniteCutoffBornDyson
