import LeanCondensedMatter.Math.LinearAlgebra.Matrix.FinTwoCharpoly
import LeanCondensedMatter.Math.LinearAlgebra.Matrix.PauliHarmonics
import LeanCondensedMatter.Transport.Analysis.ContinuumMeasure
import LeanCondensedMatter.Models.MassiveDirac.Disorder.Propagator.BornDyson.RegulatorBoundary
import LeanCondensedMatter.Models.MassiveDirac.Disorder.Vertex.BornDyson.CurrentVertex
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

set_option linter.style.header false

/-!
# External-regulator boundary of the Born-Dyson current rung

This module propagates the fixed-cutoff, fixed-disorder positive-broadening boundary through every
entry of the retarded-advanced in-plane current-rung matrix at fixed radial momentum. The boundary
RA denominator is assumed nonzero exactly where its inverse is consumed. Coordinate-specific
consumers specialize the direction indices, with `(i,j)` ordered as `(output,input/source)`.

No radial-integral limit, solved-ladder limit, disorder-strength limit, ultraviolet removal, Hall
projection, or mechanism label is introduced here. The repository orientation remains `Gᴿ Γ Gᴬ`.
-/

namespace QuantumTheory.Models.MassiveDirac

noncomputable section

open Filter
open QuantumTheory.Transport

/-- Zero-broadening boundary of output/input entry `(i,j)` of the RA angular numerator matrix. -/
def finiteCutoffContinuumBornDysonRetardedAdvancedAngularNumeratorZeroBroadeningBoundary
    (i j : Fin 2)
    (v m probeEnergy disorderStrength hbar pMax : ℝ) [NeZero hbar] : ℂ :=
  Matrix.planarRotationBlock (InternalSpace.pauliSandwichInPlaneCoefficients
    (finiteCutoffContinuumBornEffectiveEnergyZeroBroadeningBoundary
      .retarded v m probeEnergy disorderStrength hbar pMax)
    (finiteCutoffContinuumBornEffectiveEnergyZeroBroadeningBoundary
      .advanced v m probeEnergy disorderStrength hbar pMax)
    (finiteCutoffContinuumBornEffectiveMassZeroBroadeningBoundary
      .retarded v m probeEnergy disorderStrength hbar pMax)
    (finiteCutoffContinuumBornEffectiveMassZeroBroadeningBoundary
      .advanced v m probeEnergy disorderStrength hbar pMax)) i j

/-- The boundary yx numerator is twice the imaginary part of the retarded
energy times the conjugate mass, before attaching the radial denominator. -/
theorem angularNumeratorBoundary_yx_eq_im (v m E W hbar P : ℝ) [NeZero hbar] :
    finiteCutoffContinuumBornDysonRetardedAdvancedAngularNumeratorZeroBroadeningBoundary
        1 0 v m E W hbar P =
      ((2 * (finiteCutoffContinuumBornEffectiveEnergyZeroBroadeningBoundary .retarded v m E W hbar P *
        star (finiteCutoffContinuumBornEffectiveMassZeroBroadeningBoundary
          .retarded v m E W hbar P)).im : ℝ) : ℂ) := by
  have h := congrFun (InternalSpace.pauliSandwichInPlane_conj
    (finiteCutoffContinuumBornEffectiveEnergyZeroBroadeningBoundary .retarded v m E W hbar P)
    (finiteCutoffContinuumBornEffectiveMassZeroBroadeningBoundary .retarded v m E W hbar P)) 1
  rw [star_finiteCutoffContinuumBornEffectiveEnergyZeroBroadeningBoundary,
    star_finiteCutoffContinuumBornEffectiveMassZeroBroadeningBoundary] at h
  rw [star_finiteCutoffContinuumBornEffectiveMassZeroBroadeningBoundary]
  exact h

/-- The zero-broadening transverse yx angular numerator is exactly linear in the disorder
strength. This is a fixed-disorder boundary identity, not a weak-disorder limit. -/
theorem finiteCutoffContinuumBornDysonRetardedAdvancedAngularNumeratorZeroBroadeningBoundary_yx_eq_disorder_mul
    (v m probeEnergy disorderStrength hbar pMax : ℝ) [NeZero hbar]
    (hvelocity : v ≠ 0) (hmetal : |m| < probeEnergy)
    (hcutoff : probeEnergy ^ 2 - m ^ 2 < v ^ 2 * pMax ^ 2) :
    finiteCutoffContinuumBornDysonRetardedAdvancedAngularNumeratorZeroBroadeningBoundary
        1 0 v m probeEnergy disorderStrength hbar pMax =
      (disorderStrength : ℂ) *
        (((2 * Real.pi * fullAngleMomentumMeasurePrefactor hbar * probeEnergy * m /
          v ^ 2 : ℝ) : ℂ)) := by
  let a : ℂ := ((disorderStrength * fullAngleMomentumMeasurePrefactor hbar : ℝ) : ℂ)
  let jR := finiteCutoffContinuumBornDenominatorIntegralBoundaryValue
    .retarded v m probeEnergy pMax
  let jA := finiteCutoffContinuumBornDenominatorIntegralBoundaryValue
    .advanced v m probeEnergy pMax
  have hj : jR - jA = -Complex.I * (((Real.pi / v ^ 2 : ℝ) : ℂ)) := by
    simpa [jR, jA] using
      finiteCutoffContinuumBornDenominatorIntegralBoundaryValue_retarded_sub_advanced
        v m probeEnergy pMax hvelocity hmetal hcutoff
  unfold finiteCutoffContinuumBornDysonRetardedAdvancedAngularNumeratorZeroBroadeningBoundary
  simp only [Matrix.planarRotationBlock_apply_one_zero, InternalSpace.pauliSandwichInPlaneCoefficients]
  unfold finiteCutoffContinuumBornEffectiveEnergyZeroBroadeningBoundary
    finiteCutoffContinuumBornEffectiveMassZeroBroadeningBoundary
  change Complex.I *
      (((probeEnergy : ℂ) - a * ((probeEnergy : ℂ) * jA)) *
          ((m : ℂ) + a * ((m : ℂ) * jR)) -
        ((probeEnergy : ℂ) - a * ((probeEnergy : ℂ) * jR)) *
          ((m : ℂ) + a * ((m : ℂ) * jA))) = _
  rw [show Complex.I *
      (((probeEnergy : ℂ) - a * ((probeEnergy : ℂ) * jA)) *
          ((m : ℂ) + a * ((m : ℂ) * jR)) -
        ((probeEnergy : ℂ) - a * ((probeEnergy : ℂ) * jR)) *
          ((m : ℂ) + a * ((m : ℂ) * jA))) =
      2 * Complex.I * a * (probeEnergy : ℂ) * (m : ℂ) * (jR - jA) by ring]
  rw [hj]
  have hI : Complex.I ^ 2 = (-1 : ℂ) := by
    rw [pow_two, Complex.I_mul_I]
  dsimp [a]
  push_cast
  field_simp [hvelocity]
  rw [hI]
  ring

/-- Every RA angular numerator entry converges at fixed disorder strength. -/
theorem tendsto_finiteCutoffContinuumBornDysonRetardedAdvancedAngularNumerator_broadening_zero
    (i j : Fin 2)
    (v m probeEnergy disorderStrength hbar pMax : ℝ) [NeZero hbar]
    (hvelocity : v ≠ 0) (hmetal : |m| < probeEnergy)
    (hcutoff : probeEnergy ^ 2 - m ^ 2 < v ^ 2 * pMax ^ 2) :
    Tendsto
      (fun broadening : ℝ =>
        finiteCutoffContinuumBornDysonRetardedAdvancedAngularNumerator
          i j v m probeEnergy broadening disorderStrength hbar pMax)
      (nhdsWithin 0 (Set.Ioi 0))
      (nhds
        (finiteCutoffContinuumBornDysonRetardedAdvancedAngularNumeratorZeroBroadeningBoundary
          i j v m probeEnergy disorderStrength hbar pMax)) := by
  have hER := tendsto_finiteCutoffContinuumBornEffectiveEnergy_broadening_zero
    .retarded v m probeEnergy disorderStrength hbar pMax hvelocity hmetal hcutoff
  have hEA := tendsto_finiteCutoffContinuumBornEffectiveEnergy_broadening_zero
    .advanced v m probeEnergy disorderStrength hbar pMax hvelocity hmetal hcutoff
  have hMR := tendsto_finiteCutoffContinuumBornEffectiveMass_broadening_zero
    .retarded v m probeEnergy disorderStrength hbar pMax hvelocity hmetal hcutoff
  have hMA := tendsto_finiteCutoffContinuumBornEffectiveMass_broadening_zero
    .advanced v m probeEnergy disorderStrength hbar pMax hvelocity hmetal hcutoff
  have hX := (hER.mul hEA).sub (hMR.mul hMA)
  have hY := ((hEA.mul hMR).sub (hER.mul hMA)).const_mul Complex.I
  fin_cases i <;> fin_cases j
  · simpa [finiteCutoffContinuumBornDysonRetardedAdvancedAngularNumerator,
      finiteCutoffContinuumBornDysonRetardedAdvancedAngularNumeratorZeroBroadeningBoundary,
      Matrix.planarRotationBlock, InternalSpace.pauliSandwichInPlaneCoefficients] using hX
  · simpa [finiteCutoffContinuumBornDysonRetardedAdvancedAngularNumerator,
      finiteCutoffContinuumBornDysonRetardedAdvancedAngularNumeratorZeroBroadeningBoundary,
      Matrix.planarRotationBlock, InternalSpace.pauliSandwichInPlaneCoefficients] using hY.neg
  · simpa [finiteCutoffContinuumBornDysonRetardedAdvancedAngularNumerator,
      finiteCutoffContinuumBornDysonRetardedAdvancedAngularNumeratorZeroBroadeningBoundary,
      Matrix.planarRotationBlock, InternalSpace.pauliSandwichInPlaneCoefficients] using hY
  · simpa [finiteCutoffContinuumBornDysonRetardedAdvancedAngularNumerator,
      finiteCutoffContinuumBornDysonRetardedAdvancedAngularNumeratorZeroBroadeningBoundary,
      Matrix.planarRotationBlock, InternalSpace.pauliSandwichInPlaneCoefficients] using hX

/-- Fixed-`p` zero-broadening boundary of normalized output/input current-rung entry `(i,j)`.
Extend by zero at poles. Only regular radii enter the boundary limit. -/
def finiteCutoffContinuumBornDysonRetardedAdvancedCurrentRungRadialIntegrandZeroBroadeningBoundary
    (i j : Fin 2)
    (v m p probeEnergy disorderStrength hbar pMax : ℝ) [NeZero hbar] : ℂ :=
  if finiteCutoffContinuumBornDysonRetardedAdvancedDenominatorProductZeroBroadeningBoundary
      v m p probeEnergy disorderStrength hbar pMax ≠ 0 then
    (weightedMomentumMeasurePrefactor disorderStrength hbar : ℂ) * (p : ℂ) *
      ((((2 * Real.pi : ℝ) : ℂ)) *
        (finiteCutoffContinuumBornDysonRetardedAdvancedDenominatorProductZeroBroadeningBoundary
          v m p probeEnergy disorderStrength hbar pMax)⁻¹ *
        finiteCutoffContinuumBornDysonRetardedAdvancedAngularNumeratorZeroBroadeningBoundary
          i j v m probeEnergy disorderStrength hbar pMax)
  else 0

/-- Every normalized radial current-rung entry has the corresponding fixed-`p` positive-broadening
boundary. -/
theorem tendsto_finiteCutoffContinuumBornDysonRetardedAdvancedCurrentRungRadialIntegrand_broadening_zero
    (i j : Fin 2)
    (v m p probeEnergy disorderStrength hbar pMax : ℝ) [NeZero hbar]
    (hvelocity : v ≠ 0) (hmetal : |m| < probeEnergy)
    (hcutoff : probeEnergy ^ 2 - m ^ 2 < v ^ 2 * pMax ^ 2)
    (hden : finiteCutoffContinuumBornDysonRetardedAdvancedDenominatorProductZeroBroadeningBoundary
      v m p probeEnergy disorderStrength hbar pMax ≠ 0) :
    Tendsto
      (fun broadening : ℝ =>
        finiteCutoffContinuumBornDysonRetardedAdvancedCurrentRungRadialIntegrand
          i j v m p probeEnergy broadening disorderStrength hbar pMax)
      (nhdsWithin 0 (Set.Ioi 0))
      (nhds
        (finiteCutoffContinuumBornDysonRetardedAdvancedCurrentRungRadialIntegrandZeroBroadeningBoundary
          i j v m p probeEnergy disorderStrength hbar pMax)) := by
  have hdenLimit :=
    tendsto_finiteCutoffContinuumBornDysonRetardedAdvancedDenominatorProduct_broadening_zero
      v m p probeEnergy disorderStrength hbar pMax hvelocity hmetal hcutoff
  have hnum :=
    tendsto_finiteCutoffContinuumBornDysonRetardedAdvancedAngularNumerator_broadening_zero
      i j v m probeEnergy disorderStrength hbar pMax hvelocity hmetal hcutoff
  have hevent := hdenLimit.eventually_ne hden
  have hclosed :=
    ((hdenLimit.inv₀ hden).const_mul (((2 * Real.pi : ℝ) : ℂ))).mul hnum
  have hcoefficient :
      Tendsto
        (fun broadening : ℝ =>
          finiteCutoffContinuumBornDysonRetardedAdvancedAngularCoefficient
            i j v m p probeEnergy broadening disorderStrength hbar pMax)
        (nhdsWithin 0 (Set.Ioi 0))
        (nhds
          ((((2 * Real.pi : ℝ) : ℂ)) *
            (finiteCutoffContinuumBornDysonRetardedAdvancedDenominatorProductZeroBroadeningBoundary
              v m p probeEnergy disorderStrength hbar pMax)⁻¹ *
            finiteCutoffContinuumBornDysonRetardedAdvancedAngularNumeratorZeroBroadeningBoundary
              i j v m probeEnergy disorderStrength hbar pMax)) := by
    apply Tendsto.congr' ?_ hclosed
    filter_upwards [hevent] with broadening hne
    rw [finiteCutoffContinuumBornDysonRetardedAdvancedAngularCoefficient_eq_denominatorForm
      i j v m p probeEnergy broadening disorderStrength hbar pMax hne]
  simpa [finiteCutoffContinuumBornDysonRetardedAdvancedCurrentRungRadialIntegrand,
    finiteCutoffContinuumBornDysonRetardedAdvancedCurrentRungRadialIntegrandZeroBroadeningBoundary,
    hden] using
    hcoefficient.const_mul
      ((weightedMomentumMeasurePrefactor disorderStrength hbar : ℂ) * (p : ℂ))

end

end QuantumTheory.Models.MassiveDirac
