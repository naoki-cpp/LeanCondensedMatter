import LeanCondensedMatter.Math.LinearAlgebra.Matrix.FinTwoCharpoly
import LeanCondensedMatter.Math.LinearAlgebra.Matrix.PauliHarmonics
import LeanCondensedMatter.Math.Analysis.Fourier.PauliHarmonics
import LeanCondensedMatter.Models.MassiveDirac.Streda.BornLadder.Radial
import LeanCondensedMatter.Models.MassiveDirac.Disorder.Vertex.BornDyson.DressedCurrent
import Mathlib.Tactic.Ring

set_option linter.style.header false

/-!
# Denominator forms of finite-broadening dressed Středa surfaces

This module specializes the pair-indexed finite-`η` massive-Dirac Středa radial coefficient to the
measured-`x` row and explicit Born-Dyson denominator forms. Ordered `xx` retains the bare RR/AA
same-side remainder. Ordered `xy` uses the shared retarded-advanced denominator product after its
same-side contribution vanishes.

The algebraic radial coefficient and Středa values are total and carry no ladder-regularity proof.
Regularity remains a separate condition for interpreting the solved vector as the physical ladder
fixed point. No disorder, external-broadening, or ultraviolet limit is taken.
-/

namespace QuantumTheory.Models.MassiveDirac.FiniteCutoffBornDyson

noncomputable section

open QuantumTheory.Transport

/-- The ordered `xx` finite-`η` dressed Středa angular coefficient in explicit denominator form. The
first term is the dressed RA contribution; the second retains the bare RR/AA same-side remainder
with the retarded and advanced denominators kept separate. -/
theorem radialCoefficient_xx_eq_denominatorForm
    (e v m p probeEnergy broadening disorderStrength hbar pMax : ℝ) [NeZero hbar]
    (hden : finiteCutoffContinuumBornDysonRetardedAdvancedDenominatorProduct
      v m p probeEnergy broadening disorderStrength hbar pMax ≠ 0) :
    radialCoefficient 0 0 e v m p probeEnergy broadening disorderStrength hbar pMax =
      let q : ℂ := ((-e : ℝ) : ℂ) * (v : ℂ);
      let solved :=
        finiteCutoffContinuumBornDysonRetardedAdvancedDressedSourceCurrentCoefficientVector
          0 v m probeEnergy broadening disorderStrength hbar pMax;
      let energy (s : SpectralSide) := finiteCutoffContinuumBornEffectiveEnergy
        s v m probeEnergy broadening disorderStrength hbar pMax;
      let mass (s : SpectralSide) := finiteCutoffContinuumBornEffectiveMass
        s v m probeEnergy broadening disorderStrength hbar pMax;
      let den (s : SpectralSide) := finiteCutoffContinuumBornDysonDenominator
        s v m p 0 probeEnergy broadening disorderStrength hbar pMax;
      let _hregular (s : SpectralSide) : den s ≠ 0 := by
        rw [finiteCutoffContinuumBornDysonRetardedAdvancedDenominatorProduct_eq_mul] at hden
        cases s
        · exact left_ne_zero_of_mul hden
        · exact right_ne_zero_of_mul hden
      let same (s : SpectralSide) := (den s)⁻¹ ^ 2 * (energy s ^ 2 - mass s ^ 2);
      let R := SpectralSide.retarded;
      let A := SpectralSide.advanced;
      ((4 * Real.pi : ℝ) : ℂ) * q ^ 2 *
        ((den R)⁻¹ * (den A)⁻¹ *
            ((energy R * energy A - mass R * mass A) * solved 0 -
              Complex.I * (energy A * mass R - energy R * mass A) * solved 1) -
          (1 / 2 : ℂ) * (same R + same A)) := by
  rw [finiteCutoffContinuumBornDysonRetardedAdvancedDenominatorProduct_eq_mul] at hden
  have hretarded := left_ne_zero_of_mul hden
  have hadvanced := right_ne_zero_of_mul hden
  unfold radialCoefficient
  dsimp only
  simp only [Matrix.planarRotationBlock_mulVec_zero, Matrix.transpose_apply,
    Matrix.planarRotationBlock_apply_zero_zero, Matrix.planarRotationBlock_apply_one_zero,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  unfold InternalSpace.integratedPauliSandwichCoefficients InternalSpace.pauliSandwichInPlaneCoefficients
    finiteCutoffContinuumBornDysonScalarCoefficient
    finiteCutoffContinuumBornDysonPauliCoefficient InternalSpace.pauliAxisComponent
  simp only [diracGreenReciprocal_of_ne_zero hretarded, diracGreenReciprocal_of_ne_zero hadvanced,
    Matrix.cons_val_zero, Matrix.cons_val_one, mul_zero, mul_one, sub_zero]
  push_cast
  ring

/-- Numerator multiplying the common finite-`η` RA Born-Dyson denominator in the ordered `xy`
surface trace. -/
def hallRadialNumerator
    (v m probeEnergy broadening disorderStrength hbar pMax : ℝ) [NeZero hbar] : ℂ :=
  let solved :=
    finiteCutoffContinuumBornDysonRetardedAdvancedDressedSourceCurrentCoefficientVector
      0 v m probeEnergy broadening disorderStrength hbar pMax
  finiteCutoffContinuumBornDysonRetardedAdvancedAngularNumerator
      0 0 v m probeEnergy broadening disorderStrength hbar pMax * solved 1 +
    finiteCutoffContinuumBornDysonRetardedAdvancedAngularNumerator
      1 0 v m probeEnergy broadening disorderStrength hbar pMax * solved 0

/-- The ordered `xy` radial Hall-surface integrand is the measured-`x`, source-`y` Středa radial
response in explicit common RA Born-Dyson denominator form. -/
theorem radialIntegrand_xy_eq_denominatorForm
    (e v m p probeEnergy broadening disorderStrength hbar pMax : ℝ) [NeZero hbar]
    (hden : finiteCutoffContinuumBornDysonRetardedAdvancedDenominatorProduct
      v m p probeEnergy broadening disorderStrength hbar pMax ≠ 0) :
    radialIntegrand 0 1 e v m p probeEnergy broadening disorderStrength hbar pMax =
      let q : ℂ := ((-e : ℝ) : ℂ) * (v : ℂ);
      (p : ℂ) *
        (-(((4 * Real.pi : ℝ) : ℂ)) * q ^ 2 *
          (finiteCutoffContinuumBornDysonRetardedAdvancedDenominatorProduct
            v m p probeEnergy broadening disorderStrength hbar pMax)⁻¹ *
          hallRadialNumerator v m probeEnergy broadening disorderStrength hbar pMax) := by
  rw [radialIntegrand, angularTraceIntegral_eq_radialCoefficient]
  apply congrArg (fun z : ℂ => (p : ℂ) * z)
  calc
    _ =
      (let q : ℂ := ((-e : ℝ) : ℂ) * (v : ℂ);
       let solved :=
         finiteCutoffContinuumBornDysonRetardedAdvancedDressedSourceCurrentCoefficientVector
           0 v m probeEnergy broadening disorderStrength hbar pMax;
       let x := finiteCutoffContinuumBornDysonRetardedAdvancedAngularCoefficient
         0 0 v m p probeEnergy broadening disorderStrength hbar pMax;
       let y := finiteCutoffContinuumBornDysonRetardedAdvancedAngularCoefficient
         1 0 v m p probeEnergy broadening disorderStrength hbar pMax;
       (2 : ℂ) * q ^ 2 * (-(x * solved 1 + y * solved 0))) := by
      unfold radialCoefficient
      dsimp only
      unfold finiteCutoffContinuumBornDysonRetardedAdvancedAngularCoefficient
      simp only [finiteCutoffContinuumBornDysonRetardedAdvancedAngularRungVector,
        finiteCutoffContinuumBornDysonRetardedAdvancedDressedSourceCurrentCoefficientVector,
        Matrix.planarRotationBlock_mulVec_zero, Matrix.transpose_apply,
        Matrix.planarRotationBlock_apply_zero_zero, Matrix.planarRotationBlock_apply_zero_one,
        Matrix.planarRotationBlock_apply_one_zero, Matrix.planarRotationBlock_apply_one_one,
        Matrix.cons_val_zero, Matrix.cons_val_one,
        mul_zero, InternalSpace.integratedPauliSandwichCoefficients, InternalSpace.pauliSandwichInPlaneCoefficients, sub_self]
      ring
    _ = _ := by
      dsimp only
      simp only [fun i => finiteCutoffContinuumBornDysonRetardedAdvancedAngularCoefficient_eq_denominatorForm
        i 0 v m p probeEnergy broadening disorderStrength hbar pMax hden,
        hallRadialNumerator]
      push_cast
      ring

end

end QuantumTheory.Models.MassiveDirac.FiniteCutoffBornDyson
