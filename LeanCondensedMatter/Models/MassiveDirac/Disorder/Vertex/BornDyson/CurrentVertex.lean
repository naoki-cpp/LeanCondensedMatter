import LeanCondensedMatter.Math.LinearAlgebra.Matrix.FinTwoCharpoly
import LeanCondensedMatter.Math.LinearAlgebra.Matrix.PauliHarmonics
import LeanCondensedMatter.Math.Analysis.Fourier.PauliHarmonics
import LeanCondensedMatter.Math.OperatorAlgebra.Pauli
import LeanCondensedMatter.Transport.Analysis.ContinuumMeasure
import LeanCondensedMatter.Models.MassiveDirac.Disorder.Propagator.BornDyson.Invertibility
import LeanCondensedMatter.Transport.Disorder.InPlaneLadder
import Mathlib.Tactic.Ring

set_option linter.style.header false

/-!
# Finite-external-regulator Born-Dyson current vertex

This module owns the finite-cutoff finite-external-broadening Born-Dyson current-vertex chain from
fixed-radius angular reduction through radial normalization to the algebraic in-plane ladder
coefficients. The Cartesian-to-polar Born-Dyson propagator bridge is owned by
`Disorder.Propagator.BornDyson.Green`; this module consumes that representation to obtain the
repository-oriented in-plane action

```text
K = [[X,-Y],[Y,X]].
```

Angular and radial rung coefficients are indexed by their output/input directions. Coordinate-
specific consumers specialize those indices, while the ladder consumes the complete source-`x`
rung vector. The solved bare-`σₓ` ladder is owned here as one `Fin 2 → ℂ` coefficient vector;
downstream consumers preserve that vector until a concrete measured coordinate is required. Radial
integration attaches the polar Jacobian `p dp` and consumes the shared external scalar-disorder-line
plus physical-momentum-measure prefactor exactly once. The model supplies the RA denominator form and the radial rung vector.
`Transport.Disorder.InPlaneLadder` supplies the algebraic ladder solution and the determinant
condition under which it represents the fixed point.

This module does not insert the vertex into Kubo/Středa, take broadening or disorder limits, or
identify the Born-Dyson approximation with an exact disorder average.
-/

namespace QuantumTheory.Models.MassiveDirac

noncomputable section

open InternalSpace QuantumTheory.Transport
open MeasureTheory
open scoped Interval

/-! ## Angular reduction -/

/-- Complete full-angle finite-`η` Born-Dyson retarded-advanced in-plane rung vector. -/
def finiteCutoffContinuumBornDysonRetardedAdvancedAngularRungVector
    (v m p probeEnergy broadening disorderStrength hbar pMax : ℝ) [NeZero hbar] : Fin 2 → ℂ :=
  integratedPauliSandwichCoefficients
    (finiteCutoffContinuumBornDysonScalarCoefficient
      .retarded v m p 0 probeEnergy broadening disorderStrength hbar pMax)
    (finiteCutoffContinuumBornDysonScalarCoefficient
      .advanced v m p 0 probeEnergy broadening disorderStrength hbar pMax)
    (finiteCutoffContinuumBornDysonPauliCoefficient .z
      .retarded v m p 0 probeEnergy broadening disorderStrength hbar pMax)
    (finiteCutoffContinuumBornDysonPauliCoefficient .z
      .advanced v m p 0 probeEnergy broadening disorderStrength hbar pMax)

/-- Entry `(i,j)` of the full-angle finite-`η` Born-Dyson retarded-advanced in-plane rung. -/
def finiteCutoffContinuumBornDysonRetardedAdvancedAngularCoefficient
    (i j : Fin 2)
    (v m p probeEnergy broadening disorderStrength hbar pMax : ℝ) [NeZero hbar] : ℂ :=
  Matrix.planarRotationBlock
    (finiteCutoffContinuumBornDysonRetardedAdvancedAngularRungVector
      v m p probeEnergy broadening disorderStrength hbar pMax) i j

private theorem continuous_angularInPlaneRung
    (v m p probeEnergy broadening disorderStrength hbar pMax : ℝ) [NeZero hbar]
    (coefficients : Fin 2 → ℂ) :
    Continuous (fun θ : ℝ =>
      finiteCutoffContinuumBornDysonGreenOperator
          .retarded v m (p * Real.cos θ) (p * Real.sin θ)
          probeEnergy broadening disorderStrength hbar pMax *
        inPlanePauliOperator coefficients *
        finiteCutoffContinuumBornDysonGreenOperator
          .advanced v m (p * Real.cos θ) (p * Real.sin θ)
          probeEnergy broadening disorderStrength hbar pMax) := by
  simp_rw [finiteCutoffContinuumBornDysonGreenOperator_polar_eq]
  exact ((continuous_polarPauliOperator _ _ _).fun_mul continuous_const).fun_mul
    (continuous_polarPauliOperator _ _ _)

/-- Full polar-angle finite-`η` Born-Dyson action on an arbitrary in-plane Pauli vertex. -/
noncomputable def finiteCutoffContinuumBornDysonAngularRetardedAdvancedInPlaneRungAction
    (v m p probeEnergy broadening disorderStrength hbar pMax : ℝ) [NeZero hbar]
    (coefficients : Fin 2 → ℂ) : DiracHilbert →L[ℂ] DiracHilbert :=
  have _hi := (continuous_angularInPlaneRung v m p probeEnergy broadening disorderStrength
    hbar pMax coefficients).intervalIntegrable (μ := MeasureTheory.volume) 0 (2 * Real.pi)
  ∫ θ in (0 : ℝ)..(2 * Real.pi),
    finiteCutoffContinuumBornDysonGreenOperator
        .retarded v m (p * Real.cos θ) (p * Real.sin θ)
        probeEnergy broadening disorderStrength hbar pMax *
      inPlanePauliOperator coefficients *
      finiteCutoffContinuumBornDysonGreenOperator
        .advanced v m (p * Real.cos θ) (p * Real.sin θ)
        probeEnergy broadening disorderStrength hbar pMax

/-- The finite-`η` Born-Dyson full-angle rung acts through the canonical in-plane ladder action. -/
theorem finiteCutoffContinuumBornDysonAngularRetardedAdvancedInPlaneRungAction_eq
    (v m p probeEnergy broadening disorderStrength hbar pMax : ℝ) [NeZero hbar]
    (coefficients : Fin 2 → ℂ) :
    finiteCutoffContinuumBornDysonAngularRetardedAdvancedInPlaneRungAction
        v m p probeEnergy broadening disorderStrength hbar pMax coefficients =
      inPlanePauliOperator
        (((Matrix.planarRotationBlock (finiteCutoffContinuumBornDysonRetardedAdvancedAngularRungVector
            v m p probeEnergy broadening disorderStrength hbar pMax)).mulVec coefficients)) := by
  have hc := continuous_angularInPlaneRung v m p probeEnergy broadening disorderStrength
    hbar pMax coefficients
  unfold finiteCutoffContinuumBornDysonAngularRetardedAdvancedInPlaneRungAction
    finiteCutoffContinuumBornDysonRetardedAdvancedAngularRungVector
  simp_rw [finiteCutoffContinuumBornDysonGreenOperator_polar_eq] at hc ⊢
  have _hi := hc.intervalIntegrable (μ := MeasureTheory.volume) 0 (2 * Real.pi)
  rw [integral_polarPauliOperator_inPlane_sandwich]

/-! ## Common denominator form -/

/-- Numerator of entry `(i,j)` of the finite-`η` Born-Dyson in-plane rung before the common RA
denominator is attached. -/
def finiteCutoffContinuumBornDysonRetardedAdvancedAngularNumerator
    (i j : Fin 2)
    (v m probeEnergy broadening disorderStrength hbar pMax : ℝ) [NeZero hbar] : ℂ :=
  Matrix.planarRotationBlock (pauliSandwichInPlaneCoefficients
    (finiteCutoffContinuumBornEffectiveEnergy
      .retarded v m probeEnergy broadening disorderStrength hbar pMax)
    (finiteCutoffContinuumBornEffectiveEnergy
      .advanced v m probeEnergy broadening disorderStrength hbar pMax)
    (finiteCutoffContinuumBornEffectiveMass
      .retarded v m probeEnergy broadening disorderStrength hbar pMax)
    (finiteCutoffContinuumBornEffectiveMass
      .advanced v m probeEnergy broadening disorderStrength hbar pMax)) i j

/-- Closed common-denominator form of every entry `(i,j)` of the full-angle finite-`η` Born-Dyson
retarded-advanced rung. Coordinate-specific consumers specialize `i` and `j`. -/
theorem finiteCutoffContinuumBornDysonRetardedAdvancedAngularCoefficient_eq_denominatorForm
    (i j : Fin 2)
    (v m p probeEnergy broadening disorderStrength hbar pMax : ℝ) [NeZero hbar]
    (hden : finiteCutoffContinuumBornDysonRetardedAdvancedDenominatorProduct
      v m p probeEnergy broadening disorderStrength hbar pMax ≠ 0) :
    finiteCutoffContinuumBornDysonRetardedAdvancedAngularCoefficient
        i j v m p probeEnergy broadening disorderStrength hbar pMax =
      (((2 * Real.pi : ℝ) : ℂ)) *
        (finiteCutoffContinuumBornDysonRetardedAdvancedDenominatorProduct
          v m p probeEnergy broadening disorderStrength hbar pMax)⁻¹ *
        finiteCutoffContinuumBornDysonRetardedAdvancedAngularNumerator
          i j v m probeEnergy broadening disorderStrength hbar pMax := by
  have hproduct := hden
  rw [finiteCutoffContinuumBornDysonRetardedAdvancedDenominatorProduct_eq_mul] at hproduct
  have hretarded := left_ne_zero_of_mul hproduct
  have hadvanced := right_ne_zero_of_mul hproduct
  rw [finiteCutoffContinuumBornDysonRetardedAdvancedDenominatorProduct_eq_mul]
  fin_cases i <;> fin_cases j <;>
    simp [finiteCutoffContinuumBornDysonRetardedAdvancedAngularCoefficient,
      finiteCutoffContinuumBornDysonRetardedAdvancedAngularRungVector,
      Matrix.planarRotationBlock,
      finiteCutoffContinuumBornDysonRetardedAdvancedAngularNumerator,
      integratedPauliSandwichCoefficients, pauliSandwichInPlaneCoefficients,
      finiteCutoffContinuumBornDysonScalarCoefficient,
      finiteCutoffContinuumBornDysonPauliCoefficient, InternalSpace.pauliAxisComponent,
      diracGreenReciprocal_of_ne_zero hretarded, diracGreenReciprocal_of_ne_zero hadvanced,
      mul_inv_rev] <;>
    ring

/-! ## Radial normalization -/

/-- Normalized finite-`η` radial current-rung entry `(i,j)`. The angular `2π` is already included
upstream, so the shared external prefactor attaches one scalar-disorder line and one
`d²p/(2πℏ)²` measure factor. -/
def finiteCutoffContinuumBornDysonRetardedAdvancedCurrentRungRadialIntegrand
    (i j : Fin 2)
    (v m p probeEnergy broadening disorderStrength hbar pMax : ℝ) [NeZero hbar] : ℂ :=
  (weightedMomentumMeasurePrefactor disorderStrength hbar : ℂ) * (p : ℂ) *
    finiteCutoffContinuumBornDysonRetardedAdvancedAngularCoefficient
      i j v m p probeEnergy broadening disorderStrength hbar pMax

theorem continuous_finiteBroadeningBornCurrentRungRadialIntegrand
    (i j : Fin 2)
    (v m probeEnergy broadening disorderStrength hbar pMax : ℝ) [NeZero hbar]
    (hbroadening : broadening ≠ 0) (hdisorder : 0 ≤ disorderStrength)
    (hpMax : 0 ≤ pMax) :
    Continuous (fun p : ℝ =>
      finiteCutoffContinuumBornDysonRetardedAdvancedCurrentRungRadialIntegrand
        i j v m p probeEnergy broadening disorderStrength hbar pMax) := by
  have hdenNe (p : ℝ) := finiteCutoffContinuumBornDysonRetardedAdvancedDenominatorProduct_ne_zero
    v m p probeEnergy broadening disorderStrength hbar pMax hbroadening hdisorder hpMax
  have hinv := continuous_finiteCutoffContinuumBornDysonRetardedAdvancedDenominatorProduct_inv
    v m probeEnergy broadening disorderStrength hbar pMax hbroadening hdisorder hpMax
  unfold finiteCutoffContinuumBornDysonRetardedAdvancedCurrentRungRadialIntegrand
  simp_rw [fun p => finiteCutoffContinuumBornDysonRetardedAdvancedAngularCoefficient_eq_denominatorForm
    i j v m p probeEnergy broadening disorderStrength hbar pMax (hdenNe p)]
  exact (continuous_const.mul (Complex.continuous_ofReal.comp continuous_id)).mul
    ((continuous_const.mul hinv).mul continuous_const)

/-- Entry `(i,j)` of the finite-cutoff finite-`η` ladder kernel in the in-plane Pauli basis.
For one-sided limits extend the regulated coefficient by zero outside the physical
range of disorder and cutoff, or when the external regulator vanishes. -/
noncomputable def finiteCutoffContinuumBornDysonRetardedAdvancedCurrentRungCoefficient
    (i j : Fin 2)
    (v m probeEnergy broadening disorderStrength hbar pMax : ℝ) [NeZero hbar] : ℂ :=
  if h : broadening ≠ 0 ∧ 0 ≤ disorderStrength ∧ 0 ≤ pMax then
    have _hi := (continuous_finiteBroadeningBornCurrentRungRadialIntegrand
      i j v m probeEnergy broadening disorderStrength hbar pMax
      h.1 h.2.1 h.2.2).intervalIntegrable (μ := volume) 0 pMax
    ∫ p in (0 : ℝ)..pMax,
      finiteCutoffContinuumBornDysonRetardedAdvancedCurrentRungRadialIntegrand
        i j v m p probeEnergy broadening disorderStrength hbar pMax
  else 0

/-- On the regulated domain the current-rung coefficient is its convergent radial integral. -/
theorem finiteCutoffContinuumBornDysonRetardedAdvancedCurrentRungCoefficient_eq_integral
    (i j : Fin 2)
    (v m probeEnergy broadening disorderStrength hbar pMax : ℝ) [NeZero hbar]
    (hη : broadening ≠ 0) (hW : 0 ≤ disorderStrength) (hP : 0 ≤ pMax) :
    finiteCutoffContinuumBornDysonRetardedAdvancedCurrentRungCoefficient
        i j v m probeEnergy broadening disorderStrength hbar pMax =
      ∫ p in (0 : ℝ)..pMax,
        finiteCutoffContinuumBornDysonRetardedAdvancedCurrentRungRadialIntegrand
          i j v m p probeEnergy broadening disorderStrength hbar pMax := by
  have _hi := (continuous_finiteBroadeningBornCurrentRungRadialIntegrand
    i j v m probeEnergy broadening disorderStrength hbar pMax hη hW hP).intervalIntegrable
      (μ := volume) 0 pMax
  rw [finiteCutoffContinuumBornDysonRetardedAdvancedCurrentRungCoefficient,
    dite_eq_left ⟨hη, hW, hP⟩]

@[simp] theorem finiteCutoffContinuumBornDysonRetardedAdvancedCurrentRungCoefficient_zero_disorder
    (i j : Fin 2) (v m probeEnergy broadening hbar pMax : ℝ) [NeZero hbar] :
    finiteCutoffContinuumBornDysonRetardedAdvancedCurrentRungCoefficient
      i j v m probeEnergy broadening 0 hbar pMax = 0 := by
  have _hi : IntervalIntegrable (fun p =>
      finiteCutoffContinuumBornDysonRetardedAdvancedCurrentRungRadialIntegrand
        i j v m p probeEnergy broadening 0 hbar pMax) MeasureTheory.volume 0 pMax := by
    simp only [finiteCutoffContinuumBornDysonRetardedAdvancedCurrentRungRadialIntegrand,
      weightedMomentumMeasurePrefactor, zero_mul, Complex.ofReal_zero]
    exact intervalIntegrable_const
  unfold finiteCutoffContinuumBornDysonRetardedAdvancedCurrentRungCoefficient
  split <;> simp [finiteCutoffContinuumBornDysonRetardedAdvancedCurrentRungRadialIntegrand,
    weightedMomentumMeasurePrefactor]

/-- First column of the finite-`η` ladder kernel: the single-rung action on `σₓ`. -/
noncomputable def finiteCutoffContinuumBornDysonCurrentRungVector
    (v m probeEnergy broadening disorderStrength hbar pMax : ℝ) [NeZero hbar] : Fin 2 → ℂ :=
  fun output => finiteCutoffContinuumBornDysonRetardedAdvancedCurrentRungCoefficient
    output 0 v m probeEnergy broadening disorderStrength hbar pMax

/-! ## Ladder specialization -/

/-- Canonical normalized finite-`η` Born-Dyson ladder fixed-point vector for a bare `σₓ` source.
The fixed-point interpretation requires invertibility of the shifted ladder operator. -/
noncomputable def finiteCutoffContinuumBornDysonLadderSolvedVector
    (v m probeEnergy broadening disorderStrength hbar pMax : ℝ) [NeZero hbar] : Fin 2 → ℂ :=
  inPlaneLadderSolvedVector
    (finiteCutoffContinuumBornDysonCurrentRungVector
      v m probeEnergy broadening disorderStrength hbar pMax)

@[simp]
theorem finiteCutoffContinuumBornDysonLadderSolvedVector_zero_disorder
    (v m probeEnergy broadening hbar pMax : ℝ) [NeZero hbar] :
    finiteCutoffContinuumBornDysonLadderSolvedVector
        v m probeEnergy broadening 0 hbar pMax =
      (![1, 0] : Fin 2 → ℂ) := by
  have hz : finiteCutoffContinuumBornDysonCurrentRungVector
      v m probeEnergy broadening 0 hbar pMax = (![0, 0] : Fin 2 → ℂ) := by
    funext output
    fin_cases output <;> simp [finiteCutoffContinuumBornDysonCurrentRungVector]
  rw [finiteCutoffContinuumBornDysonLadderSolvedVector, hz, inPlaneLadderSolvedVector_zero_transverse _ (by simp [Matrix.det_one_sub_planarRotationBlock])]
  simp

end

end QuantumTheory.Models.MassiveDirac
