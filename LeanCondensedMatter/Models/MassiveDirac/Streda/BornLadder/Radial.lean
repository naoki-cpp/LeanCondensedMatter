import LeanCondensedMatter.Math.Analysis.Fourier.PauliHarmonics
import LeanCondensedMatter.Math.LinearAlgebra.Matrix.FinTwoCharpoly
import LeanCondensedMatter.Models.MassiveDirac.Streda.BornLadder.RadialIntegrand
import LeanCondensedMatter.Math.LinearAlgebra.Matrix.Pauli
import LeanCondensedMatter.Math.OperatorAlgebra.Pauli
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Ring

set_option linter.style.header false

/-!
# Radial reduction of the finite-broadening dressed surface

This module reduces pair-indexed finite-cutoff finite-`η` Born-Dyson Středa surface responses to the
shared polar-Pauli rung coefficients. Both the measured-current and source directions remain indexed
through the angular reduction and radial integrand.

The pair-indexed coefficient keeps the RA dressed contribution and the bare-source RR/AA same-side
remainder in one canonical expression. Rotational closure of the in-plane rung then proves the
isotropic tensor relations `yx = -xy` and `yy = xx` after angular reduction. The Středa values and
explicit coefficient are total algebraic candidates; ladder regularity separately governs the
fixed-point interpretation of the solved vertex coefficients.

No radial antiderivative, conductivity normalization, disorder/broadening limit, ultraviolet
removal, mechanism label, or exact-disorder-average claim is introduced here.
-/

namespace QuantumTheory.Models.MassiveDirac.FiniteCutoffBornDyson

noncomputable section

open InternalSpace QuantumTheory.Transport MeasureTheory ContinuousLinearMap
open scoped Interval

/-- Explicit pair-indexed radial coefficient of the finite-`η` RA-dressed Středa angular trace. The
RA and same-side rungs act on complete dressed and bare in-plane source vectors; the requested
measured-current direction is the final projection. -/
def radialCoefficient
    (measured source : Fin 2)
    (e v m p probeEnergy broadening disorderStrength hbar pMax : ℝ) [NeZero hbar] : ℂ :=
  let q : ℂ := ((-e : ℝ) : ℂ) * (v : ℂ)
  let dressed :=
    finiteCutoffContinuumBornDysonRetardedAdvancedDressedSourceCurrentCoefficientVector
      source v m probeEnergy broadening disorderStrength hbar pMax
  let bare := Matrix.transpose (Matrix.planarRotationBlock (![1, 0] : Fin 2 → ℂ)) source
  let a (s : SpectralSide) := finiteCutoffContinuumBornDysonScalarCoefficient
    s v m p 0 probeEnergy broadening disorderStrength hbar pMax
  let d (s : SpectralSide) := finiteCutoffContinuumBornDysonPauliCoefficient .z
    s v m p 0 probeEnergy broadening disorderStrength hbar pMax
  let rung (l r : SpectralSide) := Matrix.planarRotationBlock
    (integratedPauliSandwichCoefficients (a l) (a r) (d l) (d r))
  2 * q ^ 2 *
    (((rung .retarded .advanced).mulVec dressed) measured -
      (1 / 2 : ℂ) *
        (((rung .retarded .retarded).mulVec bare) measured +
          ((rung .advanced .advanced).mulVec bare) measured))

/-- Every pair-indexed finite-`η` dressed Středa angular trace equals the same canonical radial
coefficient as an unconditional algebraic identity. -/
theorem angularTraceIntegral_eq_radialCoefficient
    (measured source : Fin 2)
    (e v m p probeEnergy broadening disorderStrength hbar pMax : ℝ) [NeZero hbar] :
    angularTraceIntegral measured source e v m p probeEnergy broadening disorderStrength hbar pMax =
      radialCoefficient measured source e v m p probeEnergy broadening disorderStrength hbar pMax := by
  let q : ℂ := ((-e : ℝ) : ℂ) * (v : ℂ)
  let dressed :=
    finiteCutoffContinuumBornDysonRetardedAdvancedDressedSourceCurrentCoefficientVector
      source v m probeEnergy broadening disorderStrength hbar pMax
  let bare := Matrix.transpose (Matrix.planarRotationBlock (![1, 0] : Fin 2 → ℂ)) source
  let a (s : SpectralSide) := finiteCutoffContinuumBornDysonScalarCoefficient
    s v m p 0 probeEnergy broadening disorderStrength hbar pMax
  let d (s : SpectralSide) := finiteCutoffContinuumBornDysonPauliCoefficient .z
    s v m p 0 probeEnergy broadening disorderStrength hbar pMax
  let b (s : SpectralSide) := finiteCutoffContinuumBornDysonPauliCoefficient .x
    s v m p 0 probeEnergy broadening disorderStrength hbar pMax
  have hmeasured : currentOperator measured e v =
      q • (Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ)) (inPlanePauli measured) := by
    simp only [currentOperator_eq_charge_smul_velocityOperator, velocityOperator,
      velocity, map_smul, smul_smul, q]
  have hcurrent (coefficients : Fin 2 → ℂ) :
      inPlaneCurrentOperator e v coefficients =
        inPlanePauliOperator (q • coefficients) := by
    rw [inPlaneCurrentOperator_eq_chargeVelocity_smul_inPlanePauliOperator]
    exact (inPlanePauliOperator.map_smul q coefficients).symm
  have hbareInPlane :
      currentOperator source e v = inPlaneCurrentOperator e v bare := by
    fin_cases source <;>
      simp [bare, Matrix.transpose, Matrix.planarRotationBlock,
        Matrix.cons_val_zero, Matrix.cons_val_one, inPlaneCurrentOperator]
  let angularTrace (l r : SpectralSide)
      (coefficients : Fin 2 → ℂ) : ℝ → ℂ :=
    fun θ =>
      finiteDimensionalOperatorTrace
        ((q • (Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ)) (inPlanePauli measured)) *
          polarPauliOperator (a l) (b l) (d l) θ *
          inPlanePauliOperator coefficients *
          polarPauliOperator (a r) (b r) (d r) θ)
  have hIntegrable (l r : SpectralSide) (c : Fin 2 → ℂ) :
      IntervalIntegrable (angularTrace l r c) volume 0 (2 * Real.pi) := by
    apply Continuous.intervalIntegrable
    exact (finiteDimensionalOperatorTrace (H := DiracHilbert)).continuous.comp
      (((continuous_const.mul (continuous_polarPauliOperator (a l) (b l) (d l))).mul
        continuous_const).mul (continuous_polarPauliOperator (a r) (b r) (d r)))
  let ra := angularTrace .retarded .advanced (q • dressed)
  let rr := angularTrace .retarded .retarded (q • bare)
  let aa := angularTrace .advanced .advanced (q • bare)
  have hbridge :
      (fun θ : ℝ =>
        surfaceTrace
          measured source e v m (p * Real.cos θ) (p * Real.sin θ)
          probeEnergy broadening disorderStrength hbar pMax) =
        fun θ : ℝ => ra θ - (1 / 2 : ℂ) * (rr θ + aa θ) := by
    funext θ
    simp only [surfaceTrace, sameSideVertexTraceRemainder]
    rw [twoGreenVertexTraceKernel_swap_pairs
      (currentOperator source e v) _ (currentOperator measured e v)]
    unfold twoGreenVertexTraceKernel
    rw [hmeasured, hbareInPlane]
    unfold finiteCutoffContinuumBornDysonRetardedAdvancedDressedSourceCurrentOperator
    simp only [hcurrent]
    rw [finiteCutoffContinuumBornDysonGreenOperator_polar_eq,
      finiteCutoffContinuumBornDysonGreenOperator_polar_eq]
  unfold angularTraceIntegral
  have hrr := hIntegrable .retarded .retarded (q • bare)
  have haa := hIntegrable .advanced .advanced (q • bare)
  have hra := hIntegrable .retarded .advanced (q • dressed)
  have _htrace : IntervalIntegrable (fun θ => ra θ - (1 / 2 : ℂ) * (rr θ + aa θ))
      volume 0 (2 * Real.pi) := hra.sub ((hrr.add haa).const_mul _)
  rw [hbridge, intervalIntegral.integral_sub hra
    ((hrr.add haa).const_mul (1 / 2 : ℂ)), intervalIntegral.integral_const_mul,
    intervalIntegral.integral_add hrr haa]
  dsimp only [ra, rr, aa, angularTrace, a, b, d]
  simp only [integral_trace_polarPauliOperator_inPlane_sandwich]
  unfold radialCoefficient
  dsimp only
  simp only [Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul]
  ring

/-- Rotational closure gives the two in-plane tensor symmetries of the radial coefficient. -/
private theorem radialCoefficient_symmetry
    (e v m p probeEnergy broadening disorderStrength hbar pMax : ℝ) [NeZero hbar] :
    (radialCoefficient 1 0 e v m p probeEnergy broadening disorderStrength hbar pMax =
      -radialCoefficient 0 1 e v m p probeEnergy broadening disorderStrength hbar pMax) ∧
    (radialCoefficient 1 1 e v m p probeEnergy broadening disorderStrength hbar pMax =
      radialCoefficient 0 0 e v m p probeEnergy broadening disorderStrength hbar pMax) := by
  constructor <;>
    unfold radialCoefficient <;>
    dsimp only <;>
    simp only [finiteCutoffContinuumBornDysonRetardedAdvancedDressedSourceCurrentCoefficientVector,
      Matrix.transpose_apply, Matrix.planarRotationBlock_mulVec_zero,
      Matrix.planarRotationBlock_mulVec_one, Matrix.planarRotationBlock_apply_zero_zero,
      Matrix.planarRotationBlock_apply_zero_one, Matrix.planarRotationBlock_apply_one_zero,
      Matrix.planarRotationBlock_apply_one_one, Matrix.cons_val_zero, Matrix.cons_val_one] <;>
    ring

/-- After radial integration, the finite-`η` ordered `yx` Středa response is the negative of `xy`. -/
theorem momentumIntegral_yx_eq_neg_xy
    (e v m probeEnergy broadening disorderStrength hbar pMax : ℝ) [NeZero hbar]
    (hbroadening : broadening ≠ 0) (hdisorder : 0 ≤ disorderStrength) (hpMax : 0 ≤ pMax) :
    momentumIntegral 1 0 e v m probeEnergy broadening disorderStrength hbar pMax hbroadening hdisorder hpMax =
      -momentumIntegral 0 1 e v m probeEnergy broadening disorderStrength hbar pMax hbroadening hdisorder hpMax := by
  have h p := (radialCoefficient_symmetry e v m p probeEnergy broadening disorderStrength hbar pMax).1
  unfold momentumIntegral
  rw [← intervalIntegral.integral_neg]
  apply intervalIntegral.integral_congr
  intro p _
  simp only [radialIntegrand, angularTraceIntegral_eq_radialCoefficient, h, mul_neg]

/-- After radial integration, the two finite-`η` diagonal Středa responses are equal. -/
theorem momentumIntegral_yy_eq_xx
    (e v m probeEnergy broadening disorderStrength hbar pMax : ℝ) [NeZero hbar]
    (hbroadening : broadening ≠ 0) (hdisorder : 0 ≤ disorderStrength) (hpMax : 0 ≤ pMax) :
    momentumIntegral 1 1 e v m probeEnergy broadening disorderStrength hbar pMax hbroadening hdisorder hpMax =
      momentumIntegral 0 0 e v m probeEnergy broadening disorderStrength hbar pMax hbroadening hdisorder hpMax := by
  have h p := (radialCoefficient_symmetry e v m p probeEnergy broadening disorderStrength hbar pMax).2
  unfold momentumIntegral
  apply intervalIntegral.integral_congr
  intro p _
  simp only [radialIntegrand, angularTraceIntegral_eq_radialCoefficient, h]

end

end QuantumTheory.Models.MassiveDirac.FiniteCutoffBornDyson
