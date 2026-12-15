import LeanCondensedMatter.Models.MassiveDirac.Streda.BornLadder.RadialIntegrand
import LeanCondensedMatter.Math.LinearAlgebra.Matrix.Pauli
import LeanCondensedMatter.Math.OperatorAlgebra.Pauli
import LeanCondensedMatter.Transport.Disorder.PauliRung
import LeanCondensedMatter.Transport.Disorder.InPlaneLadder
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

namespace QuantumTheory.Models.MassiveDirac

noncomputable section

open InternalSpace QuantumTheory.Transport

open MeasureTheory
open ContinuousLinearMap
open scoped Interval

private abbrev DiracOperator := DiracHilbert →L[ℂ] DiracHilbert

/-- Explicit pair-indexed radial coefficient of the finite-`η` RA-dressed Středa angular trace. The
RA and same-side rungs act on complete dressed and bare in-plane source vectors; the requested
measured-current direction is the final projection. -/
def finiteCutoffContinuumBornDysonRetardedAdvancedDressedSurfaceAngularTraceRadialCoefficient
    (measured source : Fin 2)
    (e v m p probeEnergy broadening disorderStrength hbar pMax : ℝ) : ℂ :=
  let q : ℂ := (((-e : ℝ) : ℂ)) * (((v : ℝ) : ℂ))
  let dressed :=
    finiteCutoffContinuumBornDysonRetardedAdvancedDressedSourceCurrentCoefficientVector
      source v m probeEnergy broadening disorderStrength hbar pMax
  let bare := Matrix.transpose (inPlaneIsotropicMatrix inPlaneLadderBareXSource) source
  let aR := finiteCutoffContinuumBornDysonScalarCoefficient
    .retarded v m p 0 probeEnergy broadening disorderStrength hbar pMax
  let dR := finiteCutoffContinuumBornDysonPauliCoefficient .z
    .retarded v m p 0 probeEnergy broadening disorderStrength hbar pMax
  let aA := finiteCutoffContinuumBornDysonScalarCoefficient
    .advanced v m p 0 probeEnergy broadening disorderStrength hbar pMax
  let dA := finiteCutoffContinuumBornDysonPauliCoefficient .z
    .advanced v m p 0 probeEnergy broadening disorderStrength hbar pMax
  let raRung := pauliRungAngularCoefficient aR aA dR dA
  let rrRung := pauliRungAngularCoefficient aR aR dR dR
  let aaRung := pauliRungAngularCoefficient aA aA dA dA
  2 * q ^ 2 *
    (inPlaneLadderAction raRung dressed measured -
      (1 / 2 : ℂ) *
        (inPlaneLadderAction rrRung bare measured +
          inPlaneLadderAction aaRung bare measured))

/-- Every pair-indexed finite-`η` dressed Středa angular trace equals the same canonical radial
coefficient as an unconditional algebraic identity. -/
theorem finiteCutoffContinuumBornDysonRetardedAdvancedDressedSurfaceAngularTraceIntegral_eq_radialCoefficient
    (measured source : Fin 2)
    (e v m p probeEnergy broadening disorderStrength hbar pMax : ℝ) :
    finiteCutoffContinuumBornDysonRetardedAdvancedDressedSurfaceAngularTraceIntegral
        measured source e v m p probeEnergy broadening disorderStrength hbar pMax =
      finiteCutoffContinuumBornDysonRetardedAdvancedDressedSurfaceAngularTraceRadialCoefficient
        measured source e v m p probeEnergy broadening disorderStrength hbar pMax := by
  let q : ℂ := (((-e : ℝ) : ℂ)) * (((v : ℝ) : ℂ))
  let dressed :=
    finiteCutoffContinuumBornDysonRetardedAdvancedDressedSourceCurrentCoefficientVector
      source v m probeEnergy broadening disorderStrength hbar pMax
  let bare := Matrix.transpose (inPlaneIsotropicMatrix inPlaneLadderBareXSource) source
  let aR := finiteCutoffContinuumBornDysonScalarCoefficient
    .retarded v m p 0 probeEnergy broadening disorderStrength hbar pMax
  let bR := finiteCutoffContinuumBornDysonPauliCoefficient .x
    .retarded v m p 0 probeEnergy broadening disorderStrength hbar pMax
  let dR := finiteCutoffContinuumBornDysonPauliCoefficient .z
    .retarded v m p 0 probeEnergy broadening disorderStrength hbar pMax
  let aA := finiteCutoffContinuumBornDysonScalarCoefficient
    .advanced v m p 0 probeEnergy broadening disorderStrength hbar pMax
  let bA := finiteCutoffContinuumBornDysonPauliCoefficient .x
    .advanced v m p 0 probeEnergy broadening disorderStrength hbar pMax
  let dA := finiteCutoffContinuumBornDysonPauliCoefficient .z
    .advanced v m p 0 probeEnergy broadening disorderStrength hbar pMax
  have hmeasured : currentOperator measured e v =
      q • (Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ)) (inPlanePauli measured) := by
    simp only [currentOperator_eq_charge_smul_velocityOperator, velocityOperator,
      velocity, map_smul, smul_smul, q]
  have hcurrent (coefficients : InPlaneCoefficientVector) :
      inPlaneCurrentOperator e v coefficients =
        inPlanePauliOperator (q • coefficients) := by
    rw [inPlaneCurrentOperator_eq_chargeVelocity_smul_inPlanePauliOperator]
    exact (inPlanePauliOperator.map_smul q coefficients).symm
  have hbareInPlane :
      currentOperator source e v = inPlaneCurrentOperator e v bare := by
    fin_cases source <;>
      simp [bare, inPlaneLadderBareXSource, Matrix.transpose, inPlaneIsotropicMatrix,
        inPlaneCoefficientVector, inPlaneCurrentOperator]
  let angularTrace (aL aR bL bR dL dR : ℂ)
      (coefficients : InPlaneCoefficientVector) : ℝ → ℂ :=
    fun θ =>
      finiteDimensionalOperatorTrace
        ((q • (Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ)) (inPlanePauli measured)) *
          polarPauliOperator aL bL dL θ *
          inPlanePauliOperator coefficients *
          polarPauliOperator aR bR dR θ)
  have hIntegrable (aL aR bL bR dL dR : ℂ) (c : InPlaneCoefficientVector) :
      IntervalIntegrable (angularTrace aL aR bL bR dL dR c) volume 0 (2 * Real.pi) := by
    apply Continuous.intervalIntegrable
    exact (finiteDimensionalOperatorTrace (H := DiracHilbert)).continuous.comp
      (((continuous_const.mul (continuous_polarPauliOperator aL bL dL)).mul
        continuous_const).mul (continuous_polarPauliOperator aR bR dR))
  let ra := angularTrace aR aA bR bA dR dA (q • dressed)
  let rr := angularTrace aR aR bR bR dR dR (q • bare)
  let aa := angularTrace aA aA bA bA dA dA (q • bare)
  have hbridge :
      (fun θ : ℝ =>
        finiteCutoffContinuumBornDysonRetardedAdvancedDressedSurfaceTraceBridge
          measured source e v m (p * Real.cos θ) (p * Real.sin θ)
          probeEnergy broadening disorderStrength hbar pMax) =
        fun θ : ℝ => ra θ - (1 / 2 : ℂ) * (rr θ + aa θ) := by
    funext θ
    unfold finiteCutoffContinuumBornDysonRetardedAdvancedDressedSurfaceTraceBridge
      sameSideVertexTraceRemainder twoGreenVertexTraceKernel
    rw [hmeasured, hbareInPlane]
    unfold finiteCutoffContinuumBornDysonRetardedAdvancedDressedSourceCurrentOperator
    simp only [hcurrent]
    rw [finiteCutoffContinuumBornDysonGreenOperator_polar_eq,
      finiteCutoffContinuumBornDysonGreenOperator_polar_eq]
    have hcyclic (J B A : DiracOperator) :
        finiteDimensionalOperatorTrace (B * A * J * A) =
          finiteDimensionalOperatorTrace (J * A * B * A) := by
      simpa only [mul_assoc] using
        (finiteDimensionalOperatorTrace_mul_comm (B * A) (J * A))
    rw [hcyclic
      (q • (Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ)) (inPlanePauli measured))
      (inPlanePauliOperator (q • bare))
      (polarPauliOperator aA bA dA θ)]
  unfold finiteCutoffContinuumBornDysonRetardedAdvancedDressedSurfaceAngularTraceIntegral
  have hrr := hIntegrable aR aR bR bR dR dR (q • bare)
  have haa := hIntegrable aA aA bA bA dA dA (q • bare)
  rw [hbridge, intervalIntegral.integral_sub (hIntegrable aR aA bR bA dR dA (q • dressed))
    ((hrr.add haa).const_mul (1 / 2 : ℂ)), intervalIntegral.integral_const_mul,
    intervalIntegral.integral_add hrr haa]
  dsimp only [ra, rr, aa, angularTrace]
  simp only [integral_trace_inPlanePauliRung]
  unfold finiteCutoffContinuumBornDysonRetardedAdvancedDressedSurfaceAngularTraceRadialCoefficient
  dsimp only
  simp only [← inPlaneLadderCLM_apply, map_smul, Pi.smul_apply, smul_eq_mul]
  ring

/-- The pair-indexed finite-`η` radial integrand is the polar Jacobian `p` multiplying the canonical
angularly reduced coefficient. -/
theorem finiteCutoffContinuumBornDysonRetardedAdvancedDressedSurfaceRadialIntegrand_eq_radialCoefficient
    (measured source : Fin 2)
    (e v m p probeEnergy broadening disorderStrength hbar pMax : ℝ) :
    finiteCutoffContinuumBornDysonRetardedAdvancedDressedSurfaceRadialIntegrand
        measured source e v m p probeEnergy broadening disorderStrength hbar pMax =
      (p : ℂ) *
        finiteCutoffContinuumBornDysonRetardedAdvancedDressedSurfaceAngularTraceRadialCoefficient
          measured source e v m p probeEnergy broadening disorderStrength hbar pMax := by
  unfold finiteCutoffContinuumBornDysonRetardedAdvancedDressedSurfaceRadialIntegrand
  rw [finiteCutoffContinuumBornDysonRetardedAdvancedDressedSurfaceAngularTraceIntegral_eq_radialCoefficient]

/-- Rotational closure gives the two in-plane tensor symmetries of the radial coefficient. -/
private theorem finiteCutoffContinuumBornDysonRetardedAdvancedDressedSurfaceAngularTraceRadialCoefficient_symmetry
    (e v m p probeEnergy broadening disorderStrength hbar pMax : ℝ) :
    (finiteCutoffContinuumBornDysonRetardedAdvancedDressedSurfaceAngularTraceRadialCoefficient
        1 0 e v m p probeEnergy broadening disorderStrength hbar pMax =
      -finiteCutoffContinuumBornDysonRetardedAdvancedDressedSurfaceAngularTraceRadialCoefficient
        0 1 e v m p probeEnergy broadening disorderStrength hbar pMax) ∧
    (finiteCutoffContinuumBornDysonRetardedAdvancedDressedSurfaceAngularTraceRadialCoefficient
        1 1 e v m p probeEnergy broadening disorderStrength hbar pMax =
      finiteCutoffContinuumBornDysonRetardedAdvancedDressedSurfaceAngularTraceRadialCoefficient
        0 0 e v m p probeEnergy broadening disorderStrength hbar pMax) := by
  constructor <;>
    unfold finiteCutoffContinuumBornDysonRetardedAdvancedDressedSurfaceAngularTraceRadialCoefficient <;>
    dsimp only <;>
    simp only [finiteCutoffContinuumBornDysonRetardedAdvancedDressedSourceCurrentCoefficientVector,
      Matrix.transpose_apply, inPlaneLadderAction_apply_x,
      inPlaneLadderAction_apply_y, inPlaneIsotropicMatrix_apply_x_x,
      inPlaneIsotropicMatrix_apply_x_y, inPlaneIsotropicMatrix_apply_y_x,
      inPlaneIsotropicMatrix_apply_y_y, inPlaneLadderBareXSource, inPlaneCoefficientVector,
      Matrix.cons_val_zero, Matrix.cons_val_one] <;>
    ring

/-- After radial integration, the finite-`η` ordered `yx` Středa response is the negative of `xy`. -/
theorem finiteCutoffContinuumBornDysonRetardedAdvancedDressedSurfaceMomentumIntegral_yx_eq_neg_xy
    (e v m probeEnergy broadening disorderStrength hbar pMax : ℝ) :
    finiteCutoffContinuumBornDysonRetardedAdvancedDressedSurfaceMomentumIntegral
        1 0 e v m probeEnergy broadening disorderStrength hbar pMax =
      -finiteCutoffContinuumBornDysonRetardedAdvancedDressedSurfaceMomentumIntegral
        0 1 e v m probeEnergy broadening disorderStrength hbar pMax := by
  unfold finiteCutoffContinuumBornDysonRetardedAdvancedDressedSurfaceMomentumIntegral
  rw [← intervalIntegral.integral_neg]
  apply intervalIntegral.integral_congr
  intro p _
  simp only [finiteCutoffContinuumBornDysonRetardedAdvancedDressedSurfaceRadialIntegrand_eq_radialCoefficient,
    (finiteCutoffContinuumBornDysonRetardedAdvancedDressedSurfaceAngularTraceRadialCoefficient_symmetry
      e v m p probeEnergy broadening disorderStrength hbar pMax).1,
    mul_neg]

/-- After radial integration, the two finite-`η` diagonal Středa responses are equal. -/
theorem finiteCutoffContinuumBornDysonRetardedAdvancedDressedSurfaceMomentumIntegral_yy_eq_xx
    (e v m probeEnergy broadening disorderStrength hbar pMax : ℝ) :
    finiteCutoffContinuumBornDysonRetardedAdvancedDressedSurfaceMomentumIntegral
        1 1 e v m probeEnergy broadening disorderStrength hbar pMax =
      finiteCutoffContinuumBornDysonRetardedAdvancedDressedSurfaceMomentumIntegral
        0 0 e v m probeEnergy broadening disorderStrength hbar pMax := by
  unfold finiteCutoffContinuumBornDysonRetardedAdvancedDressedSurfaceMomentumIntegral
  apply intervalIntegral.integral_congr
  intro p _
  simp only [finiteCutoffContinuumBornDysonRetardedAdvancedDressedSurfaceRadialIntegrand_eq_radialCoefficient,
    (finiteCutoffContinuumBornDysonRetardedAdvancedDressedSurfaceAngularTraceRadialCoefficient_symmetry
      e v m p probeEnergy broadening disorderStrength hbar pMax).2]

end

end QuantumTheory.Models.MassiveDirac
