import LeanCondensedMatter.Models.MassiveDirac.Streda.BornLadder.TraceBridge
import LeanCondensedMatter.Models.MassiveDirac.Disorder.Propagator.BornDyson.Invertibility
import Mathlib.MeasureTheory.Integral.DominatedConvergence

set_option linter.style.header false

/-!
# Finite-broadening Born-Dyson Středa surface momentum response

This module integrates the finite-cutoff finite-`η` RA-dressed/bare-same-side Středa surface trace
bridge over the two-dimensional momentum domain in polar coordinates. The measured-current and
source directions are carried explicitly by `Fin 2` from the pointwise response through the
angular integral, radial Jacobian, and finite-cutoff momentum integral.

The values are algebraic candidates built from the total solved ladder coefficients; ladder
regularity is a separate condition for their fixed-point interpretation. No Bastin/Středa
conductivity prefactor, physical momentum-measure prefactor, Hall antisymmetrization,
disorder/broadening limit, ultraviolet removal, mechanism label, or exact disorder-average claim is
introduced here. Physical conductivity normalization remains downstream under
`MassiveDirac.Conductivity`.
-/

namespace QuantumTheory.Models.MassiveDirac.FiniteCutoffBornDyson

noncomputable section

open MeasureTheory QuantumTheory.Transport
open scoped Interval

/-- At fixed radius the Green operators are trigonometric polynomials in the
angle. The angular trace is therefore integrable independently of radial regularity. -/
theorem intervalIntegrable_surfaceTrace
    (measured source : Fin 2)
    (e v m p probeEnergy broadening disorderStrength hbar pMax : ℝ) [NeZero hbar] :
    IntervalIntegrable (fun θ =>
      surfaceTrace measured source e v m (p * Real.cos θ) (p * Real.sin θ)
        probeEnergy broadening disorderStrength hbar pMax) volume 0 (2 * Real.pi) := by
  have hG (s : SpectralSide) : Continuous (fun θ =>
      finiteCutoffContinuumBornDysonGreenOperator s v m (p * Real.cos θ) (p * Real.sin θ)
        probeEnergy broadening disorderStrength hbar pMax) := by
    simp only [finiteCutoffContinuumBornDysonGreenOperator_polar_eq]
    exact InternalSpace.continuous_polarPauliOperator _ _ _
  apply Continuous.intervalIntegrable
  simp only [surfaceTrace, sameSideVertexTraceRemainder]
  exact (continuous_twoGreenVertexTraceKernel _ _ (hG .retarded) (hG .advanced)).sub
    (continuous_const.mul ((continuous_twoGreenVertexTraceKernel _ _ (hG .retarded)
      (hG .retarded)).add (continuous_twoGreenVertexTraceKernel _ _ (hG .advanced) (hG .advanced))))

/-- Full polar-angle integral of the finite-`η` RA-dressed Středa surface trace bridge at fixed
radial momentum for the requested measured/source pair. -/
def angularTraceIntegral
    (measured source : Fin 2)
    (e v m p probeEnergy broadening disorderStrength hbar pMax : ℝ) [NeZero hbar] : ℂ :=
  ∫ θ in (0 : ℝ)..(2 * Real.pi),
    surfaceTrace
      measured source e v m (p * Real.cos θ) (p * Real.sin θ)
      probeEnergy broadening disorderStrength hbar pMax

/-- Radial integrand for the finite-`η` pair-indexed Středa surface response after the full
polar-angle integral, including exactly one polar Jacobian factor `p`. -/
def radialIntegrand
    (measured source : Fin 2)
    (e v m p probeEnergy broadening disorderStrength hbar pMax : ℝ) [NeZero hbar] : ℂ :=
  (p : ℂ) * angularTraceIntegral measured source e v m p probeEnergy broadening disorderStrength hbar pMax

/-- The regulated Green matrices are continuous on the full momentum disk.
Angular integration and the polar Jacobian preserve radial continuity. -/
theorem intervalIntegrable_radialIntegrand
    (measured source : Fin 2)
    (e v m probeEnergy broadening disorderStrength hbar pMax : ℝ) [NeZero hbar]
    (hbroadening : broadening ≠ 0) (hdisorder : 0 ≤ disorderStrength) (hpMax : 0 ≤ pMax) :
    IntervalIntegrable (fun p =>
      radialIntegrand measured source e v m p probeEnergy broadening disorderStrength hbar pMax)
      volume 0 pMax := by
  have hG (s : SpectralSide) : Continuous (fun z : ℝ × ℝ =>
      finiteCutoffContinuumBornDysonGreenOperator s v m (z.1 * Real.cos z.2) (z.1 * Real.sin z.2)
        probeEnergy broadening disorderStrength hbar pMax) := by
    let L := (Matrix.toEuclideanCLM : InternalSpace.PauliMatrix ≃⋆ₐ[ℂ] (DiracHilbert →L[ℂ] DiracHilbert)).toAlgEquiv.toLinearEquiv.toLinearMap
    have h := continuous_finiteCutoffContinuumBornDysonGreenMatrix s v m probeEnergy
      broadening disorderStrength hbar pMax hbroadening hdisorder hpMax
    have hp : Continuous (fun z : ℝ × ℝ => ![z.1 * Real.cos z.2, z.1 * Real.sin z.2]) := by
      apply continuous_pi
      intro i
      fin_cases i
      · exact continuous_fst.mul (Real.continuous_cos.comp continuous_snd)
      · exact continuous_fst.mul (Real.continuous_sin.comp continuous_snd)
    have hL := L.continuous_of_finiteDimensional.comp (h.comp hp)
    exact hL
  apply Continuous.intervalIntegrable
  unfold radialIntegrand
  apply Complex.continuous_ofReal.mul
  unfold angularTraceIntegral
  apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
  simp only [surfaceTrace, sameSideVertexTraceRemainder]
  exact (continuous_twoGreenVertexTraceKernel _ _ (hG .retarded) (hG .advanced)).sub
    (continuous_const.mul ((continuous_twoGreenVertexTraceKernel _ _ (hG .retarded)
      (hG .retarded)).add (continuous_twoGreenVertexTraceKernel _ _ (hG .advanced) (hG .advanced))))

/-- Finite-cutoff polar momentum integral of the finite-`η` pair-indexed Středa surface response
before the Bastin/Středa trace prefactor and physical momentum-measure prefactor are attached. -/
def momentumIntegral
    (measured source : Fin 2)
    (e v m probeEnergy broadening disorderStrength hbar pMax : ℝ) [NeZero hbar]
    (hbroadening : broadening ≠ 0) (hdisorder : 0 ≤ disorderStrength) (hpMax : 0 ≤ pMax) : ℂ :=
  have _hi := intervalIntegrable_radialIntegrand measured source e v m probeEnergy broadening
    disorderStrength hbar pMax hbroadening hdisorder hpMax
  ∫ p in (0 : ℝ)..pMax,
    radialIntegrand measured source e v m p probeEnergy broadening disorderStrength hbar pMax

end

end QuantumTheory.Models.MassiveDirac.FiniteCutoffBornDyson
