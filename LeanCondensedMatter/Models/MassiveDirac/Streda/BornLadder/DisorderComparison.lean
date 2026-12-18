import LeanCondensedMatter.Models.MassiveDirac.Streda.BornLadder.TraceBridge
import LeanCondensedMatter.Transport.Disorder.TwoGreenTrace

set_option linter.style.header false

/-!
# Exact finite disorder versus the massive-Dirac Born-Dyson RA surface candidate

This comparison uses an *arbitrary* exact finite disorder ensemble on the Dirac Hilbert space
and the pointwise finite-cutoff Born-Dyson propagators and RA ladder vertex. For the massive-Dirac
RA trace and the ladder approximation, compare [Ado et al., Eq. (2) and Eqs. (9)–(11)](https://arxiv.org/pdf/1504.03658#page=2).

It exposes the difference between the exact ensemble-averaged two-Green RA trace and the
model's RA-dressed/bare-same-side surface trace. There are three independent residuals:
left/right mean-Green mismatch, connected two-Green vertex mismatch, and the bare same-side
RR/AA remainder. No smallness of these residuals is assumed. The finite ensemble is not
identified with the continuum scalar impurity law or a self-consistent Born closure.

This is pointwise in momentum and regulated energy. No conductivity, Fermi-sea, contact,
momentum integration, or weak-disorder/zero-broadening limit is identified.
-/

namespace QuantumTheory.Models.MassiveDirac

noncomputable section

open QuantumTheory.Transport

variable {Ω : Type*} [Fintype Ω]
variable (ensemble : FiniteDisorderEnsemble (H := DiracHilbert) (Ω := Ω))

/-- Exact pointwise difference from the model's RA-dressed, bare-same-side Středa surface
candidate. The last term is the explicitly retained same-side remainder, not an additional
vertex correction. The remaining trace isolates independent one-particle and connected
two-particle approximation errors without assuming their smallness. -/
theorem averagedTwoGreenTrace_sub_bornDysonSurface_eq_residuals
    (measured source : Fin 2)
    (e v m px py probeEnergy broadening disorderStrength hbar pMax : ℝ) :
    let measuredCurrent := currentOperator measured e v
    let sourceCurrent := currentOperator source e v
    let retarded := finiteCutoffContinuumBornDysonGreenOperator
      .retarded v m px py probeEnergy broadening disorderStrength hbar pMax
    let advanced := finiteCutoffContinuumBornDysonGreenOperator
      .advanced v m px py probeEnergy broadening disorderStrength hbar pMax
    let dressed := finiteCutoffContinuumBornDysonRetardedAdvancedDressedSourceCurrentOperator
      source e v m probeEnergy broadening disorderStrength hbar pMax
    ensemble.averagedTwoGreenVertexTraceKernelOfRegulators
        probeEnergy broadening probeEnergy (-broadening)
        measuredCurrent sourceCurrent -
      finiteCutoffContinuumBornDysonRetardedAdvancedDressedSurfaceTraceBridge
        measured source e v m px py probeEnergy broadening disorderStrength hbar pMax =
      ContinuousLinearMap.finiteDimensionalOperatorTrace
        (measuredCurrent *
          ((ensemble.averagedGreenOfRegulator probeEnergy broadening -
              retarded) * sourceCurrent *
                ensemble.averagedGreenOfRegulator probeEnergy (-broadening) +
            retarded * sourceCurrent *
              (ensemble.averagedGreenOfRegulator probeEnergy (-broadening) - advanced) +
            ensemble.connectedTwoGreenInsertionOfRegulators
              probeEnergy broadening probeEnergy (-broadening) sourceCurrent -
            retarded * (dressed - sourceCurrent) * advanced)) +
      sameSideVertexTraceRemainder measuredCurrent sourceCurrent retarded advanced := by
  intro measuredCurrent sourceCurrent retarded advanced dressed
  change _ - (twoGreenVertexTraceKernel measuredCurrent retarded dressed advanced -
    sameSideVertexTraceRemainder measuredCurrent sourceCurrent retarded advanced) = _
  rw [sub_sub_eq_add_sub, add_sub_right_comm,
    ensemble.averagedTwoGreenVertexTraceKernelOfRegulators_sub_dressed_eq]

/-- In the two-component massive-Dirac Hilbert space, the exact disorder-connected
Hall-current trace (x-measured, y-sourced) is quadratically bounded at opposite nonzero
signed regulators. The factor two is the physical orbital/spinor-space dimension, not a
momentum-volume normalization. The comparator uses *exact mean* propagators, not supplied
Born-Dyson Green operators or dressed vertices. -/
theorem norm_averagedHallCurrentTrace_sub_meanProduct_le_uniformPotential_sq
    (e v energy broadening potentialBound : ℝ)
    (hbroadening : broadening ≠ 0)
    (hpotential : ∀ ω, ‖(ensemble.impurityPotential ω).1‖ ≤ potentialBound) :
    ‖ensemble.averagedTwoGreenVertexTraceKernelOfRegulators
        energy broadening energy (-broadening)
        (currentOperator 0 e v) (currentOperator 1 e v) -
      twoGreenVertexTraceKernel (currentOperator 0 e v)
        (ensemble.averagedGreenOfRegulator energy broadening)
        (currentOperator 1 e v)
        (ensemble.averagedGreenOfRegulator energy (-broadening))‖ ≤
      (2 * ‖currentOperator 0 e v‖) *
        (((|broadening|⁻¹) ^ 2 * potentialBound) *
          ‖currentOperator 1 e v‖ *
          ((|broadening|⁻¹) ^ 2 * potentialBound)) := by
  have hrank : Module.finrank ℂ DiracHilbert = 2 := by
    simp [DiracHilbert]
  have hboundTrace :=
    ensemble.norm_averagedTwoGreenTrace_sub_meanProduct_le_uniformPotential_sq
      energy broadening energy (-broadening) hbroadening
      (by simpa using hbroadening)
      (currentOperator 0 e v) (currentOperator 1 e v)
      potentialBound hpotential
  simpa only [hrank, Nat.cast_ofNat, abs_neg] using hboundTrace


/-- Explicit pointwise error bound for the exact finite-ensemble massive-Dirac two-Green
trace versus the finite-cutoff Born–Dyson dressed RA, bare-same-side Středa *candidate*.

The terms are respectively the mean retarded propagator mismatch, mean advanced mismatch,
the exact connected insertion minus the supplied ladder dressing, and the RR/AA same-side
contribution. None is silently discarded or assumed small. This is not a full Hall
conductivity estimate. -/
theorem norm_averagedTwoGreenTrace_sub_bornDysonSurface_le_residuals
    (measured source : Fin 2)
    (e v m px py probeEnergy broadening disorderStrength hbar pMax : ℝ)
    (hbroadening : broadening ≠ 0) :
    let measuredCurrent := currentOperator measured e v
    let sourceCurrent := currentOperator source e v
    let retarded := finiteCutoffContinuumBornDysonGreenOperator
      .retarded v m px py probeEnergy broadening disorderStrength hbar pMax
    let advanced := finiteCutoffContinuumBornDysonGreenOperator
      .advanced v m px py probeEnergy broadening disorderStrength hbar pMax
    let dressed := finiteCutoffContinuumBornDysonRetardedAdvancedDressedSourceCurrentOperator
      source e v m probeEnergy broadening disorderStrength hbar pMax
    ‖ensemble.averagedTwoGreenVertexTraceKernelOfRegulators
        probeEnergy broadening probeEnergy (-broadening)
        measuredCurrent sourceCurrent -
      finiteCutoffContinuumBornDysonRetardedAdvancedDressedSurfaceTraceBridge
        measured source e v m px py probeEnergy broadening disorderStrength hbar pMax‖ ≤
      (2 * ‖measuredCurrent‖) *
        (‖ensemble.averagedGreenOfRegulator probeEnergy broadening - retarded‖ *
            ‖sourceCurrent‖ * |broadening|⁻¹ +
          ‖retarded‖ * ‖sourceCurrent‖ *
            ‖ensemble.averagedGreenOfRegulator probeEnergy (-broadening) - advanced‖ +
          ‖ensemble.connectedTwoGreenInsertionOfRegulators
                probeEnergy broadening probeEnergy (-broadening) sourceCurrent -
              retarded * (dressed - sourceCurrent) * advanced‖) +
        ‖sameSideVertexTraceRemainder measuredCurrent sourceCurrent retarded advanced‖ := by
  intro measuredCurrent sourceCurrent retarded advanced dressed
  change ‖_ - (twoGreenVertexTraceKernel measuredCurrent retarded dressed advanced -
    sameSideVertexTraceRemainder measuredCurrent sourceCurrent retarded advanced)‖ ≤ _
  rw [sub_sub_eq_add_sub, add_sub_right_comm]
  refine (norm_add_le _ _).trans (add_le_add ?_ le_rfl)
  simpa only [DiracHilbert, finrank_euclideanSpace_fin, Nat.cast_ofNat, abs_neg] using
    ensemble.norm_averagedTwoGreenTrace_sub_dressed_le_residuals
      probeEnergy broadening probeEnergy (-broadening) (neg_ne_zero.mpr hbroadening)
      measuredCurrent sourceCurrent retarded dressed advanced

end

end QuantumTheory.Models.MassiveDirac
