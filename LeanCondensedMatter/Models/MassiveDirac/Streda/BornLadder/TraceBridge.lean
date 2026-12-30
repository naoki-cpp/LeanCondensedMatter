import LeanCondensedMatter.Models.MassiveDirac.Disorder.Vertex.BornDyson.DressedCurrent
import LeanCondensedMatter.Transport.Streda.RetardedAdvanced

set_option linter.style.header false

/-!
# Finite-broadening Born-Dyson RA-dressed Středa surface bridge

The measured current is bare. Only the retarded–advanced block uses the solved
vertex. The RR/AA remainder keeps its bare source current because the ladder
equation is solved only for RA. In-plane rotation fixes the two source columns:

```text
Γₓᴿᴬ =  α σₓ + β σᵧ,
Γᵧᴿᴬ = -β σₓ + α σᵧ,
```

The expression is total. Interpreting the solved coefficients as the physical
fixed point requires a regular ladder. Momentum integration and conductivity
normalization are downstream.
-/

namespace QuantumTheory.Models.MassiveDirac.FiniteCutoffBornDyson

noncomputable section

open QuantumTheory.Transport

/-- Pointwise Středa trace with an RA-dressed source and bare same-side currents. -/
def surfaceTrace
    (measured source : Fin 2)
    (e v m px py probeEnergy broadening disorderStrength hbar pMax : ℝ) [NeZero hbar] : ℂ :=
  let G (s : SpectralSide) := finiteCutoffContinuumBornDysonGreenOperator
    s v m px py probeEnergy broadening disorderStrength hbar pMax
  let X := currentOperator measured e v
  let dressed := finiteCutoffContinuumBornDysonRetardedAdvancedDressedSourceCurrentOperator
    source e v m probeEnergy broadening disorderStrength hbar pMax
  twoGreenVertexTraceKernel X (G .retarded) dressed (G .advanced) -
    sameSideVertexTraceRemainder X (currentOperator source e v) (G .retarded) (G .advanced)

/-- At positive broadening the zero-disorder trace is the clean Středa surface primitive. -/
theorem surfaceTrace_zero_disorder
    (measured source : Fin 2)
    (e v m px py probeEnergy broadening hbar pMax : ℝ) [NeZero hbar]
    (hbroadening : 0 < broadening) :
    surfaceTrace
        measured source e v m px py probeEnergy broadening 0 hbar pMax =
      regularizedStredaSurfacePrimitiveTrace
        (hamiltonianOperator v m px py)
        (currentOperator measured e v)
        (currentOperator source e v)
        probeEnergy broadening := by
  rw [regularizedStredaSurfacePrimitiveTrace_eq_suppliedGreen]
  simp only [surfaceTrace, suppliedGreenStredaIPrimitiveTraceKernel,
    finiteCutoffContinuumBornDysonRetardedAdvancedDressedSourceCurrentOperator_zero_disorder,
    finiteCutoffContinuumBornDysonGreenOperator_zero_disorder _ _ _ _ _ _ _ _ _ hbroadening.ne']
  have hret :
      retardedResolvent (hamiltonianOperator v m px py) probeEnergy broadening =
        pauliGreenOperator .retarded v m px py probeEnergy broadening hbroadening.ne' := by
    simpa [retardedResolvent, pauliGreenOperator] using
      resolvent_spectralParameterOfRegulator_eq_pauliGreenOperatorOfRegulator
        v m px py probeEnergy broadening (ne_of_gt hbroadening)
  have hadv :
      advancedResolvent (hamiltonianOperator v m px py) probeEnergy broadening =
        pauliGreenOperator .advanced v m px py probeEnergy broadening hbroadening.ne' := by
    simpa [advancedResolvent, pauliGreenOperator] using
      resolvent_spectralParameterOfRegulator_eq_pauliGreenOperatorOfRegulator
        v m px py probeEnergy (-broadening)
        (neg_ne_zero.mpr (ne_of_gt hbroadening))
  rw [← hret, ← hadv]

end

end QuantumTheory.Models.MassiveDirac.FiniteCutoffBornDyson
