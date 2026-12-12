import LeanCondensedMatter.Transport.Streda.TraceKernel
import LeanCondensedMatter.SecondQuantization.Fermionic.Thermal.FermiDirac
import Mathlib.Tactic.Ring

set_option linter.style.header false

/-!
# Retarded-advanced Fermi-surface trace channel

This module isolates the finite-dimensional two-Green trace block

```text
Tr[J_meas G_left Γ G_right]
```

that carries the retarded-advanced (RA) part of the Středa Fermi-surface response.  The supplied
Green operators and source vertex are kept independent, so downstream disorder approximations can
reuse this algebra without being identified with the exact clean resolvent.

For arbitrary measured/source vertices, the clean regularized Smrčka–Středa surface primitive trace
is exactly the RA block minus an explicit same-side RR/AA half-sum.  No same-side term is dropped,
and no disorder, zero-broadening, DC, or thermodynamic-limit claim is made here.
-/

namespace QuantumTheory
namespace Transport

noncomputable section

open ContinuousLinearMap
open scoped Topology

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [FiniteDimensional ℂ H]

/-- Finite-dimensional trace block with independently supplied left/right Green operators and
measured/source vertices.  This is the common RA and same-side trace block. -/
noncomputable def twoGreenVertexTraceKernel
    (measuredVertex leftGreen sourceVertex rightGreen : H →L[ℂ] H) : ℂ :=
  finiteDimensionalOperatorTrace
    (measuredVertex * leftGreen * sourceVertex * rightGreen)

/-- Explicit same-side half-sum accompanying the RA block for arbitrary measured/source vertices.
The advanced term retains the current order produced directly by the Smrčka–Středa surface factor. -/
noncomputable def sameSideVertexTraceRemainder
    (measuredVertex sourceVertex retardedGreen advancedGreen : H →L[ℂ] H) : ℂ :=
  (1 / 2 : ℂ) *
    (twoGreenVertexTraceKernel measuredVertex retardedGreen sourceVertex retardedGreen +
      twoGreenVertexTraceKernel sourceVertex advancedGreen measuredVertex advancedGreen)

/-- Supplied-Green Středa surface trace kernel.  This is only the finite-dimensional trace algebra
`RA - same-side`; downstream approximations decide which Green operators and source vertex to
supply. -/
noncomputable def suppliedGreenStredaSurfacePrimitiveTraceKernel
    (measuredVertex retardedGreen sourceVertex advancedGreen : H →L[ℂ] H) : ℂ :=
  twoGreenVertexTraceKernel
      measuredVertex retardedGreen sourceVertex advancedGreen -
    sameSideVertexTraceRemainder
      measuredVertex sourceVertex retardedGreen advancedGreen

/-- For arbitrary current vertices, the clean regularized Středa surface primitive is exactly the
supplied-Green `RA - RR/AA` trace kernel evaluated on the canonical resolvents. -/
theorem regularizedStredaSurfacePrimitiveTrace_eq_suppliedGreen
    (hamiltonian measuredVertex sourceVertex : H →L[ℂ] H)
    (energy broadening : ℝ) :
    regularizedStredaSurfacePrimitiveTrace
        hamiltonian measuredVertex sourceVertex energy broadening =
      suppliedGreenStredaSurfacePrimitiveTraceKernel
        measuredVertex
        (retardedResolvent hamiltonian energy broadening)
        sourceVertex
        (advancedResolvent hamiltonian energy broadening) := by
  let R : H →L[ℂ] H := retardedResolvent hamiltonian energy broadening
  let A : H →L[ℂ] H := advancedResolvent hamiltonian energy broadening
  have hcyclic :
      finiteDimensionalOperatorTrace (sourceVertex * A * measuredVertex * R) =
        finiteDimensionalOperatorTrace (measuredVertex * R * sourceVertex * A) := by
    simpa [mul_assoc] using
      (finiteDimensionalOperatorTrace_mul_comm
        (H := H) (sourceVertex * A) (measuredVertex * R))
  have hexpand :
      (measuredVertex * R * sourceVertex - sourceVertex * A * measuredVertex) * (R - A) =
        measuredVertex * R * sourceVertex * R - measuredVertex * R * sourceVertex * A -
          sourceVertex * A * measuredVertex * R + sourceVertex * A * measuredVertex * A := by
    noncomm_ring
  unfold regularizedStredaSurfacePrimitiveTrace
    regularizedStredaSurfacePrimitiveOperator smrckaStredaSurfaceFactor
    retardedAdvancedResolventDifference suppliedGreenStredaSurfacePrimitiveTraceKernel
    sameSideVertexTraceRemainder twoGreenVertexTraceKernel
  change finiteDimensionalOperatorTrace
      ((-(1 / 2 : ℂ)) •
        ((measuredVertex * R * sourceVertex - sourceVertex * A * measuredVertex) * (R - A))) = _
  rw [hexpand]
  simp only [map_smul, map_add, map_sub]
  rw [hcyclic]
  ring

/-- Equal-side Green traces are invariant under exchange of the measured
and source vertices by cyclicity, without requiring self-adjoint vertices. -/
theorem twoGreenVertexTraceKernel_sameSide_swap
    (X Y G : H →L[ℂ] H) :
    twoGreenVertexTraceKernel X G Y G =
      twoGreenVertexTraceKernel Y G X G := by
  unfold twoGreenVertexTraceKernel
  simpa only [mul_assoc] using
    (finiteDimensionalOperatorTrace_mul_comm (H := H) (X * G) (Y * G))

/-- The RR/AA remainder is symmetric in the ordered vertices. -/
theorem sameSideVertexTraceRemainder_swap
    (X Y R A : H →L[ℂ] H) :
    sameSideVertexTraceRemainder X Y R A =
      sameSideVertexTraceRemainder Y X R A := by
  unfold sameSideVertexTraceRemainder
  rw [twoGreenVertexTraceKernel_sameSide_swap X Y R,
    twoGreenVertexTraceKernel_sameSide_swap Y X A]

/-- Antisymmetrizing the conventional I primitive cancels RR and AA exactly,
leaving the antisymmetric RA trace. This is the overlap part of the Středa
split, not the full antisymmetric response: the conventional II contribution
must still be included. -/
theorem suppliedGreenStredaSurfacePrimitiveTraceKernel_antisymm
    (X Y R A : H →L[ℂ] H) :
    (suppliedGreenStredaSurfacePrimitiveTraceKernel X R Y A -
      suppliedGreenStredaSurfacePrimitiveTraceKernel Y R X A) / 2 =
      (twoGreenVertexTraceKernel X R Y A -
        twoGreenVertexTraceKernel Y R X A) / 2 := by
  unfold suppliedGreenStredaSurfacePrimitiveTraceKernel
  rw [sameSideVertexTraceRemainder_swap X Y R A]
  ring

/-- At fixed positive broadening, an integrable RA trace kernel has the
Fermi-energy value as its low-temperature limit. Continuity follows from the
canonical resolvents, rather than being a separate hypothesis. Integrability
over the full energy axis is explicit; no uniform-in-broadening limit,
same-side or sea truncation is asserted. -/
theorem tendsto_integral_neg_deriv_fermiDiracOccupation_RA
    [CompleteSpace H] (hamiltonian : H →L[ℂ] H)
    (hself : IsSelfAdjoint hamiltonian)
    (X Y : H →L[ℂ] H) (broadening μ : ℝ)
    (hbroadening : 0 < broadening)
    (hk : MeasureTheory.Integrable (fun E : ℝ =>
      twoGreenVertexTraceKernel X (retardedResolvent hamiltonian E broadening)
        Y (advancedResolvent hamiltonian E broadening))) :
    Filter.Tendsto (fun β : ℝ => ∫ E : ℝ,
      ((-deriv (SecondQuantization.Fermionic.fermiDiracOccupation (fun x : ℝ => x) β) (E - μ) : ℝ) : ℂ) *
        twoGreenVertexTraceKernel X (retardedResolvent hamiltonian E broadening)
          Y (advancedResolvent hamiltonian E broadening))
      Filter.atTop (𝓝 (twoGreenVertexTraceKernel X
        (retardedResolvent hamiltonian μ broadening) Y
        (advancedResolvent hamiltonian μ broadening))) := by
  let R (E : ℝ) := retardedResolvent hamiltonian E broadening
  let A (E : ℝ) := advancedResolvent hamiltonian E broadening
  let K (E : ℝ) := twoGreenVertexTraceKernel X (R E) Y (A E)
  have hR : Continuous R := by
    simpa [R, retardedResolvent] using
      continuous_resolvent_spectralParameterOfRegulator_energy hamiltonian
        hself broadening hbroadening.ne'
  have hA : Continuous A := by
    simpa [A, advancedResolvent] using
      continuous_resolvent_spectralParameterOfRegulator_energy hamiltonian
        hself (-broadening) (neg_ne_zero.mpr hbroadening.ne')
  have hK : Continuous K := by
    unfold K twoGreenVertexTraceKernel
    exact (finiteDimensionalOperatorTrace (H := H)).continuous.comp
      (((continuous_const.mul hR).mul continuous_const).mul hA)
  simpa only [Complex.real_smul] using
    (SecondQuantization.Fermionic.tendsto_integral_neg_deriv_fermiDiracOccupation_smul
      μ K hk hK.continuousAt)

end
end Transport
end QuantumTheory
