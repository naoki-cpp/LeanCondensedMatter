import LeanCondensedMatter.SecondQuantization.Fermionic.Thermal.FermiDirac
import LeanCondensedMatter.Transport.Streda.RetardedAdvanced

set_option linter.style.header false

/-!
# Low-temperature fermionic Fermi-surface response

Apply the free-fermion thermal localization theorem to the statistics-independent
retarded-advanced trace. The fixed positive broadening is kept separate from
the low-temperature limit; neither same-side nor sea contributions are omitted
by this theorem.
-/

namespace SecondQuantization.Fermionic.Transport

open QuantumTheory.Transport ContinuousLinearMap
open scoped Topology

noncomputable section

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [FiniteDimensional ℂ H]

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
      ((-deriv (SecondQuantization.Common.thermalOccupation .fermion (fun x : ℝ => x) β) (E - μ) : ℝ) : ℂ) *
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
end SecondQuantization.Fermionic.Transport
