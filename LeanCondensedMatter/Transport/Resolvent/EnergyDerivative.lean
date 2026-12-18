import LeanCondensedMatter.Transport.Resolvent.Basic
import Mathlib.Analysis.Complex.RealDeriv

set_option linter.style.header false

/-!
# Real-energy derivatives of signed-regulator resolvents

The representation-independent holomorphic identity

```text
dG(z) / dz = -G(z)^2
```

is owned by `OperatorTheory.Spectral.Resolvent`. The Středa energy integral instead
differentiates real-energy paths at fixed imaginary regulator. This module records that the
signed-regulator spectral parameter `E ↦ E + iγ` has derivative one and proves the corresponding
resolvent derivative for arbitrary nonzero `γ`; see the derivative rule
[after Eq. (A10) of Crépieux–Bruno](https://arxiv.org/pdf/cond-mat/0101376#page=12).
Energy continuity is stated for a spectral side with nonzero signed width.

The result remains dimension-independent and contains no trace, conductivity, zero-broadening,
or thermodynamic-limit statement.
-/

namespace QuantumTheory.Transport

noncomputable section

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- A resolvent at fixed nonzero signed regulator differentiates to minus its square along the real
energy axis. -/
theorem hasDerivAt_resolvent_spectralParameterOfRegulator_energy
    (hamiltonian : H →L[ℂ] H) (hself : IsSelfAdjoint hamiltonian)
    (energy regulator : ℝ) (hregulator : regulator ≠ 0) :
    HasDerivAt
      (fun x : ℝ => resolvent hamiltonian (spectralParameterOfRegulator x regulator))
      (-(resolvent hamiltonian (spectralParameterOfRegulator energy regulator)) ^ 2)
      energy := by
  have hz := spectrum.notMem_iff.mp
    (spectralParameterOfRegulator_not_mem_spectrum hamiltonian hself energy regulator hregulator)
  have hpath : HasDerivAt (fun x : ℝ => spectralParameterOfRegulator x regulator)
      (1 : ℂ) energy := by
    simpa only [spectralParameterOfRegulator, Complex.ofRealCLM_apply, Complex.ofReal_one] using
      (Complex.ofRealCLM.hasDerivAt (x := energy)).add_const ((regulator : ℂ) * Complex.I)
  simpa only [one_smul, Function.comp_def] using
    HasDerivAt.scomp (𝕜 := ℝ) (𝕜' := ℂ) (F := H →L[ℂ] H) energy
      (spectrum.hasDerivAt_resolvent_const_left hz) hpath

/-- At fixed nonzero signed broadening, either spectral side is continuous in real energy. -/
theorem continuous_spectralResolvent_energy
    (side : SpectralSide) (hamiltonian : H →L[ℂ] H) (hself : IsSelfAdjoint hamiltonian)
    (broadening : ℝ) (hη : broadening ≠ 0) :
    Continuous (fun E : ℝ => spectralResolvent side hamiltonian E broadening) :=
  continuous_iff_continuousAt.mpr fun E =>
    (hasDerivAt_resolvent_spectralParameterOfRegulator_energy hamiltonian hself
      E (side.regulator broadening) (side.regulator_ne_zero hη)).continuousAt

end

end QuantumTheory.Transport
