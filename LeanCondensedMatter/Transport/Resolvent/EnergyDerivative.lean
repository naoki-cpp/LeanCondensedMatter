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
resolvent derivative and continuity directly for arbitrary nonzero `γ`. Physical retarded and
advanced consumers specialize `γ` at their use sites.

The result remains dimension-independent and contains no trace, conductivity, zero-broadening,
or thermodynamic-limit statement.
-/

namespace QuantumTheory.Transport

noncomputable section

/-- The real-energy chain rule for a resolvent in a complex Banach algebra. -/
private theorem hasDerivAt_resolvent_realEnergy {A : Type*}
    [NormedRing A] [NormedAlgebra ℂ A] [CompleteSpace A]
    [NormedSpace ℝ A] [IsScalarTower ℝ ℂ A]
    (a : A) (energy regulator : ℝ)
    (hz : spectralParameterOfRegulator energy regulator ∈ resolventSet ℂ a) :
    HasDerivAt
      (fun x : ℝ => resolvent a (spectralParameterOfRegulator x regulator))
      (-(resolvent a (spectralParameterOfRegulator energy regulator)) ^ 2)
      energy := by
  have hparameter :
      HasDerivAt (fun x : ℝ => spectralParameterOfRegulator x regulator)
        (1 : ℂ) energy := by
    simpa only [spectralParameterOfRegulator, Complex.ofRealCLM_apply, Complex.ofReal_one] using
      (Complex.ofRealCLM.hasDerivAt (x := energy)).add_const ((regulator : ℂ) * Complex.I)
  simpa only [one_smul] using
    (HasDerivAt.scomp (𝕜 := ℝ) (𝕜' := ℂ) (F := A) energy
      (spectrum.hasDerivAt_resolvent_const_left hz) hparameter)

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
  apply hasDerivAt_resolvent_realEnergy (A := H →L[ℂ] H)
  exact spectrum.notMem_iff.mp
    (QuantumTheory.not_mem_spectrum_of_isSelfAdjoint_of_im_ne_zero
      hamiltonian hself (spectralParameterOfRegulator energy regulator)
      (by rw [spectralParameterOfRegulator_im]; exact hregulator))

/-- At fixed nonzero signed regulator, the resolvent is continuous along the real-energy axis. -/
theorem continuous_resolvent_spectralParameterOfRegulator_energy
    (hamiltonian : H →L[ℂ] H) (hself : IsSelfAdjoint hamiltonian)
    (regulator : ℝ) (hregulator : regulator ≠ 0) :
    Continuous (fun energy : ℝ =>
      resolvent hamiltonian (spectralParameterOfRegulator energy regulator)) := by
  rw [continuous_iff_continuousAt]
  intro energy
  exact
    (hasDerivAt_resolvent_spectralParameterOfRegulator_energy
      hamiltonian hself energy regulator hregulator).continuousAt

end

end QuantumTheory.Transport
