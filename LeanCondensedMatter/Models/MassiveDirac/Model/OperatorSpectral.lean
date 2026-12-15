import LeanCondensedMatter.Math.OperatorAlgebra.FiniteTrace
import Mathlib.RingTheory.Idempotents
import LeanCondensedMatter.QuantumTheory.TwoBand
import LeanCondensedMatter.Models.MassiveDirac.Model.Operator
import LeanCondensedMatter.Models.MassiveDirac.Model.Spectral
import LeanCondensedMatter.Transport.Resolvent.Spectral

set_option linter.style.header false

/-!
# Bounded-operator spectral resolvent of the massive-Dirac model

The massive-Dirac model has explicit gauge-independent rank-one band projectors `P₋` and `P₊`.
This module transports those projectors to the bounded-operator realization and connects them to the
generic transport resolvent, without choosing eigenvectors or introducing a response formalism.

Away from the band degeneracy,

```text
G(z) = ∑ₙ (z - Eₙ)⁻¹ Pₙ
```

is the finite spectral expansion. This module owns the model projectors and their Hamiltonian
action; general finite-sum and resolvent identities live upstream in Analysis and Transport.
Kubo–Bastin, Středa, propagator, and disorder consumers remain downstream.
-/

namespace QuantumTheory.Models.MassiveDirac

noncomputable section

open QuantumTheory.Transport QuantumTheory.TwoBand

open ContinuousLinearMap

/-- A massive-Dirac band projector transported to the bounded-operator representation used by the
transport stack. -/
noncomputable def bandProjectorOperator (band : TwoBand) (v m px py : ℝ) :
    DiracHilbert →L[ℂ] DiracHilbert :=
  (Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ)) (bandProjector band v m px py)

/-- Every band projector is a nonzero bounded operator. -/
theorem bandProjectorOperator_ne_zero (band : TwoBand) (v m px py : ℝ) :
    bandProjectorOperator band v m px py ≠ 0 := by
  intro hzero
  have htrace := congrArg (finiteDimensionalOperatorTrace (H := DiracHilbert)) hzero
  simp only [bandProjectorOperator, finiteDimensionalOperatorTrace_toEuclideanCLM, trace_bandProjector, map_zero,
    one_ne_zero] at htrace

/-- The bounded-operator projectors inherit the complete orthogonal family
from the matrix realization under the algebra equivalence. -/
theorem bandProjectorOperator_completeOrthogonalIdempotents
    (v m px py : ℝ) (hE : energy v m px py ≠ 0) :
    CompleteOrthogonalIdempotents
      (fun band : TwoBand => bandProjectorOperator band v m px py) := by
  exact (bandProjector_completeOrthogonalIdempotents v m px py hE).map
    (Matrix.toEuclideanCLM : Matrix2 ≃⋆ₐ[ℂ] (DiracHilbert →L[ℂ] DiracHilbert)).toRingEquiv.toRingHom

/-- The Hamiltonian acts on each operator projector with its band energy. -/
theorem hamiltonianOperator_mul_bandProjectorOperator
    (band : TwoBand) (v m px py : ℝ) (hE : energy v m px py ≠ 0) :
    hamiltonianOperator v m px py * bandProjectorOperator band v m px py =
      (((bandEnergy band v m px py : ℝ) : ℂ)) •
        bandProjectorOperator band v m px py := by
  unfold hamiltonianOperator bandProjectorOperator
  rw [← map_mul, hamiltonian_mul_bandProjector band v m px py hE, map_smul]

/-- Ordered current trace `Tr(P_target j_μ P_source j_ν)`. -/
noncomputable def bandCurrentBlockTrace
    (μ ν : Fin 2) (target source : TwoBand) (e v m px py : ℝ) : ℂ :=
  Algebra.projectorBlockTrace (finiteDimensionalOperatorTrace (H := DiracHilbert))
    (bandProjectorOperator target v m px py) (currentOperator μ e v)
    (bandProjectorOperator source v m px py) (currentOperator ν e v)

/-- Cyclicity exchanges band and current order together. -/
theorem bandCurrentBlockTrace_swap
    (μ ν : Fin 2) (target source : TwoBand) (e v m px py : ℝ) :
    bandCurrentBlockTrace μ ν target source e v m px py =
      bandCurrentBlockTrace ν μ source target e v m px py :=
  Algebra.projectorBlockTrace_swap _ finiteDimensionalOperatorTrace_mul_comm _ _ _ _

/-- An opposite-band ordered current block is exactly `e²` times the gauge-independent force-matrix
numerator. -/
theorem currentBandBlockTrace_interband_eq_chargeSq_forceMatrixTraceNumerator
    (μ ν : Fin 2) (band : TwoBand) (e v m px py : ℝ) :
    bandCurrentBlockTrace μ ν (oppositeBand band) band e v m px py =
      (((e ^ 2 : ℝ) : ℂ)) * Algebra.projectorBlockTrace Matrix.trace
        (bandProjector (oppositeBand band) v m px py) (velocity μ v)
        (bandProjector band v m px py) (velocity ν v) := by
  unfold bandCurrentBlockTrace Algebra.projectorBlockTrace bandProjectorOperator currentOperator current
  rw [← map_mul, ← map_mul, ← map_mul, finiteDimensionalOperatorTrace_toEuclideanCLM]
  simp only [mul_smul_comm, smul_mul_assoc, smul_smul, Matrix.trace_smul, smul_eq_mul,
    Complex.ofReal_pow, Complex.ofReal_neg]
  ring

end

end QuantumTheory.Models.MassiveDirac
