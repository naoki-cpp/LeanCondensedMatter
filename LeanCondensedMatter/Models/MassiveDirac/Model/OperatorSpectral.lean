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

open QuantumTheory.Transport

open ContinuousLinearMap

/-- A massive-Dirac band projector transported to the bounded-operator representation used by the
transport stack. -/
noncomputable def bandProjectorOperator (band : TwoBand) (v m px py : ℝ) :
    DiracHilbert →L[ℂ] DiracHilbert :=
  matrixOperator (bandProjector band v m px py)

/-- Every band projector is a nonzero bounded operator. -/
theorem bandProjectorOperator_ne_zero (band : TwoBand) (v m px py : ℝ) :
    bandProjectorOperator band v m px py ≠ 0 := by
  intro hzero
  have htrace := congrArg (finiteDimensionalOperatorTrace (H := DiracHilbert)) hzero
  simp only [bandProjectorOperator, matrixOperator,
    finiteDimensionalOperatorTrace_toEuclideanCLM, trace_bandProjector, map_zero,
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
  unfold hamiltonianOperator bandProjectorOperator matrixOperator
  rw [← map_mul, hamiltonian_mul_bandProjector band v m px py hE, map_smul]

end

end QuantumTheory.Models.MassiveDirac
