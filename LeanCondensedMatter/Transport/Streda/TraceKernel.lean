import LeanCondensedMatter.Math.OperatorAlgebra.FiniteTrace
import LeanCondensedMatter.Transport.Streda.OperatorKernel
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Tactic.Ring

set_option linter.style.header false

/-!
# Finite-dimensional trace kernels for the regularized Středa split

The operator-valued kernels in `Streda.OperatorKernel` become the scalar energy kernels used by a
finite Kubo–Bastin formula only after applying the ordinary finite-dimensional trace owned by
`OperatorAlgebra.FiniteTrace`. This module applies that generic trace primitive to the Středa
operator kernels and proves that:

* differentiation of the real-energy Středa operator path descends through the trace;
* the traced surface primitive has the traced operator derivative;
* the independently defined conventional II kernel gives the exact traced Bastin split and is
  antisymmetric under exchanging the current vertices;
* the Bonbien–Manchon overlap and sea expressions are the antisymmetric
  projections of the conventional I primitive and the Bastin trace; and
* the traced derivative and conventional II kernel are continuous at positive broadening.

No occupation integral or identification with the finite-frequency response from the field layer
is made here. Zero broadening, DC, disorder, trace per unit volume, magnetic derivatives, and the
thermodynamic limit remain outside this module.
-/

namespace QuantumTheory.Transport

noncomputable section

open ContinuousLinearMap

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [FiniteDimensional ℂ H]

/-- Scalar trace of the regularized Středa surface primitive. -/
noncomputable def regularizedStredaSurfacePrimitiveTrace
    (hamiltonian current₁ current₂ : H →L[ℂ] H)
    (energy broadening : ℝ) : ℂ :=
  finiteDimensionalOperatorTrace (H := H)
    (regularizedStredaSurfacePrimitiveOperator
      hamiltonian current₁ current₂ energy broadening)

/-- Scalar trace of the exact derivative of the regularized Středa surface primitive. -/
noncomputable def regularizedStredaSurfacePrimitiveTraceDerivative
    (hamiltonian current₁ current₂ : H →L[ℂ] H)
    (energy broadening : ℝ) : ℂ :=
  finiteDimensionalOperatorTrace (H := H)
    (regularizedStredaSurfacePrimitiveOperatorDerivative
      hamiltonian current₁ current₂ energy broadening)

/-- Scalar ordinary-trace form of the canonical static regularized Bastin integrand. -/
noncomputable def regularizedBastinTraceIntegrand
    (hamiltonian current₁ current₂ : H →L[ℂ] H)
    (energy broadening : ℝ) : ℂ :=
  finiteDimensionalOperatorTrace (H := H)
    (regularizedBastinOperatorIntegrand
      hamiltonian current₁ current₂ energy broadening)

/-- The adjoint of the ordered Bastin trace adjoints each vertex and exchanges the
adjointed propagators. Cyclicity restores the product order after taking adjoints. -/
theorem star_trace_bastinOperatorKernelFromPropagators [CompleteSpace H]
    (X Y R A : H →L[ℂ] H) :
    star (finiteDimensionalOperatorTrace (bastinOperatorKernelFromPropagators X Y R A)) =
      finiteDimensionalOperatorTrace
        (bastinOperatorKernelFromPropagators (star X) (star Y) (star A) (star R)) := by
  rw [← finiteDimensionalOperatorTrace_star,
    bastinOperatorKernelFromPropagators_swap (star Y) (star X) (star R) (star A)]
  simp only [bastinOperatorKernelFromPropagators, star_mul, star_sub, star_pow]
  rw [finiteDimensionalOperatorTrace_mul_comm (star R - star A)]
  simp only [mul_assoc]

/-- At self-adjoint H, conjugation of the trace acts only on the two vertices.
See [Bonbien–Manchon, Eq. (5)](https://arxiv.org/pdf/2005.04678#page=2) and
[Appendix E after Eq. (E5)](https://arxiv.org/pdf/2202.05379#page=43) for the adjoint pairing.
This uses actual adjoint retarded/advanced sides, not independent propagators. -/
theorem star_regularizedBastinTraceIntegrand [CompleteSpace H]
    (hamiltonian : H →L[ℂ] H) (hH : IsSelfAdjoint hamiltonian)
    (J K : H →L[ℂ] H) (E η : ℝ) :
    star (regularizedBastinTraceIntegrand hamiltonian J K E η) =
      regularizedBastinTraceIntegrand hamiltonian (star J) (star K) E η := by
  unfold regularizedBastinTraceIntegrand regularizedBastinOperatorIntegrand
  rw [star_trace_bastinOperatorKernelFromPropagators]
  simp only [retardedResolvent, advancedResolvent, spectralResolvent_retarded_ofRegulator,
    spectralResolvent_advanced_ofRegulator, star_resolvent_spectralParameterOfRegulator _ hH,
    neg_neg]

/-- Flipping the sign of the regulator transposes the ordered vertices.
Consequently the permutation-symmetric and permutation-antisymmetric traces
are even and odd respectively. This is not reversal of a magnetic field. -/
theorem regularizedBastinTraceIntegrand_neg_broadening
    (hamiltonian J K : H →L[ℂ] H) (E η : ℝ) :
    regularizedBastinTraceIntegrand hamiltonian J K E (-η) =
      regularizedBastinTraceIntegrand hamiltonian K J E η := by
  have hr : retardedResolvent hamiltonian E (-η) = advancedResolvent hamiltonian E η := by
    simp [retardedResolvent, advancedResolvent]
  have ha : advancedResolvent hamiltonian E (-η) = retardedResolvent hamiltonian E η := by
    simp [retardedResolvent, advancedResolvent]
  unfold regularizedBastinTraceIntegrand regularizedBastinOperatorIntegrand
  rw [hr, ha, bastinOperatorKernelFromPropagators_swap K J]

/-- Conventional Smrčka–Středa II trace kernel at fixed broadening, with the common
`ℏ/(2π)` prefactor omitted. The current order follows the second integral of
Crépieux–Bruno, arXiv:cond-mat/0101376, Eq. (A10), with `R′ = -R²`, `A′ = -A²`.
It yields the residual of Bonbien–Manchon (arXiv:2005.04678v1), Eqs. (5)–(6);
their printed Eq. (7) interchanges the two currents in the advanced terms.
Conventional II is not the overlap-free sea contribution. -/
noncomputable def regularizedStredaIITraceKernel
    (hamiltonian current₁ current₂ : H →L[ℂ] H)
    (energy broadening : ℝ) : ℂ :=
  let R := retardedResolvent hamiltonian energy broadening
  let A := advancedResolvent hamiltonian energy broadening
  (1 / 2 : ℂ) *
    (finiteDimensionalOperatorTrace (H := H) (current₁ * R ^ 2 * current₂ * R) -
      finiteDimensionalOperatorTrace (H := H) (current₁ * R * current₂ * R ^ 2) +
      finiteDimensionalOperatorTrace (H := H) (current₁ * A * current₂ * A ^ 2) -
      finiteDimensionalOperatorTrace (H := H) (current₁ * A ^ 2 * current₂ * A))

private theorem trace_rotate (P Q U V : H →L[ℂ] H) :
    finiteDimensionalOperatorTrace (P * Q * U * V) =
      finiteDimensionalOperatorTrace (U * V * P * Q) :=
  Algebra.projectorBlockTrace_swap _ finiteDimensionalOperatorTrace_mul_comm P Q U V

/-- The independently defined conventional II trace kernel is exactly the residual after
subtracting the derivative of the scaled conventional I primitive from the Bastin trace.
The identity uses trace cyclicity and requires no zero-broadening limit. -/
theorem regularizedBastinTraceIntegrand_eq_surfaceDerivative_add_stredaII
    (hamiltonian current₁ current₂ : H →L[ℂ] H)
    (energy broadening : ℝ) :
    regularizedBastinTraceIntegrand hamiltonian current₁ current₂ energy broadening =
      regularizedStredaSurfacePrimitiveTraceDerivative
        hamiltonian current₁ current₂ energy broadening +
      regularizedStredaIITraceKernel hamiltonian current₁ current₂ energy broadening := by
  let R : H →L[ℂ] H := retardedResolvent hamiltonian energy broadening
  let A : H →L[ℂ] H := advancedResolvent hamiltonian energy broadening
  simp only [regularizedBastinTraceIntegrand, regularizedBastinOperatorIntegrand,
    bastinOperatorKernelFromPropagators, regularizedStredaSurfacePrimitiveTraceDerivative,
    regularizedStredaSurfacePrimitiveOperatorDerivative, smrckaStredaSurfaceFactorDerivative,
    regularizedStredaIITraceKernel, retardedAdvancedResolventDifference,
    retardedAdvancedResolventDifferenceDerivative, sub_mul, mul_sub, mul_neg, neg_mul,
    map_sub, map_add, map_neg, map_smul, smul_eq_mul]
  rw [trace_rotate current₂ (A ^ 2) current₁ R, trace_rotate current₂ A current₁ (R ^ 2),
    trace_rotate current₂ (A ^ 2) current₁ A, trace_rotate current₂ A current₁ (A ^ 2)]
  ring

/-- The conventional II trace kernel is antisymmetric in its current vertices. -/
theorem regularizedStredaIITraceKernel_swap
    (hamiltonian current₁ current₂ : H →L[ℂ] H)
    (energy broadening : ℝ) :
    regularizedStredaIITraceKernel hamiltonian current₁ current₂ energy broadening =
      -regularizedStredaIITraceKernel hamiltonian current₂ current₁ energy broadening := by
  let R : H →L[ℂ] H := retardedResolvent hamiltonian energy broadening
  let A : H →L[ℂ] H := advancedResolvent hamiltonian energy broadening
  dsimp only [regularizedStredaIITraceKernel]
  rw [trace_rotate current₁ (R ^ 2) current₂ R, trace_rotate current₁ R current₂ (R ^ 2),
    trace_rotate current₁ A current₂ (A ^ 2), trace_rotate current₁ (A ^ 2) current₂ A]
  ring

/-- Exchanging current vertices selects the sum of the two middle factors:
`R + A` for the overlap and `R² + A²` for the sea. No trace cyclicity is needed. -/
private theorem vertex_sub_swap {α : Type*} [Ring α] (X Y R A D : α) :
    (X * R * Y - Y * A * X) * D - (Y * R * X - X * A * Y) * D =
      (X * (R + A) * Y - Y * (R + A) * X) * D := by
  noncomm_ring

/-- The antisymmetric part of the conventional I primitive is the overlap primitive
of Bonbien–Manchon Eq. (11), with the integration-by-parts sign. -/
theorem regularizedStredaSurfacePrimitiveTrace_antisymm
    (hamiltonian X Y : H →L[ℂ] H) (energy broadening : ℝ) :
    (regularizedStredaSurfacePrimitiveTrace hamiltonian X Y energy broadening -
      regularizedStredaSurfacePrimitiveTrace hamiltonian Y X energy broadening) / 2 =
      -(1 / 4 : ℂ) * finiteDimensionalOperatorTrace
        ((X * (retardedResolvent hamiltonian energy broadening +
          advancedResolvent hamiltonian energy broadening) * Y -
          Y * (retardedResolvent hamiltonian energy broadening +
          advancedResolvent hamiltonian energy broadening) * X) *
          retardedAdvancedResolventDifference hamiltonian energy broadening) := by
  simp only [regularizedStredaSurfacePrimitiveTrace, regularizedStredaSurfacePrimitiveOperator,
    smrckaStredaSurfaceFactor, map_smul, smul_eq_mul]
  rw [← mul_sub, ← map_sub, vertex_sub_swap]
  ring

/-- The antisymmetric part of the Bastin trace is precisely the overlap-free sea kernel
of Bonbien–Manchon Eq. (10), with the common prefactor omitted. -/
theorem regularizedBastinTraceIntegrand_antisymm
    (hamiltonian X Y : H →L[ℂ] H) (energy broadening : ℝ) :
    (regularizedBastinTraceIntegrand hamiltonian X Y energy broadening -
      regularizedBastinTraceIntegrand hamiltonian Y X energy broadening) / 2 =
      (1 / 2 : ℂ) * finiteDimensionalOperatorTrace
        ((X * ((retardedResolvent hamiltonian energy broadening) ^ 2 +
          (advancedResolvent hamiltonian energy broadening) ^ 2) * Y -
          Y * ((retardedResolvent hamiltonian energy broadening) ^ 2 +
          (advancedResolvent hamiltonian energy broadening) ^ 2) * X) *
          retardedAdvancedResolventDifference hamiltonian energy broadening) := by
  simp only [regularizedBastinTraceIntegrand, regularizedBastinOperatorIntegrand,
    bastinOperatorKernelFromPropagators, retardedAdvancedResolventDifference]
  rw [← map_sub, vertex_sub_swap]
  ring

/-- The traced surface primitive has the traced operator derivative at every positive broadening. -/
theorem hasDerivAt_regularizedStredaSurfacePrimitiveTrace
    [CompleteSpace H]
    (hamiltonian : H →L[ℂ] H) (hself : IsSelfAdjoint hamiltonian)
    (current₁ current₂ : H →L[ℂ] H)
    (energy broadening : ℝ) (hbroadening : 0 < broadening) :
    HasDerivAt
      (fun x : ℝ => regularizedStredaSurfacePrimitiveTrace
        hamiltonian current₁ current₂ x broadening)
      (regularizedStredaSurfacePrimitiveTraceDerivative
        hamiltonian current₁ current₂ energy broadening)
      energy := by
  simpa [regularizedStredaSurfacePrimitiveTrace,
    regularizedStredaSurfacePrimitiveTraceDerivative, Function.comp_def] using
    (((finiteDimensionalOperatorTrace (H := H)).hasFDerivAt).restrictScalars ℝ).comp_hasDerivAt
      energy (hasDerivAt_regularizedStredaSurfacePrimitiveOperator
        hamiltonian hself current₁ current₂ energy broadening hbroadening)

/-- At fixed positive broadening, the traced surface-primitive derivative is continuous in energy. -/
theorem continuous_regularizedStredaSurfacePrimitiveTraceDerivative_energy
    [CompleteSpace H]
    (hamiltonian : H →L[ℂ] H) (hself : IsSelfAdjoint hamiltonian)
    (current₁ current₂ : H →L[ℂ] H)
    (broadening : ℝ) (hbroadening : 0 < broadening) :
    Continuous (fun energy : ℝ =>
      regularizedStredaSurfacePrimitiveTraceDerivative
        hamiltonian current₁ current₂ energy broadening) := by
  unfold regularizedStredaSurfacePrimitiveTraceDerivative
  exact (finiteDimensionalOperatorTrace (H := H)).continuous.comp
    (continuous_regularizedStredaSurfacePrimitiveOperatorDerivative_energy
      hamiltonian hself current₁ current₂ broadening hbroadening)

/-- At fixed positive broadening, the conventional II trace kernel is continuous in energy. -/
theorem continuous_regularizedStredaIITraceKernel_energy
    [CompleteSpace H]
    (hamiltonian : H →L[ℂ] H) (hself : IsSelfAdjoint hamiltonian)
    (current₁ current₂ : H →L[ℂ] H)
    (broadening : ℝ) (hbroadening : 0 < broadening) :
    Continuous (fun energy : ℝ =>
      regularizedStredaIITraceKernel hamiltonian current₁ current₂ energy broadening) := by
  have heq : (fun energy : ℝ =>
      regularizedStredaIITraceKernel hamiltonian current₁ current₂ energy broadening) =
      (fun energy : ℝ => regularizedBastinTraceIntegrand
        hamiltonian current₁ current₂ energy broadening -
        regularizedStredaSurfacePrimitiveTraceDerivative
          hamiltonian current₁ current₂ energy broadening) := by
    funext energy
    rw [regularizedBastinTraceIntegrand_eq_surfaceDerivative_add_stredaII]
    abel
  rw [heq]
  exact ((finiteDimensionalOperatorTrace (H := H)).continuous.comp
    (continuous_regularizedBastinOperatorIntegrand_energy
      hamiltonian hself current₁ current₂ broadening hbroadening)).sub
      (continuous_regularizedStredaSurfacePrimitiveTraceDerivative_energy
        hamiltonian hself current₁ current₂ broadening hbroadening)

end

end QuantumTheory.Transport
