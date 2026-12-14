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
* the Bonbien–Manchon surface, overlap, and sea expressions are the corresponding permutation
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
  rw [regularizedBastinTraceIntegrand, regularizedBastinOperatorIntegrand_eq_squared_resolvents]
  simp only [regularizedStredaSurfacePrimitiveTraceDerivative,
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

/-- The symmetric part of the conventional I primitive is the Bonbien–Manchon
surface primitive (Eq. (9), with the sign required by integration by parts). -/
theorem regularizedStredaSurfacePrimitiveTrace_symm
    (hamiltonian X Y : H →L[ℂ] H) (energy broadening : ℝ) :
    (regularizedStredaSurfacePrimitiveTrace hamiltonian X Y energy broadening +
      regularizedStredaSurfacePrimitiveTrace hamiltonian Y X energy broadening) / 2 =
      -(1 / 2 : ℂ) * finiteDimensionalOperatorTrace
        (X * retardedAdvancedResolventDifference hamiltonian energy broadening * Y *
          retardedAdvancedResolventDifference hamiltonian energy broadening) := by
  let R := retardedResolvent hamiltonian energy broadening
  let A := advancedResolvent hamiltonian energy broadening
  let D := R - A
  let T := finiteDimensionalOperatorTrace (H := H)
  change (T ((-(1 / 2 : ℂ)) • ((X * R * Y - Y * A * X) * D)) +
    T ((-(1 / 2 : ℂ)) • ((Y * R * X - X * A * Y) * D))) / 2 =
      -(1 / 2 : ℂ) * T (X * D * Y * D)
  simp only [map_smul, smul_eq_mul]
  rw [← mul_add, ← map_add]
  rw [show (X * R * Y - Y * A * X) * D + (Y * R * X - X * A * Y) * D =
      X * D * Y * D + Y * D * X * D by dsimp only [D]; noncomm_ring, map_add]
  rw [trace_rotate Y D X D]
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
  simp only [regularizedBastinTraceIntegrand, regularizedBastinOperatorIntegrand_eq_squared_resolvents]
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
