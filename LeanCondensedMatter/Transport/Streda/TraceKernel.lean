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
`ℏ/(2π)` prefactor omitted. This is Eq. (7) of Bonbien–Manchon,
[arXiv:2005.04678](https://arxiv.org/abs/2005.04678), after substituting
the resolvent derivatives `∂E R = -R²` and `∂E A = -A²`.
It is not their overlap-free sea contribution. -/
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
  have hbastin : ∀ X Y : H →L[ℂ] H,
      regularizedBastinOperatorIntegrand
          hamiltonian X Y energy broadening =
        X * R ^ 2 * Y * R - Y * A ^ 2 * X * R -
          X * R ^ 2 * Y * A + Y * A ^ 2 * X * A := by
    intro X Y
    dsimp [R, A]
    unfold regularizedBastinOperatorIntegrand retardedAdvancedResolventDifference
    noncomm_ring
  have hsurfaceDerivative : ∀ X Y : H →L[ℂ] H,
      smrckaStredaSurfaceFactorDerivative
          hamiltonian X Y energy broadening =
        -(X * R ^ 2 * Y * R) + Y * A ^ 2 * X * R +
          X * R ^ 2 * Y * A - Y * A ^ 2 * X * A -
          X * R * Y * R ^ 2 + Y * A * X * R ^ 2 +
          X * R * Y * A ^ 2 - Y * A * X * A ^ 2 := by
    intro X Y
    dsimp [R, A]
    unfold smrckaStredaSurfaceFactorDerivative
      retardedAdvancedResolventDifference
      retardedAdvancedResolventDifferenceDerivative
    noncomm_ring
  -- A four-factor cyclic rotation follows directly from the upstream two-factor identity.
  have htraceRotate (P Q U V : H →L[ℂ] H) :
      finiteDimensionalOperatorTrace (H := H) (P * Q * U * V) =
        finiteDimensionalOperatorTrace (H := H) (U * V * P * Q) := by
    simpa only [mul_assoc] using
      (finiteDimensionalOperatorTrace_mul_comm (H := H) (P * Q) (U * V))
  unfold regularizedBastinTraceIntegrand regularizedStredaSurfacePrimitiveTraceDerivative
    regularizedStredaSurfacePrimitiveOperatorDerivative regularizedStredaIITraceKernel
  rw [hbastin current₁ current₂, hsurfaceDerivative current₁ current₂]
  simp only [map_sub, map_add, map_neg, map_smul, smul_eq_mul]
  rw [htraceRotate current₂ (A ^ 2) current₁ R, htraceRotate current₂ A current₁ (R ^ 2),
    htraceRotate current₂ (A ^ 2) current₁ A, htraceRotate current₂ A current₁ (A ^ 2)]
  ring

/-- The conventional II trace kernel is antisymmetric in its current vertices. -/
theorem regularizedStredaIITraceKernel_swap
    (hamiltonian current₁ current₂ : H →L[ℂ] H)
    (energy broadening : ℝ) :
    regularizedStredaIITraceKernel hamiltonian current₁ current₂ energy broadening =
      -regularizedStredaIITraceKernel hamiltonian current₂ current₁ energy broadening := by
  let R : H →L[ℂ] H := retardedResolvent hamiltonian energy broadening
  let A : H →L[ℂ] H := advancedResolvent hamiltonian energy broadening
  have hrotate (P Q U V : H →L[ℂ] H) :
      finiteDimensionalOperatorTrace (H := H) (P * Q * U * V) =
        finiteDimensionalOperatorTrace (H := H) (U * V * P * Q) := by
    simpa only [mul_assoc] using
      (finiteDimensionalOperatorTrace_mul_comm (H := H) (P * Q) (U * V))
  change (1 / 2 : ℂ) *
      (finiteDimensionalOperatorTrace (H := H) (current₁ * R ^ 2 * current₂ * R) -
        finiteDimensionalOperatorTrace (current₁ * R * current₂ * R ^ 2) +
        finiteDimensionalOperatorTrace (current₁ * A * current₂ * A ^ 2) -
        finiteDimensionalOperatorTrace (current₁ * A ^ 2 * current₂ * A)) =
      -((1 / 2 : ℂ) *
        (finiteDimensionalOperatorTrace (current₂ * R ^ 2 * current₁ * R) -
          finiteDimensionalOperatorTrace (current₂ * R * current₁ * R ^ 2) +
          finiteDimensionalOperatorTrace (current₂ * A * current₁ * A ^ 2) -
          finiteDimensionalOperatorTrace (current₂ * A ^ 2 * current₁ * A)))
  rw [hrotate current₁ (R ^ 2) current₂ R, hrotate current₁ R current₂ (R ^ 2),
    hrotate current₁ A current₂ (A ^ 2), hrotate current₁ (A ^ 2) current₂ A]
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
  have hrotate : T (Y * D * X * D) = T (X * D * Y * D) := by
    simpa only [T, mul_assoc] using finiteDimensionalOperatorTrace_mul_comm (Y * D) (X * D)
  rw [hrotate]
  ring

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
  let R := retardedResolvent hamiltonian energy broadening
  let A := advancedResolvent hamiltonian energy broadening
  let D := R - A
  let T := finiteDimensionalOperatorTrace (H := H)
  change (T ((-(1 / 2 : ℂ)) • ((X * R * Y - Y * A * X) * D)) -
    T ((-(1 / 2 : ℂ)) • ((Y * R * X - X * A * Y) * D))) / 2 =
      -(1 / 4 : ℂ) * T ((X * (R + A) * Y - Y * (R + A) * X) * D)
  simp only [map_smul, smul_eq_mul]
  rw [← mul_sub, ← map_sub]
  rw [show (X * R * Y - Y * A * X) * D - (Y * R * X - X * A * Y) * D =
      (X * (R + A) * Y - Y * (R + A) * X) * D by noncomm_ring]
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
  let R := retardedResolvent hamiltonian energy broadening
  let A := advancedResolvent hamiltonian energy broadening
  let D := R - A
  let T := finiteDimensionalOperatorTrace (H := H)
  change (T (-((X * (-R ^ 2) * Y - Y * (-A ^ 2) * X) * D)) -
    T (-((Y * (-R ^ 2) * X - X * (-A ^ 2) * Y) * D))) / 2 =
      (1 / 2 : ℂ) * T ((X * (R ^ 2 + A ^ 2) * Y - Y * (R ^ 2 + A ^ 2) * X) * D)
  rw [← map_sub]
  rw [show -((X * (-R ^ 2) * Y - Y * (-A ^ 2) * X) * D) -
      -((Y * (-R ^ 2) * X - X * (-A ^ 2) * Y) * D) =
      (X * (R ^ 2 + A ^ 2) * Y - Y * (R ^ 2 + A ^ 2) * X) * D by noncomm_ring]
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
  unfold regularizedStredaSurfacePrimitiveTrace
    regularizedStredaSurfacePrimitiveTraceDerivative
  change HasDerivAt
    (finiteDimensionalOperatorTrace (H := H) ∘ fun x : ℝ =>
      regularizedStredaSurfacePrimitiveOperator hamiltonian current₁ current₂ x broadening)
    (finiteDimensionalOperatorTrace (H := H)
      (regularizedStredaSurfacePrimitiveOperatorDerivative
        hamiltonian current₁ current₂ energy broadening)) energy
  simpa using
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
