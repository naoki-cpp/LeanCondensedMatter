import LeanCondensedMatter.Math.LinearAlgebra.Matrix.PauliRotation
import LeanCondensedMatter.Math.OperatorAlgebra.FiniteTrace
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.NormNum

set_option linter.style.header false

/-!
# Pauli operators on the two-level Hilbert space

Trace projection recovers both complex coefficients without a current normalization.
-/

namespace InternalSpace
noncomputable section
open ContinuousLinearMap

/-- A bounded operator on the canonical two-level complex Hilbert space. -/
abbrev PauliOperator := EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)

/-- Bounded-operator realization of `polarPauliMatrix`. -/
def polarPauliOperator (a b d : ℂ) (θ : ℝ) : PauliOperator :=
  (Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ)) (polarPauliMatrix a b d θ)

/-- Polar substitution in the in-plane numerator with a shared complex denominator. -/
theorem toEuclideanCLM_eq_polarPauliOperator
    (denominator energy mass : ℂ) (v p θ : ℝ) :
    (Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ))
        ((denominator⁻¹ * energy) • (1 : PauliMatrix) +
          (denominator⁻¹ * ((v * (p * Real.cos θ) : ℝ) : ℂ)) • pauliX +
          (denominator⁻¹ * ((v * (p * Real.sin θ) : ℝ) : ℂ)) • pauliY +
          (denominator⁻¹ * mass) • pauliZ) =
      polarPauliOperator
        (denominator⁻¹ * energy)
        (denominator⁻¹ * ((v * p : ℝ) : ℂ))
        (denominator⁻¹ * mass) θ := by
  unfold polarPauliOperator
  apply congrArg (Matrix.toEuclideanCLM : PauliMatrix ≃⋆ₐ[ℂ] PauliOperator)
  unfold polarPauliMatrix
  push_cast
  module

/-- Continuity of the shared polar Pauli operator as a function of its angle. -/
theorem continuous_polarPauliOperator (a b d : ℂ) :
    Continuous (fun θ : ℝ => polarPauliOperator a b d θ) := by
  let L := (Matrix.toEuclideanCLM : PauliMatrix ≃⋆ₐ[ℂ] PauliOperator).toAlgEquiv.toLinearEquiv.toLinearMap
  change Continuous (fun θ : ℝ => L (polarPauliMatrix a b d θ))
  apply L.continuous_of_finiteDimensional.comp
  unfold polarPauliMatrix
  fun_prop

/-- Canonical complex-linear embedding of in-plane coefficients into the Pauli-operator subspace. -/
def inPlanePauliOperator : (Fin 2 → ℂ) →L[ℂ] PauliOperator :=
  LinearMap.toContinuousLinearMap
    ((LinearMap.proj 0 : (Fin 2 → ℂ) →ₗ[ℂ] ℂ).smulRight ((Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ)) pauliX) +
      (LinearMap.proj 1 : (Fin 2 → ℂ) →ₗ[ℂ] ℂ).smulRight ((Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ)) pauliY))

@[simp] theorem inPlanePauliOperator_apply (u : Fin 2 → ℂ) :
    inPlanePauliOperator u =
      u 0 • (Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ)) pauliX +
      u 1 • (Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ)) pauliY := rfl

/-- The in-plane Pauli operator is the operator realization of the corresponding matrix sum. -/
theorem inPlanePauliOperator_eq_toEuclideanCLM (coefficients : Fin 2 → ℂ) :
    inPlanePauliOperator coefficients =
      (Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ)) (coefficients 0 • pauliX + coefficients 1 • pauliY) := by
  rw [inPlanePauliOperator_apply, map_add, map_smul, map_smul]

/-- Trace duality for an in-plane Pauli operator; the prefactor `q` is not conjugated. -/
theorem trace_inPlanePauliOperator
    (measured : Fin 2) (q : ℂ) (coefficients : Fin 2 → ℂ) :
    finiteDimensionalOperatorTrace
        ((q • (Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ)) (inPlanePauli measured)) *
          inPlanePauliOperator coefficients) =
      2 * q * coefficients measured := by
  let u := fun i => pauliAxisComponent i (coefficients 0) (coefficients 1) 0
  have hu : coefficients 0 • pauliX + coefficients 1 • pauliY = pauliCombination u := by
    simp [pauliCombination_eq_components, u, pauliAxisComponent]
  rw [inPlanePauliOperator_eq_toEuclideanCLM, hu, ← map_smul, ← map_mul,
    finiteDimensionalOperatorTrace_toEuclideanCLM, smul_mul_assoc, Matrix.trace_smul,
    inPlanePauli, trace_pauliBasis_mul_pauliCombination]
  fin_cases measured <;> simp [u, inPlanePauliAxis, pauliAxisComponent] <;> ring

/-- Trace projection separates the two coefficients. -/
theorem inPlanePauliOperator_injective : Function.Injective inPlanePauliOperator := by
  intro u v h
  funext i
  have hi := trace_inPlanePauliOperator i 1 u
  rw [h, trace_inPlanePauliOperator] at hi
  exact mul_left_cancel₀ (by norm_num : (2 : ℂ) * 1 ≠ 0) hi.symm

end
end InternalSpace
