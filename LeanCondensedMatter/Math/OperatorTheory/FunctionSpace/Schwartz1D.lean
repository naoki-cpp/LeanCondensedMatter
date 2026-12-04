module

public import Mathlib.Analysis.Distribution.SchwartzSpace.Deriv
public import LeanCondensedMatter.Math.LinearAlgebra.FiniteComponents
import Mathlib.Tactic.Module

public section

set_option linter.style.header false

/-!
# One-dimensional complex Schwartz operators

Differentiation and multiplication on complex Schwartz space, their product rules,
and componentwise lifts of scalar multiplication to indexed Schwartz states.
-/

namespace SchwartzKinetic1D


noncomputable section

/-- Complex Schwartz functions on the real line. -/
abbrev Space := SchwartzMap ℝ ℂ

/-- Spatial differentiation on complex Schwartz space. -/
@[expose] noncomputable def derivative : Space →ₗ[ℂ] Space :=
  (SchwartzMap.derivCLM ℂ ℂ).toLinearMap

@[simp]
theorem derivative_apply (f : Space) (x : ℝ) :
    derivative f x = deriv f x :=
  rfl

/-- Multiplication by a fixed complex Schwartz function. -/
@[expose] noncomputable def multiplicationOperator (f : Space) : Space →ₗ[ℂ] Space :=
  (SchwartzMap.pairing (ContinuousLinearMap.mul ℂ ℂ) f).toLinearMap

@[simp]
theorem multiplicationOperator_apply (f ψ : Space) (x : ℝ) :
    multiplicationOperator f ψ x = f x * ψ x :=
  rfl

/-- The multiplication operator depends complex-linearly on its Schwartz multiplier. -/
@[expose] noncomputable def multiplicationLinear : Space →ₗ[ℂ] (Space →ₗ[ℂ] Space) :=
  (ContinuousLinearMap.coeLM ℂ).comp
    (SchwartzMap.pairing (ContinuousLinearMap.mul ℂ ℂ))

/-- Differentiation obeys the product rule on Schwartz multiplication. -/
theorem derivative_multiplication_apply (f ψ : Space) :
    derivative (multiplicationOperator f ψ) =
      multiplicationOperator (derivative f) ψ +
        multiplicationOperator f (derivative ψ) := by
  ext x
  change deriv (fun y : ℝ => f y * ψ y) x =
    deriv f x * ψ x + f x * deriv ψ x
  exact ((SchwartzMap.hasDerivAt f x).mul (SchwartzMap.hasDerivAt ψ x)).deriv

/-- The second derivative of a product, bundled entirely in Schwartz space. -/
theorem secondDerivative_multiplication_apply (f ψ : Space) :
    derivative (derivative (multiplicationOperator f ψ)) =
      multiplicationOperator (derivative (derivative f)) ψ +
        (2 : ℂ) • multiplicationOperator (derivative f) (derivative ψ) +
        multiplicationOperator f (derivative (derivative ψ)) := by
  rw [derivative_multiplication_apply]
  rw [map_add]
  rw [derivative_multiplication_apply, derivative_multiplication_apply]
  module


end
end SchwartzKinetic1D

namespace SchwartzComponents1D

noncomputable section

/-- Scalar complex Schwartz space used for each internal component. -/
abbrev Spatial := SchwartzKinetic1D.Space

/-- Complex Schwartz states indexed by internal components. -/
abbrev State (ι : Type*) := ι → Spatial

variable {ι : Type*}

/-- Componentwise multiplication by a scalar Schwartz localizer. -/
@[expose] noncomputable def multiplicationOperator (f : Spatial) : State ι →ₗ[ℂ] State ι :=
  (SchwartzKinetic1D.multiplicationOperator f).compLeft ι

@[simp]
theorem multiplicationOperator_apply
    (f : Spatial) (ψ : State ι) (a : ι) (x : ℝ) :
    multiplicationOperator f ψ a x = f x * ψ a x :=
  rfl

/-- Multiplication localizers depend complex-linearly on the scalar Schwartz test function. -/
@[expose] noncomputable def multiplicationLinear : Spatial →ₗ[ℂ] (State ι →ₗ[ℂ] State ι) :=
  (FiniteComponents.componentwiseLinear ι).comp SchwartzKinetic1D.multiplicationLinear

end
end SchwartzComponents1D
