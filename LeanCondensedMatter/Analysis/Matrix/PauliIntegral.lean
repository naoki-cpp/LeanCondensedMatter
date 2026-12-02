import LeanCondensedMatter.LinearAlgebra.Matrix.Pauli
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Tactic.Ring

set_option linter.style.header false

/-!
# Pauli coefficients of interval integrals
-/

namespace InternalSpace

open MeasureTheory in
/-- Scalar Pauli coefficient extraction commutes with an entrywise interval integral
and a complex prefactor, assuming interval integrability of every matrix entry. -/
theorem pauliScalarCoefficient_prefactor_intervalIntegral
    (kernel : ℝ → PauliMatrix) (prefactor : ℂ) (a b : ℝ)
    (hkernel : ∀ i j, IntervalIntegrable (fun p => kernel p i j) volume a b) :
    pauliScalarCoefficient (fun i j => prefactor * ∫ p in a..b, kernel p i j) =
      prefactor * ∫ p in a..b, pauliScalarCoefficient (kernel p) := by
  simp only [pauliScalarCoefficient]
  rw [intervalIntegral.integral_div,
    intervalIntegral.integral_add (hkernel 0 0) (hkernel 1 1)]
  ring

open MeasureTheory in
/-- Each Pauli-vector coefficient commutes with an entrywise interval integral
and a complex prefactor, assuming interval integrability of every matrix entry. -/
theorem pauliVectorCoefficient_prefactor_intervalIntegral
    (axis : PauliAxis) (kernel : ℝ → PauliMatrix) (prefactor : ℂ) (a b : ℝ)
    (hkernel : ∀ i j, IntervalIntegrable (fun p => kernel p i j) volume a b) :
    pauliVectorCoefficient (fun i j => prefactor * ∫ p in a..b, kernel p i j) axis =
      prefactor * ∫ p in a..b, pauliVectorCoefficient (kernel p) axis := by
  cases axis <;> simp only [pauliVectorCoefficient, intervalIntegral.integral_div]
  · rw [intervalIntegral.integral_add (hkernel 0 1) (hkernel 1 0)]
    ring
  · rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_sub (hkernel 0 1) (hkernel 1 0)]
    ring
  · rw [intervalIntegral.integral_sub (hkernel 0 0) (hkernel 1 1)]
    ring

end InternalSpace
