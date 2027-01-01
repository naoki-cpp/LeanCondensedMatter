import Mathlib.LinearAlgebra.Matrix.DotProduct
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic

set_option linter.style.header false

/-!
# Polar coordinates in the Cartesian plane

The coordinate vector uses the same inverse polar formula as Mathlib's `polarCoord.symm`,
with entries indexed by `Fin 2` for matrix and dot products. The formula applies to all
real radii and angles, including signed radii and the origin.
-/

namespace PolarRadialKernels

noncomputable section

/-- Two-dimensional polar point `(ρ cos φ, ρ sin φ)`. -/
def polarPoint2D (radius angle : ℝ) : Fin 2 → ℝ :=
  ![radius * Real.cos angle, radius * Real.sin angle]

@[fun_prop]
theorem continuous_polarPoint2D {X : Type*} [TopologicalSpace X] {r θ : X → ℝ}
    (hr : Continuous r) (hθ : Continuous θ) :
    Continuous (fun x => polarPoint2D (r x) (θ x)) := by
  apply continuous_pi
  intro i
  fin_cases i <;> simp only [polarPoint2D] <;> fun_prop

/-- Negating the radius negates a two-dimensional polar point at fixed angle. -/
theorem neg_polarPoint2D (radius angle : ℝ) :
    -(polarPoint2D radius angle) = polarPoint2D (-radius) angle := by
  funext i
  fin_cases i <;> simp [polarPoint2D]

/-- The Cartesian dot product of polar points depends on the difference of their angles. -/
theorem dotProduct_polarPoint2D (r θ s φ : ℝ) :
    dotProduct (polarPoint2D r θ) (polarPoint2D s φ) =
      r * s * Real.cos (θ - φ) := by
  simp only [polarPoint2D, dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero,
    Matrix.cons_val_one, Real.cos_sub]
  ring

end

end PolarRadialKernels
