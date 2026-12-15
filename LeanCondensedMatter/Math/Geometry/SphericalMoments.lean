import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Matrix.Mul
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

set_option linter.style.header false

/-!
# Latitude and fourth moments of a spherical momentum shell

We define the normalized sphere average using the usual polar chart
`(θ, φ) ↦ r (sin θ cos φ, sin θ sin φ, cos θ)` and the area-element weight
`sin θ dθ dφ / (4π)`. Cartesian latitude moments and exact fourth-order monomial integrals follow
from Mathlib's trigonometric integral identities.

This is a continuous spherical-coordinate average of generic real-valued functions,
independent of any physical model or finite cubature. It does not assert a
comparison with Hausdorff surface measure on the sphere.
-/

namespace SphericalMoments

open MeasureTheory
open scoped Interval Matrix

/-- Spherical coordinates at fixed (possibly signed) radial parameter. -/
noncomputable def sphericalMomentum (r θ φ : ℝ) : Fin 3 → ℝ :=
  ![r * Real.sin θ * Real.cos φ,
    r * Real.sin θ * Real.sin φ,
    r * Real.cos θ]

/-- Normalized continuous angular average in spherical coordinates. -/
noncomputable def sphericalAverage (r : ℝ) (f : (Fin 3 → ℝ) → ℝ) : ℝ :=
  (∫ θ in (0 : ℝ)..Real.pi,
    (∫ φ in (0 : ℝ)..(2 * Real.pi), f (sphericalMomentum r θ φ)) *
      Real.sin θ) / (4 * Real.pi)

/-- The first Cartesian moment of a latitude circle, paired against any direction. -/
theorem integral_dotProduct_sphericalMomentum (x : Fin 3 → ℝ) (r θ : ℝ) :
    (∫ φ in (0 : ℝ)..(2 * Real.pi), x ⬝ᵥ sphericalMomentum r θ φ) =
      2 * Real.pi * r * Real.cos θ * x 2 := by
  have h (φ : ℝ) : x ⬝ᵥ sphericalMomentum r θ φ =
      (x 0 * r * Real.sin θ) * Real.cos φ +
      (x 1 * r * Real.sin θ) * Real.sin φ + x 2 * r * Real.cos θ := by
    simp [dotProduct, Fin.sum_univ_three, sphericalMomentum, mul_assoc]
  simp_rw [h]
  simp (disch := exact Continuous.intervalIntegrable (by fun_prop) _ _)
    [intervalIntegral.integral_add, intervalIntegral.integral_const_mul]
  ring

/-- The second Cartesian moment on a latitude circle. The transverse part is isotropic,
and the longitudinal part depends only on the projections onto the polar axis. -/
theorem integral_dotProduct_sphericalMomentum_mul (x y : Fin 3 → ℝ) (r θ : ℝ) :
    (∫ φ in (0 : ℝ)..(2 * Real.pi),
        (x ⬝ᵥ sphericalMomentum r θ φ) * (y ⬝ᵥ sphericalMomentum r θ φ)) =
      Real.pi * r ^ 2 * ((1 - Real.cos θ ^ 2) * (x ⬝ᵥ y) +
        (3 * Real.cos θ ^ 2 - 1) * x 2 * y 2) := by
  let s := r * Real.sin θ
  let c := r * Real.cos θ
  have h (φ : ℝ) :
      (x ⬝ᵥ sphericalMomentum r θ φ) * (y ⬝ᵥ sphericalMomentum r θ φ) =
        (x 0 * y 0 * s ^ 2) * Real.cos φ ^ 2 +
        (x 1 * y 1 * s ^ 2) * Real.sin φ ^ 2 +
        ((x 0 * y 1 + x 1 * y 0) * s ^ 2) * (Real.sin φ * Real.cos φ) +
        ((x 0 * y 2 + x 2 * y 0) * s * c) * Real.cos φ +
        ((x 1 * y 2 + x 2 * y 1) * s * c) * Real.sin φ + x 2 * y 2 * c ^ 2 := by
    simp [dotProduct, Fin.sum_univ_three, sphericalMomentum, s, c]
    ring
  simp_rw [h]
  simp (disch := exact Continuous.intervalIntegrable (by fun_prop) _ _) only
    [intervalIntegral.integral_add, intervalIntegral.integral_const_mul,
     integral_cos_sq, integral_sin_sq, integral_sin_mul_cos₁, integral_cos,
     integral_sin, intervalIntegral.integral_const]
  simp [s, c, mul_pow, Real.sin_sq, dotProduct, Fin.sum_univ_three]
  ring

private theorem integral_sin_five :
    (∫ θ in (0 : ℝ)..Real.pi, Real.sin θ ^ 5) = 16 / 15 := by
  convert (integral_sin_pow_odd (n := 2)) using 1
  norm_num

private theorem integral_sin_three_mul_cos_sq :
    (∫ θ in (0 : ℝ)..Real.pi,
       Real.sin θ ^ 3 * Real.cos θ ^ 2) = 4 / 15 := by
  have h := integral_sin_pow_odd_mul_cos_pow (a := (0 : ℝ)) (b := Real.pi) 1 2
  simp only [pow_one] at h
  have hid (u : ℝ) : u ^ 2 * (1 - u ^ 2) = u ^ 2 - u ^ 4 := by ring
  simp_rw [hid] at h
  rw [intervalIntegral.integral_sub
    (Continuous.intervalIntegrable (by fun_prop) _ _)
    (Continuous.intervalIntegrable (by fun_prop) _ _)] at h
  norm_num [integral_pow] at h
  exact h

private theorem integral_sin_mul_cos_four :
    (∫ θ in (0 : ℝ)..Real.pi,
       Real.sin θ * Real.cos θ ^ 4) = 2 / 5 := by
  convert integral_sin_pow_odd_mul_cos_pow (a := (0 : ℝ)) (b := Real.pi) 0 4 using 1 <;>
    norm_num [integral_pow]

private theorem integral_cos_four_full :
    (∫ φ in (0 : ℝ)..(2 * Real.pi), Real.cos φ ^ 4) = 3 * Real.pi / 4 := by
  rw [integral_cos_pow (n := 2)]
  simp [integral_cos_sq]
  ring

private theorem integral_sin_four_full :
    (∫ φ in (0 : ℝ)..(2 * Real.pi), Real.sin φ ^ 4) = 3 * Real.pi / 4 := by
  rw [integral_sin_pow (n := 2)]
  simp [integral_sin_sq]
  ring

private theorem integral_sin_sq_mul_cos_sq_full :
    (∫ φ in (0 : ℝ)..(2 * Real.pi),
       Real.sin φ ^ 2 * Real.cos φ ^ 2) = Real.pi / 4 := by
  rw [integral_sin_sq_mul_cos_sq]
  simp only [sub_zero, mul_zero, Real.sin_zero]
  have hperiod : 4 * (2 * Real.pi) = (8 : ℕ) * Real.pi := by ring
  rw [hperiod, Real.sin_nat_mul_pi]
  ring

/-- The six coordinate-even homogeneous quartic monomials in three variables. -/
def evenQuarticPolynomial (a b c d e f : ℝ) (k : Fin 3 → ℝ) : ℝ :=
  a * k 0 ^ 4 + b * k 1 ^ 4 + c * k 2 ^ 4 +
    d * (k 0 ^ 2 * k 1 ^ 2) +
    e * (k 0 ^ 2 * k 2 ^ 2) +
    f * (k 1 ^ 2 * k 2 ^ 2)

/-- The normalized continuous spherical-coordinate average of any coordinate-even
homogeneous quartic, evaluated independently of the finite cubature. -/
theorem sphericalAverage_evenQuarticPolynomial (r a b c d e f : ℝ) :
    sphericalAverage r (evenQuarticPolynomial a b c d e f) =
      r ^ 4 / 5 * (a + b + c) + r ^ 4 / 15 * (d + e + f) := by
  have hφ (θ : ℝ) :
      (∫ φ in (0 : ℝ)..(2 * Real.pi),
        evenQuarticPolynomial a b c d e f (sphericalMomentum r θ φ)) *
          Real.sin θ =
        (r ^ 4 * Real.pi * (3 * (a + b) + d) / 4) * Real.sin θ ^ 5 +
        (r ^ 4 * Real.pi * (2 * c)) * (Real.sin θ * Real.cos θ ^ 4) +
        (r ^ 4 * Real.pi * (e + f)) *
          (Real.sin θ ^ 3 * Real.cos θ ^ 2) := by
    let U : ℝ := r ^ 4 * Real.sin θ ^ 4
    let V : ℝ := r ^ 4 * Real.cos θ ^ 4
    let W : ℝ := r ^ 4 * Real.sin θ ^ 2 * Real.cos θ ^ 2
    have hpoint (φ : ℝ) :
        evenQuarticPolynomial a b c d e f (sphericalMomentum r θ φ) =
          (a * U) * Real.cos φ ^ 4 +
          (b * U) * Real.sin φ ^ 4 +
          c * V +
          (d * U) * (Real.sin φ ^ 2 * Real.cos φ ^ 2) +
          (e * W) * Real.cos φ ^ 2 +
          (f * W) * Real.sin φ ^ 2 := by
      simp [evenQuarticPolynomial, sphericalMomentum, U, V, W]
      ring
    simp_rw [hpoint]
    repeat' rw [intervalIntegral.integral_add
      (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _)]
    simp only [intervalIntegral.integral_const_mul, intervalIntegral.integral_const,
      integral_cos_four_full, integral_sin_four_full,
      integral_sin_sq_mul_cos_sq_full]
    simp [integral_cos_sq, integral_sin_sq]
    dsimp [U, V, W]
    ring
  unfold sphericalAverage
  simp_rw [hφ]
  repeat' rw [intervalIntegral.integral_add
    (Continuous.intervalIntegrable (by fun_prop) _ _)
    (Continuous.intervalIntegrable (by fun_prop) _ _)]
  simp only [intervalIntegral.integral_const_mul,
    integral_sin_five, integral_sin_mul_cos_four, integral_sin_three_mul_cos_sq]
  field_simp [Real.pi_ne_zero]
  ring

/-! ### Cartesian fourth moments -/

/-- The `i,i,j,j` fourth moment counts three same-axis pairings when `i = j`
and one otherwise, with normalization `r⁴/15` per pairing. -/
theorem sphericalAverage_coordinate_sq_mul_coordinate_sq (i j : Fin 3) (r : ℝ) :
    sphericalAverage r (fun k => k i ^ 2 * k j ^ 2) =
      if i = j then r ^ 4 / 5 else r ^ 4 / 15 := by
  have h0 := sphericalAverage_evenQuarticPolynomial r 1 0 0 0 0 0
  have h1 := sphericalAverage_evenQuarticPolynomial r 0 1 0 0 0 0
  have h2 := sphericalAverage_evenQuarticPolynomial r 0 0 1 0 0 0
  have h01 := sphericalAverage_evenQuarticPolynomial r 0 0 0 1 0 0
  have h02 := sphericalAverage_evenQuarticPolynomial r 0 0 0 0 1 0
  have h12 := sphericalAverage_evenQuarticPolynomial r 0 0 0 0 0 1
  unfold evenQuarticPolynomial at h0 h1 h2 h01 h02 h12
  simp only [zero_mul, one_mul, add_zero, zero_add, mul_zero, mul_one]
    at h0 h1 h2 h01 h02 h12
  have swap (i j : Fin 3) :
      sphericalAverage r (fun k => k i ^ 2 * k j ^ 2) =
        sphericalAverage r (fun k => k j ^ 2 * k i ^ 2) :=
    congrArg (sphericalAverage r) (funext fun _ => mul_comm _ _)
  fin_cases i <;> fin_cases j
  · simpa [← pow_add] using h0
  · exact h01
  · exact h02
  · exact (swap 1 0).trans h01
  · simpa [← pow_add] using h1
  · exact h12
  · exact (swap 2 0).trans h02
  · exact (swap 2 1).trans h12
  · simpa [← pow_add] using h2

/-- The normalized spherical fourth moment of any Cartesian coordinate is `r⁴/5`. -/
theorem sphericalAverage_coordinate_four (i : Fin 3) (r : ℝ) :
    sphericalAverage r (fun k => k i ^ 4) = r ^ 4 / 5 := by
  simpa [← pow_add] using sphericalAverage_coordinate_sq_mul_coordinate_sq i i r

end SphericalMoments
