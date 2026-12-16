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

/-! ### Arbitrary Cartesian fourth moments -/

/-- A coordinate monomial with exponents in the order x, y, z. -/
def coordinateMonomial (a b c : ℕ) (k : Fin 3 → ℝ) : ℝ :=
  k 0 ^ a * k 1 ^ b * k 2 ^ c

/-- Factor every latitude integral into its polar monomial and an azimuthal
constant. This also gives the integrability needed for finite sums. -/
theorem integral_coordinateMonomial_sphericalMomentum
    (r θ : ℝ) (a b c : ℕ) :
    (∫ φ in (0 : ℝ)..(2 * Real.pi), coordinateMonomial a b c (sphericalMomentum r θ φ)) =
      ((r * Real.sin θ)^a * (r * Real.sin θ)^b * (r * Real.cos θ)^c) *
        ∫ φ in (0 : ℝ)..(2 * Real.pi), Real.sin φ ^ b * Real.cos φ ^ a := by
  have h (φ : ℝ) : coordinateMonomial a b c (sphericalMomentum r θ φ) =
      ((r * Real.sin θ)^a * (r * Real.sin θ)^b * (r * Real.cos θ)^c) *
        (Real.sin φ ^ b * Real.cos φ ^ a) := by
    change (r * Real.sin θ * Real.cos φ)^a * (r * Real.sin θ * Real.sin φ)^b *
      (r * Real.cos θ)^c = _
    simp only [mul_pow]
    ring
  simp_rw [h]
  rw [intervalIntegral.integral_const_mul]

private theorem sphericalAverage_coordinateMonomial_odd_x
    (r : ℝ) (a b c : ℕ) :
    sphericalAverage r (coordinateMonomial (2 * a + 1) b c) = 0 := by
  unfold sphericalAverage
  simp only [integral_coordinateMonomial_sphericalMomentum, integral_sin_pow_mul_cos_pow_odd,
    Real.sin_zero, Real.sin_two_pi, intervalIntegral.integral_same, mul_zero, zero_mul,
    intervalIntegral.integral_zero, zero_div]

private theorem sphericalAverage_coordinateMonomial_odd_y
    (r : ℝ) (a b c : ℕ) :
    sphericalAverage r (coordinateMonomial a (2 * b + 1) c) = 0 := by
  unfold sphericalAverage
  simp only [integral_coordinateMonomial_sphericalMomentum, integral_sin_pow_odd_mul_cos_pow,
    Real.cos_zero, Real.cos_two_pi, intervalIntegral.integral_same, mul_zero, zero_mul,
    intervalIntegral.integral_zero, zero_div]

private theorem fourthMonomial_004 (r : ℝ) :
    sphericalAverage r (coordinateMonomial 0 0 4) = r ^ 4 / 5 := by
  rw [show coordinateMonomial 0 0 4 = (fun k => k 2 ^ 4) by
    funext k; simp [coordinateMonomial]
  ]
  simpa using sphericalAverage_coordinate_four 2 r

private theorem fourthMonomial_013 (r : ℝ) :
    sphericalAverage r (coordinateMonomial 0 1 3) = 0 := by
  exact sphericalAverage_coordinateMonomial_odd_y r 0 0 3

private theorem fourthMonomial_022 (r : ℝ) :
    sphericalAverage r (coordinateMonomial 0 2 2) = r ^ 4 / 15 := by
  rw [show coordinateMonomial 0 2 2 = (fun k => k 1 ^ 2 * k 2 ^ 2) by
    funext k; simp [coordinateMonomial]
  ]
  simpa using sphericalAverage_coordinate_sq_mul_coordinate_sq 1 2 r

private theorem fourthMonomial_031 (r : ℝ) :
    sphericalAverage r (coordinateMonomial 0 3 1) = 0 := by
  exact sphericalAverage_coordinateMonomial_odd_y r 0 1 1

private theorem fourthMonomial_040 (r : ℝ) :
    sphericalAverage r (coordinateMonomial 0 4 0) = r ^ 4 / 5 := by
  rw [show coordinateMonomial 0 4 0 = (fun k => k 1 ^ 4) by
    funext k; simp [coordinateMonomial]
  ]
  simpa using sphericalAverage_coordinate_four 1 r

private theorem fourthMonomial_103 (r : ℝ) :
    sphericalAverage r (coordinateMonomial 1 0 3) = 0 := by
  exact sphericalAverage_coordinateMonomial_odd_x r 0 0 3

private theorem fourthMonomial_112 (r : ℝ) :
    sphericalAverage r (coordinateMonomial 1 1 2) = 0 := by
  exact sphericalAverage_coordinateMonomial_odd_x r 0 1 2

private theorem fourthMonomial_121 (r : ℝ) :
    sphericalAverage r (coordinateMonomial 1 2 1) = 0 := by
  exact sphericalAverage_coordinateMonomial_odd_x r 0 2 1

private theorem fourthMonomial_130 (r : ℝ) :
    sphericalAverage r (coordinateMonomial 1 3 0) = 0 := by
  exact sphericalAverage_coordinateMonomial_odd_x r 0 3 0

private theorem fourthMonomial_202 (r : ℝ) :
    sphericalAverage r (coordinateMonomial 2 0 2) = r ^ 4 / 15 := by
  rw [show coordinateMonomial 2 0 2 = (fun k => k 0 ^ 2 * k 2 ^ 2) by
    funext k; simp [coordinateMonomial]
  ]
  simpa using sphericalAverage_coordinate_sq_mul_coordinate_sq 0 2 r

private theorem fourthMonomial_211 (r : ℝ) :
    sphericalAverage r (coordinateMonomial 2 1 1) = 0 := by
  exact sphericalAverage_coordinateMonomial_odd_y r 2 0 1

private theorem fourthMonomial_220 (r : ℝ) :
    sphericalAverage r (coordinateMonomial 2 2 0) = r ^ 4 / 15 := by
  rw [show coordinateMonomial 2 2 0 = (fun k => k 0 ^ 2 * k 1 ^ 2) by
    funext k; simp [coordinateMonomial]
  ]
  simpa using sphericalAverage_coordinate_sq_mul_coordinate_sq 0 1 r

private theorem fourthMonomial_301 (r : ℝ) :
    sphericalAverage r (coordinateMonomial 3 0 1) = 0 := by
  exact sphericalAverage_coordinateMonomial_odd_x r 1 0 1

private theorem fourthMonomial_310 (r : ℝ) :
    sphericalAverage r (coordinateMonomial 3 1 0) = 0 := by
  exact sphericalAverage_coordinateMonomial_odd_x r 1 1 0

private theorem fourthMonomial_400 (r : ℝ) :
    sphericalAverage r (coordinateMonomial 4 0 0) = r ^ 4 / 5 := by
  rw [show coordinateMonomial 4 0 0 = (fun k => k 0 ^ 4) by
    funext k; simp [coordinateMonomial]
  ]
  simpa using sphericalAverage_coordinate_four 0 r

private theorem sphericalAverage_fourthMoment_0 (r : ℝ) (j a b : Fin 3) :
    sphericalAverage r (fun k => k 0 * k j * k a * k b) =
      r ^ 4 / 15 * ((if 0 = j ∧ a = b then 1 else 0) +
        (if 0 = a ∧ j = b then 1 else 0) + (if 0 = b ∧ j = a then 1 else 0)) := by
  fin_cases j <;> fin_cases a <;> fin_cases b <;> norm_num
  case «2».«2».«2» =>
    refine (congrArg (sphericalAverage r) ?_).trans ((fourthMonomial_103 r).trans ?_)
    · funext k; simp only [coordinateMonomial]; ring
    · ring
  case «1».«2».«2» | «2».«1».«2» | «2».«2».«1» =>
    refine (congrArg (sphericalAverage r) ?_).trans ((fourthMonomial_112 r).trans ?_)
    · funext k; simp only [coordinateMonomial]; ring
    · ring
  case «1».«1».«2» | «1».«2».«1» | «2».«1».«1» =>
    refine (congrArg (sphericalAverage r) ?_).trans ((fourthMonomial_121 r).trans ?_)
    · funext k; simp only [coordinateMonomial]; ring
    · ring
  case «1».«1».«1» =>
    refine (congrArg (sphericalAverage r) ?_).trans ((fourthMonomial_130 r).trans ?_)
    · funext k; simp only [coordinateMonomial]; ring
    · ring
  case «0».«2».«2» | «2».«0».«2» | «2».«2».«0» =>
    refine (congrArg (sphericalAverage r) ?_).trans ((fourthMonomial_202 r).trans ?_)
    · funext k; simp only [coordinateMonomial]; ring
    · ring
  case «0».«1».«2» | «0».«2».«1» | «1».«0».«2» | «1».«2».«0» | «2».«0».«1» | «2».«1».«0» =>
    refine (congrArg (sphericalAverage r) ?_).trans ((fourthMonomial_211 r).trans ?_)
    · funext k; simp only [coordinateMonomial]; ring
    · ring
  case «0».«1».«1» | «1».«0».«1» | «1».«1».«0» =>
    refine (congrArg (sphericalAverage r) ?_).trans ((fourthMonomial_220 r).trans ?_)
    · funext k; simp only [coordinateMonomial]; ring
    · ring
  case «0».«0».«2» | «0».«2».«0» | «2».«0».«0» =>
    refine (congrArg (sphericalAverage r) ?_).trans ((fourthMonomial_301 r).trans ?_)
    · funext k; simp only [coordinateMonomial]; ring
    · ring
  case «0».«0».«1» | «0».«1».«0» | «1».«0».«0» =>
    refine (congrArg (sphericalAverage r) ?_).trans ((fourthMonomial_310 r).trans ?_)
    · funext k; simp only [coordinateMonomial]; ring
    · ring
  case «0».«0».«0» =>
    refine (congrArg (sphericalAverage r) ?_).trans ((fourthMonomial_400 r).trans ?_)
    · funext k; simp only [coordinateMonomial]; ring
    · ring

private theorem sphericalAverage_fourthMoment_1 (r : ℝ) (j a b : Fin 3) :
    sphericalAverage r (fun k => k 1 * k j * k a * k b) =
      r ^ 4 / 15 * ((if 1 = j ∧ a = b then 1 else 0) +
        (if 1 = a ∧ j = b then 1 else 0) + (if 1 = b ∧ j = a then 1 else 0)) := by
  fin_cases j <;> fin_cases a <;> fin_cases b <;> norm_num
  case «0».«2».«2» | «2».«0».«2» | «2».«2».«0» =>
    refine (congrArg (sphericalAverage r) ?_).trans ((fourthMonomial_112 r).trans ?_)
    · funext k; simp only [coordinateMonomial]; ring
    · ring
  case «0».«1».«2» | «0».«2».«1» | «1».«0».«2» | «1».«2».«0» | «2».«0».«1» | «2».«1».«0» =>
    refine (congrArg (sphericalAverage r) ?_).trans ((fourthMonomial_121 r).trans ?_)
    · funext k; simp only [coordinateMonomial]; ring
    · ring
  case «0».«1».«1» | «1».«0».«1» | «1».«1».«0» =>
    refine (congrArg (sphericalAverage r) ?_).trans ((fourthMonomial_130 r).trans ?_)
    · funext k; simp only [coordinateMonomial]; ring
    · ring
  case «0».«0».«2» | «0».«2».«0» | «2».«0».«0» =>
    refine (congrArg (sphericalAverage r) ?_).trans ((fourthMonomial_211 r).trans ?_)
    · funext k; simp only [coordinateMonomial]; ring
    · ring
  case «0».«0».«1» | «0».«1».«0» | «1».«0».«0» =>
    refine (congrArg (sphericalAverage r) ?_).trans ((fourthMonomial_220 r).trans ?_)
    · funext k; simp only [coordinateMonomial]; ring
    · ring
  case «0».«0».«0» =>
    refine (congrArg (sphericalAverage r) ?_).trans ((fourthMonomial_310 r).trans ?_)
    · funext k; simp only [coordinateMonomial]; ring
    · ring
  case «1».«1».«1» =>
    refine (congrArg (sphericalAverage r) ?_).trans ((fourthMonomial_040 r).trans ?_)
    · funext k; simp only [coordinateMonomial]; ring
    · ring
  case «1».«1».«2» | «1».«2».«1» | «2».«1».«1» =>
    refine (congrArg (sphericalAverage r) ?_).trans ((fourthMonomial_031 r).trans ?_)
    · funext k; simp only [coordinateMonomial]; ring
    · ring
  case «1».«2».«2» | «2».«1».«2» | «2».«2».«1» =>
    refine (congrArg (sphericalAverage r) ?_).trans ((fourthMonomial_022 r).trans ?_)
    · funext k; simp only [coordinateMonomial]; ring
    · ring
  case «2».«2».«2» =>
    refine (congrArg (sphericalAverage r) ?_).trans ((fourthMonomial_013 r).trans ?_)
    · funext k; simp only [coordinateMonomial]; ring
    · ring

private theorem sphericalAverage_fourthMoment_2 (r : ℝ) (j a b : Fin 3) :
    sphericalAverage r (fun k => k 2 * k j * k a * k b) =
      r ^ 4 / 15 * ((if 2 = j ∧ a = b then 1 else 0) +
        (if 2 = a ∧ j = b then 1 else 0) + (if 2 = b ∧ j = a then 1 else 0)) := by
  fin_cases j <;> fin_cases a <;> fin_cases b <;> norm_num
  case «0».«2».«2» | «2».«0».«2» | «2».«2».«0» =>
    refine (congrArg (sphericalAverage r) ?_).trans ((fourthMonomial_103 r).trans ?_)
    · funext k; simp only [coordinateMonomial]; ring
    · ring
  case «0».«1».«2» | «0».«2».«1» | «1».«0».«2» | «1».«2».«0» | «2».«0».«1» | «2».«1».«0» =>
    refine (congrArg (sphericalAverage r) ?_).trans ((fourthMonomial_112 r).trans ?_)
    · funext k; simp only [coordinateMonomial]; ring
    · ring
  case «0».«1».«1» | «1».«0».«1» | «1».«1».«0» =>
    refine (congrArg (sphericalAverage r) ?_).trans ((fourthMonomial_121 r).trans ?_)
    · funext k; simp only [coordinateMonomial]; ring
    · ring
  case «0».«0».«2» | «0».«2».«0» | «2».«0».«0» =>
    refine (congrArg (sphericalAverage r) ?_).trans ((fourthMonomial_202 r).trans ?_)
    · funext k; simp only [coordinateMonomial]; ring
    · ring
  case «0».«0».«1» | «0».«1».«0» | «1».«0».«0» =>
    refine (congrArg (sphericalAverage r) ?_).trans ((fourthMonomial_211 r).trans ?_)
    · funext k; simp only [coordinateMonomial]; ring
    · ring
  case «0».«0».«0» =>
    refine (congrArg (sphericalAverage r) ?_).trans ((fourthMonomial_301 r).trans ?_)
    · funext k; simp only [coordinateMonomial]; ring
    · ring
  case «1».«1».«1» =>
    refine (congrArg (sphericalAverage r) ?_).trans ((fourthMonomial_031 r).trans ?_)
    · funext k; simp only [coordinateMonomial]; ring
    · ring
  case «1».«1».«2» | «1».«2».«1» | «2».«1».«1» =>
    refine (congrArg (sphericalAverage r) ?_).trans ((fourthMonomial_022 r).trans ?_)
    · funext k; simp only [coordinateMonomial]; ring
    · ring
  case «1».«2».«2» | «2».«1».«2» | «2».«2».«1» =>
    refine (congrArg (sphericalAverage r) ?_).trans ((fourthMonomial_013 r).trans ?_)
    · funext k; simp only [coordinateMonomial]; ring
    · ring
  case «2».«2».«2» =>
    refine (congrArg (sphericalAverage r) ?_).trans ((fourthMonomial_004 r).trans ?_)
    · funext k; simp only [coordinateMonomial]; ring
    · ring

/-- A Cartesian fourth moment is the sum of the three Kronecker-delta
pairings, each weighted by r⁴/15 in the continuous spherical chart. -/
theorem sphericalAverage_fourthMoment (r : ℝ) (i j a b : Fin 3) :
    sphericalAverage r (fun k => k i * k j * k a * k b) =
      r ^ 4 / 15 * ((if i = j ∧ a = b then 1 else 0) +
        (if i = a ∧ j = b then 1 else 0) + (if i = b ∧ j = a then 1 else 0)) := by
  fin_cases i
  · exact sphericalAverage_fourthMoment_0 r j a b
  · exact sphericalAverage_fourthMoment_1 r j a b
  · exact sphericalAverage_fourthMoment_2 r j a b

/-- A finite linear combination of degree-four coordinate products may
be integrated term by term. The latitude factors prove integrability
without a boundedness assumption on arbitrary test functions. -/
theorem sphericalAverage_sum_fourth {ι : Type*} [Fintype ι]
    (r : ℝ) (w : ι → ℝ) (i j a b : ι → Fin 3) :
    sphericalAverage r (fun k => ∑ l, w l * (k (i l) * k (j l) * k (a l) * k (b l))) =
      ∑ l, w l * sphericalAverage r (fun k => k (i l) * k (j l) * k (a l) * k (b l)) := by
  let u (θ : ℝ) : Fin 3 → ℝ := ![r * Real.sin θ, r * Real.sin θ, r * Real.cos θ]
  let v (φ : ℝ) : Fin 3 → ℝ := ![Real.cos φ, Real.sin φ, 1]
  have hu (d : Fin 3) : Continuous (fun θ => u θ d) := by
    fin_cases d
    · exact continuous_const.mul Real.continuous_sin
    · exact continuous_const.mul Real.continuous_sin
    · exact continuous_const.mul Real.continuous_cos
  have hv (d : Fin 3) : Continuous (fun φ => v φ d) := by
    fin_cases d
    · exact Real.continuous_cos
    · exact Real.continuous_sin
    · exact continuous_const
  have huv (d : Fin 3) (θ φ : ℝ) : sphericalMomentum r θ φ d = u θ d * v φ d := by
    fin_cases d <;> simp [sphericalMomentum, u, v]
  let U (l : ι) (θ : ℝ) := u θ (i l) * u θ (j l) * u θ (a l) * u θ (b l)
  let V (l : ι) (φ : ℝ) := v φ (i l) * v φ (j l) * v φ (a l) * v φ (b l)
  have hprod (l : ι) (θ φ : ℝ) :
      sphericalMomentum r θ φ (i l) * sphericalMomentum r θ φ (j l) *
        sphericalMomentum r θ φ (a l) * sphericalMomentum r θ φ (b l) =
        U l θ * V l φ := by simp only [huv, U, V]; ring
  have hU (l : ι) : Continuous (U l) := by
    exact (((hu _).mul (hu _)).mul (hu _)).mul (hu _)
  have hV (l : ι) : Continuous (V l) := by
    exact (((hv _).mul (hv _)).mul (hv _)).mul (hv _)
  unfold sphericalAverage
  simp_rw [hprod]
  have hφ (θ : ℝ) :
      (∫ φ in (0 : ℝ)..(2 * Real.pi), ∑ l, w l * (U l θ * V l φ)) =
        ∑ l, w l * (U l θ * ∫ φ in (0 : ℝ)..(2 * Real.pi), V l φ) := by
    rw [intervalIntegral.integral_finsetSum]
    · simp_rw [intervalIntegral.integral_const_mul]
    · intro l _
      exact ((hV l).const_mul _ |>.const_mul _).intervalIntegrable _ _
  simp_rw [hφ, intervalIntegral.integral_const_mul, Finset.sum_mul]
  have hθ : (∫ θ in (0 : ℝ)..Real.pi, ∑ l, w l *
      (U l θ * ∫ φ in (0 : ℝ)..(2 * Real.pi), V l φ) * Real.sin θ) =
      ∑ l, ∫ θ in (0 : ℝ)..Real.pi, w l *
        (U l θ * ∫ φ in (0 : ℝ)..(2 * Real.pi), V l φ) * Real.sin θ := by
    apply intervalIntegral.integral_finsetSum
    intro l _
    exact (((hU l).mul continuous_const).const_mul _ |>.mul Real.continuous_sin).intervalIntegrable _ _
  rw [hθ, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro l _
  simp_rw [mul_assoc (w l), intervalIntegral.integral_const_mul, mul_div_assoc]

end SphericalMoments
