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

/-- Continuity of the spherical chart at fixed radius. -/
theorem continuous_sphericalMomentum (r : ℝ) :
    Continuous (fun p : ℝ × ℝ => sphericalMomentum r p.1 p.2) := by
  apply continuous_pi
  intro i
  fin_cases i
  · exact (continuous_const.mul (Real.continuous_sin.comp continuous_fst)).mul
      (Real.continuous_cos.comp continuous_snd)
  · exact (continuous_const.mul (Real.continuous_sin.comp continuous_fst)).mul
      (Real.continuous_sin.comp continuous_snd)
  · exact continuous_const.mul (Real.continuous_cos.comp continuous_fst)

/-- The unnormalized azimuthal integral at a fixed polar angle. -/
noncomputable def latitudeIntegral (r : ℝ) (f : (Fin 3 → ℝ) → ℝ) (θ : ℝ)
    (_hi : IntervalIntegrable (fun φ => f (sphericalMomentum r θ φ)) volume 0 (2 * Real.pi)) : ℝ :=
  ∫ φ in (0 : ℝ)..(2 * Real.pi), f (sphericalMomentum r θ φ)

/-- The two integrability conditions for an iterated spherical-coordinate average.
The polar integral includes the area-element weight. -/
structure SphericalIntegrable (r : ℝ) (f : (Fin 3 → ℝ) → ℝ) : Prop where
  latitude : ∀ θ, IntervalIntegrable (fun φ => f (sphericalMomentum r θ φ)) volume 0 (2 * Real.pi)
  polar : IntervalIntegrable (fun θ => latitudeIntegral r f θ (latitude θ) * Real.sin θ)
    volume 0 Real.pi

theorem intervalIntegrable_latitude (r : ℝ) {f : (Fin 3 → ℝ) → ℝ} (hf : Continuous f)
    (θ : ℝ) :
    IntervalIntegrable (fun φ => f (sphericalMomentum r θ φ)) volume 0 (2 * Real.pi) :=
  ((hf.comp (continuous_sphericalMomentum r)).comp
    (continuous_const.prodMk continuous_id)).intervalIntegrable _ _

theorem continuous_latitudeIntegral (r : ℝ) {f : (Fin 3 → ℝ) → ℝ} (hf : Continuous f) :
    Continuous (fun θ => latitudeIntegral r f θ (intervalIntegrable_latitude r hf θ)) :=
  intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (f := fun θ φ => f (sphericalMomentum r θ φ))
    (hf.comp (continuous_sphericalMomentum r)) _ _

theorem SphericalIntegrable.of_continuous {r : ℝ} {f : (Fin 3 → ℝ) → ℝ} (hf : Continuous f) :
    SphericalIntegrable r f :=
  ⟨intervalIntegrable_latitude r hf,
    ((continuous_latitudeIntegral r hf).mul Real.continuous_sin).intervalIntegrable _ _⟩

/-- Normalized angular average. Continuous test functions automatically discharge both
integrability conditions. Discontinuous functions can supply the two proofs directly. -/
noncomputable def sphericalAverage (r : ℝ) (f : (Fin 3 → ℝ) → ℝ)
    (hf : SphericalIntegrable r f := by apply SphericalIntegrable.of_continuous; fun_prop) : ℝ :=
  have _hi := hf.polar
  (∫ θ in (0 : ℝ)..Real.pi, latitudeIntegral r f θ (hf.latitude θ) * Real.sin θ) / (4 * Real.pi)

theorem sphericalAverage_congr {r : ℝ} {f g : (Fin 3 → ℝ) → ℝ}
    {hf : SphericalIntegrable r f} {hg : SphericalIntegrable r g}
    (h : ∀ k, f k = g k) : sphericalAverage r f hf = sphericalAverage r g hg := by
  obtain rfl := funext h
  rfl

/-- Finite weighted sums of continuous test functions commute with the normalized
spherical-coordinate average. The coefficients need not be positive or normalized. -/
theorem sphericalAverage_sum_mul {ι : Type*} [Fintype ι] (r : ℝ) (w : ι → ℝ)
    (f : ι → (Fin 3 → ℝ) → ℝ) (hf : ∀ l, Continuous (f l)) :
    sphericalAverage r (fun k => ∑ l, w l * f l k)
      (.of_continuous (continuous_finsetSum _ fun l _ => continuous_const.mul (hf l))) =
      ∑ l, w l * sphericalAverage r (f l) (.of_continuous (hf l)) := by
  have hchart := continuous_sphericalMomentum r
  have _hslice (l : ι) (θ : ℝ) := intervalIntegrable_latitude r (hf l) θ
  have hinner (l : ι) : Continuous (fun θ => ∫ φ in (0 : ℝ)..(2 * Real.pi),
      f l (sphericalMomentum r θ φ)) := continuous_latitudeIntegral r (hf l)
  unfold sphericalAverage latitudeIntegral
  have hφ (θ : ℝ) : (∫ φ in (0 : ℝ)..(2 * Real.pi), ∑ l, w l * f l (sphericalMomentum r θ φ)) =
      ∑ l, w l * ∫ φ in (0 : ℝ)..(2 * Real.pi), f l (sphericalMomentum r θ φ) := by
    rw [intervalIntegral.integral_finsetSum]
    · simp only [intervalIntegral.integral_const_mul]
    · intro l _
      exact ((((hf l).comp hchart).comp (continuous_const.prodMk continuous_id)).const_mul _).intervalIntegrable _ _
  simp_rw [hφ, Finset.sum_mul, mul_assoc]
  rw [intervalIntegral.integral_finsetSum, Finset.sum_div]
  · simp only [intervalIntegral.integral_const_mul, mul_div_assoc]
  · intro l _
    exact (((hinner l).mul Real.continuous_sin).const_mul _).intervalIntegrable _ _

/-- The first Cartesian moment of a latitude circle, paired against any direction. -/
theorem integral_dotProduct_sphericalMomentum (x : Fin 3 → ℝ) (r θ : ℝ) :
    (∫ φ in (0 : ℝ)..(2 * Real.pi), x ⬝ᵥ sphericalMomentum r θ φ) =
      2 * Real.pi * r * Real.cos θ * x 2 := by
  have _hi : IntervalIntegrable (fun φ => x ⬝ᵥ sphericalMomentum r θ φ) volume 0 (2 * Real.pi) :=
    intervalIntegrable_latitude r (f := fun k => x ⬝ᵥ k)
      (by simp only [dotProduct, Fin.sum_univ_three]; fun_prop) θ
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
  have _hi : IntervalIntegrable
      (fun φ => (x ⬝ᵥ sphericalMomentum r θ φ) * (y ⬝ᵥ sphericalMomentum r θ φ))
      volume 0 (2 * Real.pi) :=
    intervalIntegrable_latitude r (f := fun k => (x ⬝ᵥ k) * (y ⬝ᵥ k))
      (by simp only [dotProduct, Fin.sum_univ_three]; fun_prop) θ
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
  have _hexp := _hi.congr (fun φ _ => h φ)
  simp_rw [h]
  simp (disch := exact Continuous.intervalIntegrable (by fun_prop) _ _) only
    [intervalIntegral.integral_add, intervalIntegral.integral_const_mul,
     integral_cos_sq, integral_sin_sq, integral_sin_mul_cos₁, integral_cos,
     integral_sin, intervalIntegral.integral_const]
  simp [s, c, mul_pow, Real.sin_sq, dotProduct, Fin.sum_univ_three]
  ring

private theorem integral_sin_five :
    (∫ θ in (0 : ℝ)..Real.pi, Real.sin θ ^ 5) = 16 / 15 := by
  have _hi : IntervalIntegrable (fun x => Real.sin x ^ 5) volume 0 Real.pi :=
    Continuous.intervalIntegrable (by fun_prop) _ _
  convert (integral_sin_pow_odd (n := 2)) using 1
  norm_num

private theorem integral_sin_three_mul_cos_sq :
    (∫ θ in (0 : ℝ)..Real.pi,
       Real.sin θ ^ 3 * Real.cos θ ^ 2) = 4 / 15 := by
  have _hi : IntervalIntegrable (fun x => Real.sin x ^ 3 * Real.cos x ^ 2) volume 0 Real.pi :=
    Continuous.intervalIntegrable (by fun_prop) _ _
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
  have _hi : IntervalIntegrable (fun x => Real.sin x * Real.cos x ^ 4) volume 0 Real.pi :=
    Continuous.intervalIntegrable (by fun_prop) _ _
  convert integral_sin_pow_odd_mul_cos_pow (a := (0 : ℝ)) (b := Real.pi) 0 4 using 1 <;>
    norm_num [integral_pow]

private theorem integral_cos_four_full :
    (∫ φ in (0 : ℝ)..(2 * Real.pi), Real.cos φ ^ 4) = 3 * Real.pi / 4 := by
  have _hi : IntervalIntegrable (fun x => Real.cos x ^ 4) volume 0 (2 * Real.pi) :=
    Continuous.intervalIntegrable (by fun_prop) _ _
  rw [integral_cos_pow (n := 2)]
  simp [integral_cos_sq]
  ring

private theorem integral_sin_four_full :
    (∫ φ in (0 : ℝ)..(2 * Real.pi), Real.sin φ ^ 4) = 3 * Real.pi / 4 := by
  have _hi : IntervalIntegrable (fun x => Real.sin x ^ 4) volume 0 (2 * Real.pi) :=
    Continuous.intervalIntegrable (by fun_prop) _ _
  rw [integral_sin_pow (n := 2)]
  simp [integral_sin_sq]
  ring

private theorem integral_sin_sq_mul_cos_sq_full :
    (∫ φ in (0 : ℝ)..(2 * Real.pi),
       Real.sin φ ^ 2 * Real.cos φ ^ 2) = Real.pi / 4 := by
  have _hi : IntervalIntegrable (fun x => Real.sin x ^ 2 * Real.cos x ^ 2) volume 0 (2 * Real.pi) :=
    Continuous.intervalIntegrable (by fun_prop) _ _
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

@[fun_prop]
theorem continuous_evenQuarticPolynomial (a b c d e f : ℝ) :
    Continuous (evenQuarticPolynomial a b c d e f) := by
  unfold evenQuarticPolynomial
  fun_prop

/-- The normalized continuous spherical-coordinate average of any coordinate-even
homogeneous quartic, evaluated independently of the finite cubature. -/
theorem sphericalAverage_evenQuarticPolynomial (r a b c d e f : ℝ) :
    sphericalAverage r (evenQuarticPolynomial a b c d e f) =
      r ^ 4 / 5 * (a + b + c) + r ^ 4 / 15 * (d + e + f) := by
  have hc := continuous_evenQuarticPolynomial a b c d e f
  have _hi := intervalIntegrable_latitude r hc
  have _ho := ((continuous_latitudeIntegral r hc).mul Real.continuous_sin).intervalIntegrable
    (μ := volume) 0 Real.pi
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
    have _hexp := (_hi θ).congr (fun φ _ => hpoint φ)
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
  have _hout := _ho.congr (fun θ _ => hφ θ)
  unfold sphericalAverage latitudeIntegral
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
    sphericalAverage_congr fun _ => mul_comm _ _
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

@[fun_prop]
theorem continuous_coordinateMonomial (a b c : ℕ) : Continuous (coordinateMonomial a b c) := by
  unfold coordinateMonomial
  fun_prop

/-- Factor every latitude integral into its polar monomial and an azimuthal
constant. -/
theorem integral_coordinateMonomial_sphericalMomentum
    (r θ : ℝ) (a b c : ℕ) :
    (∫ φ in (0 : ℝ)..(2 * Real.pi), coordinateMonomial a b c (sphericalMomentum r θ φ)) =
      ((r * Real.sin θ)^a * (r * Real.sin θ)^b * (r * Real.cos θ)^c) *
        ∫ φ in (0 : ℝ)..(2 * Real.pi), Real.sin φ ^ b * Real.cos φ ^ a := by
  have _hi := intervalIntegrable_latitude r (continuous_coordinateMonomial a b c) θ
  have _htrig : IntervalIntegrable (fun φ => Real.sin φ ^ b * Real.cos φ ^ a)
      volume 0 (2 * Real.pi) := Continuous.intervalIntegrable (by fun_prop) _ _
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
  have hc := continuous_coordinateMonomial (2 * a + 1) b c
  have _hi := intervalIntegrable_latitude r hc
  have _ho := ((continuous_latitudeIntegral r hc).mul Real.continuous_sin).intervalIntegrable
    (μ := volume) 0 Real.pi
  unfold sphericalAverage latitudeIntegral
  simp only [integral_coordinateMonomial_sphericalMomentum, integral_sin_pow_mul_cos_pow_odd,
    Real.sin_zero, Real.sin_two_pi, intervalIntegral.integral_same, mul_zero, zero_mul,
    intervalIntegral.integral_zero, zero_div]

private theorem sphericalAverage_coordinateMonomial_odd_y
    (r : ℝ) (a b c : ℕ) :
    sphericalAverage r (coordinateMonomial a (2 * b + 1) c) = 0 := by
  have hc := continuous_coordinateMonomial a (2 * b + 1) c
  have _hi := intervalIntegrable_latitude r hc
  have _ho := ((continuous_latitudeIntegral r hc).mul Real.continuous_sin).intervalIntegrable
    (μ := volume) 0 Real.pi
  unfold sphericalAverage latitudeIntegral
  simp only [integral_coordinateMonomial_sphericalMomentum, integral_sin_pow_odd_mul_cos_pow,
    Real.cos_zero, Real.cos_two_pi, intervalIntegral.integral_same, mul_zero, zero_mul,
    intervalIntegral.integral_zero, zero_div]

/-- A Cartesian fourth moment is the sum of the three Kronecker-delta
pairings, each weighted by r⁴/15 in the continuous spherical chart. -/
theorem sphericalAverage_fourthMoment (r : ℝ) (i j a b : Fin 3) :
    sphericalAverage r (fun k => k i * k j * k a * k b) =
      r ^ 4 / 15 * ((if i = j ∧ a = b then 1 else 0) +
        (if i = a ∧ j = b then 1 else 0) + (if i = b ∧ j = a then 1 else 0)) := by
  -- Classify a quartic monomial by its exponents, rather than by the order
  -- in which its four factors occur. Odd x or y powers integrate to zero.
  let weight (x y z : ℕ) : ℕ :=
    if x % 2 = 1 ∨ y % 2 = 1 then 0 else if x = 4 ∨ y = 4 ∨ z = 4 then 3 else 1
  have moment (x y z : ℕ) (h : x + y + z = 4) :
      sphericalAverage r (coordinateMonomial x y z) = r ^ 4 / 15 * weight x y z := by
    by_cases hx : x % 2 = 1
    · obtain ⟨a, ha⟩ : ∃ a : ℕ, 2 * a + 1 = x := by
        rcases (show x = 1 ∨ x = 3 by omega) with h₁ | h₃
        · exact ⟨0, h₁.symm⟩
        · exact ⟨1, h₃.symm⟩
      simpa [weight, hx, ha] using sphericalAverage_coordinateMonomial_odd_x r a y z
    by_cases hy : y % 2 = 1
    · obtain ⟨a, ha⟩ : ∃ a : ℕ, 2 * a + 1 = y := by
        rcases (show y = 1 ∨ y = 3 by omega) with h₁ | h₃
        · exact ⟨0, h₁.symm⟩
        · exact ⟨1, h₃.symm⟩
      simpa [weight, hy, ha] using sphericalAverage_coordinateMonomial_odd_y r x a z
    -- With even x and y powers, the only shapes are 4 or 2 + 2.
    have small (v : ℕ) (hv : v ≤ 4) (he : v % 2 ≠ 1) : v = 0 ∨ v = 2 ∨ v = 4 := by omega
    have hz : z = 4 - (x + y) := by omega
    subst z
    change sphericalAverage r (fun k => k 0 ^ x * k 1 ^ y * k 2 ^ (4 - (x + y))) = _
    rcases small x (by omega) hx with rfl | rfl | rfl <;>
      rcases small y (by omega) hy with rfl | rfl | rfl <;>
      first | omega | norm_num [weight, sphericalAverage_coordinate_four,
        sphericalAverage_coordinate_sq_mul_coordinate_sq]
    all_goals ring
  let e (t l : Fin 3) : ℕ := if l = t then 1 else 0
  let n (t i j a b : Fin 3) := e t i + e t j + e t a + e t b
  have coord (l : Fin 3) (k : Fin 3 → ℝ) :
      k l = coordinateMonomial (e 0 l) (e 1 l) (e 2 l) k := by
    fin_cases l <;> norm_num [e, coordinateMonomial]
  have product_eq : (fun k : Fin 3 → ℝ => k i * k j * k a * k b) =
      coordinateMonomial (n 0 i j a b) (n 1 i j a b) (n 2 i j a b) := by
    funext k
    rw [coord i k, coord j k, coord a k, coord b k]
    simp only [coordinateMonomial, n, pow_add]
    ac_rfl
  -- Pure finite counting: the number of equal-index pairings is the weight.
  have counts : ∀ i j a b : Fin 3,
      n 0 i j a b + n 1 i j a b + n 2 i j a b = 4 ∧
      weight (n 0 i j a b) (n 1 i j a b) (n 2 i j a b) =
        (if i = j ∧ a = b then 1 else 0) + (if i = a ∧ j = b then 1 else 0) +
        (if i = b ∧ j = a then 1 else 0) := by decide
  obtain ⟨total, pairings⟩ := counts i j a b
  refine (sphericalAverage_congr (hg := SphericalIntegrable.of_continuous
    (continuous_coordinateMonomial (n 0 i j a b) (n 1 i j a b) (n 2 i j a b)))
    (congrFun product_eq)).trans ?_
  rw [moment _ _ _ total, pairings]
  simp only [Nat.cast_add, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]

end SphericalMoments
