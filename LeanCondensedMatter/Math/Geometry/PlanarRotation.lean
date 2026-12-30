import Mathlib.Algebra.Group.Action.End
import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.LineDeriv.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring

set_option linter.style.header false

/-!
# Pullbacks by local planar rotations

The inverse rotation has tangent `(y, -x)` at angle zero. For a spatially
varying angle the signed Jacobian determines the first variation of the
half-density weight. All derivatives are pointwise.
-/

namespace PlanarRotation

/-- Rotate the argument of a function through the negative of the given angle. -/
noncomputable def inverse (angle : ℝ) (x : ℝ × ℝ) : ℝ × ℝ :=
  Real.cos angle • x + Real.sin angle • (x.2, -x.1)

/-- Inverse planar rotations compose by addition of angles. -/
theorem inverse_add (t s : ℝ) (x : ℝ × ℝ) :
    inverse (t + s) x =
      inverse t (inverse s x) := by
  apply Prod.ext <;>
    simp [inverse, Real.sin_add, Real.cos_add, smul_eq_mul] <;> ring

/-- The action on arguments of functions pulled back by spatial rotations. -/
noncomputable def inverseAction : Multiplicative ℝ →* Function.End (ℝ × ℝ) where
  toFun t := inverse t.toAdd
  map_one' := by
    funext x
    change inverse 0 x = x
    simp [inverse]
  map_mul' s t := funext (inverse_add s.toAdd t.toAdd)

/-- Differentiate inverse rotations along an affine spatial line with a varying angle. -/
private theorem affine_componentDerivatives
    (x v : ℝ × ℝ) {a : ℝ → ℝ} {da : ℝ} (ha : HasDerivAt a da 0) :
    let c := Real.cos (a 0)
    let s := Real.sin (a 0)
    HasDerivAt (fun r : ℝ => (inverse (a r) (x + r • v)).1)
      (c * v.1 + s * v.2 + da * (-s * x.1 + c * x.2)) 0 ∧
    HasDerivAt (fun r : ℝ => (inverse (a r) (x + r • v)).2)
      (c * v.2 - s * v.1 + da * (-s * x.2 - c * x.1)) 0 := by
  dsimp only
  have line (y w : ℝ) : HasDerivAt (fun r : ℝ => y + r * w) w 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const w).const_add y
  have h1 := line x.1 v.1
  have h2 := line x.2 v.2
  constructor
  · convert (ha.cos.mul h1).add (ha.sin.mul h2) using 1 <;> try funext r
    all_goals simp [inverse, smul_eq_mul]; ring
  · convert (ha.cos.mul h2).sub (ha.sin.mul h1) using 1 <;> try funext r
    all_goals simp [inverse, smul_eq_mul, sub_eq_add_neg]; ring

/-- Resolve the inverse-rotation tangent along the two coordinate directions. -/
theorem map_tangent {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    (D : (ℝ × ℝ) →L[ℝ] W) (x : ℝ × ℝ) :
    D (x.2, -x.1) = x.2 • D (1, 0) - x.1 • D (0, 1) := by
  rw [show (x.2, -x.1) = x.2 • ((1, 0) : ℝ × ℝ) - x.1 • ((0, 1) : ℝ × ℝ) by
    ext <;> simp, map_sub, map_smul, map_smul]

/-- Differentiate the pullback of a function at a fixed point and angular speed. -/
theorem hasDerivAt_pullback_zero {W : Type*}
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    (ψ : (ℝ × ℝ) → W) (x : ℝ × ℝ) (D : (ℝ × ℝ) →L[ℝ] W)
    (hψ : HasFDerivAt ψ D x) (speed : ℝ) :
    HasDerivAt (fun t : ℝ => ψ (inverse (t * speed) x))
      (speed • D (x.2, -x.1)) 0 := by
  have hbase : inverse (0 * speed) x = x := by
    simp [inverse]
  have ht : HasDerivAt (fun t : ℝ => t * speed) speed 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).mul_const speed
  have hpath : HasDerivAt (fun t : ℝ => inverse (t * speed) x)
      (speed • (x.2, -x.1)) 0 := by
    simpa [inverse, Pi.add_def] using
      (ht.cos.smul_const x).add (ht.sin.smul_const (x.2, -x.1))
  rw [← D.map_smul]
  exact HasFDerivAt.comp_hasDerivAt_of_eq (𝕜 := ℝ) (F := ℝ × ℝ) (E := W)
    (l := ψ) (l' := D) (f := fun t : ℝ => inverse (t * speed) x)
    (f' := speed • (x.2, -x.1)) 0 hψ hpath hbase.symm

/-- The signed Jacobian determinant of the local inverse rotation. Differentiability
of the angular speed at `x` supplies both derivatives in each coordinate column. -/
noncomputable def localJacobian (f : (ℝ × ℝ) → ℝ) (x : ℝ × ℝ)
    (hf : DifferentiableAt ℝ f x) (t : ℝ) : ℝ :=
  let column (v : ℝ × ℝ) : ℝ × ℝ :=
    let curve (r : ℝ) := inverse (t * f (x + r • v)) (x + r • v)
    have h := affine_componentDerivatives x v
      (HasDerivAt.const_mul t (hf.hasFDerivAt.hasLineDerivAt v))
    have _h₁ : DifferentiableAt ℝ (fun r => (curve r).1) 0 := h.1.differentiableAt
    have _h₂ : DifferentiableAt ℝ (fun r => (curve r).2) 0 := h.2.differentiableAt
    (deriv (fun r => (curve r).1) 0, deriv (fun r => (curve r).2) 0)
  let a := column (1, 0)
  let b := column (0, 1)
  a.1 * b.2 - b.1 * a.2

/-- The local inverse rotation has exact Jacobian `1 + t * Df(Jx)`.
Thus the first variation of the Jacobian is the divergence of the inverse
rotation vector field, rather than an operator-ordering assumption. -/
theorem localJacobian_eq
    (f : (ℝ × ℝ) → ℝ) (x : ℝ × ℝ) (Df : (ℝ × ℝ) →L[ℝ] ℝ)
    (hf : HasFDerivAt f Df x) (t : ℝ) :
    localJacobian f x hf.differentiableAt t = 1 + t * Df (x.2, -x.1) := by
  have hangle (v : ℝ × ℝ) :
      HasDerivAt (fun r : ℝ => t * f (x + r • v)) (t * Df v) 0 := by
    exact HasDerivAt.const_mul t (hf.hasLineDerivAt v)
  have h1 := affine_componentDerivatives x (1, 0) (hangle (1, 0))
  have h2 := affine_componentDerivatives x (0, 1) (hangle (0, 1))
  dsimp only at h1 h2
  simp only [zero_smul, add_zero] at h1 h2
  unfold localJacobian
  dsimp only
  rw [h1.1.deriv, h1.2.deriv, h2.1.deriv, h2.2.deriv]
  rw [map_tangent Df x]
  simp only [smul_eq_mul, mul_one, mul_zero, add_zero, zero_add, sub_zero, zero_sub]
  calc
    _ = (Real.sin (t * f x) ^ 2 + Real.cos (t * f x) ^ 2) *
        (1 + t * (x.2 * Df (1, 0) - x.1 * Df (0, 1))) := by ring
    _ = _ := by rw [Real.sin_sq_add_cos_sq, one_mul]

/-- The half-density uses the absolute Jacobian. Its sign is positive near zero,
so the derivative gives the symmetric combination of multiplication by `f` and
the constant-speed pullback derivative. -/
theorem hasDerivAt_halfDensityPullback_zero {W : Type*}
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    (ψ : (ℝ × ℝ) → W) (f : (ℝ × ℝ) → ℝ) (x : ℝ × ℝ)
    (Dψ : (ℝ × ℝ) →L[ℝ] W) (Df : (ℝ × ℝ) →L[ℝ] ℝ)
    (hψ : HasFDerivAt ψ Dψ x) (hf : HasFDerivAt f Df x) :
    HasDerivAt (fun t : ℝ => Real.sqrt |localJacobian f x hf.differentiableAt t| •
        ψ (inverse (t * f x) x))
      ((1 / 2 : ℝ) • (f x • deriv (fun t : ℝ => ψ (inverse t x)) 0 +
        deriv (fun t : ℝ => f (inverse t x) • ψ (inverse t x)) 0)) 0 := by
  have hlin : HasDerivAt (fun t : ℝ => 1 + t * Df (x.2, -x.1))
      (Df (x.2, -x.1)) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (Df (x.2, -x.1))).const_add 1
  have hweight : HasDerivAt (fun t : ℝ => Real.sqrt |localJacobian f x hf.differentiableAt t|)
      (Df (x.2, -x.1) / 2) 0 := by
    simp only [localJacobian_eq f x Df hf]
    have habs := (hlin.hasFDerivAt.abs_of_pos (by simp)).hasDerivAt
    have _hd : 2 * Real.sqrt |1 + 0 * Df (x.2, -x.1)| ≠ 0 := by simp
    simpa using habs.sqrt (by simp)
  have hdψ : HasDerivAt (fun t : ℝ => ψ (inverse t x))
      (Dψ (x.2, -x.1)) 0 := by
    simpa using hasDerivAt_pullback_zero ψ x Dψ hψ 1
  have hdf : HasDerivAt (fun t : ℝ => f (inverse t x))
      (Df (x.2, -x.1)) 0 := by
    simpa using hasDerivAt_pullback_zero f x Df hf 1
  have hproduct := hdf.smul hdψ
  change HasDerivAt (fun t : ℝ => f (inverse t x) • ψ (inverse t x)) _ 0 at hproduct
  rw [hdψ.deriv, hproduct.deriv]
  convert hweight.smul (hasDerivAt_pullback_zero ψ x Dψ hψ (f x)) using 1
  simp [inverse, localJacobian_eq f x Df hf]
  module

end PlanarRotation
