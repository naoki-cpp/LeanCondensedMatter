import LeanCondensedMatter.Math.Algebra.SymmetrizedProduct
import Mathlib.Algebra.Lie.OfAssociative
import Mathlib.Basic.Complex.Basic
import Mathlib.Tactic.Ext
import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Calculus.FDeriv.CompCLM

set_option linter.style.header false

/-!
# Single-particle orbital angular momentum in arbitrary directions

For complexified spatial directions `u` and `v`, with direction-linear position
and momentum operators `X` and `P`, define the alternating orbital quantity

```text
L(u,v) = X(u) P(v) - X(v) P(u).
```

This is an oriented-plane (bivector) component, requiring neither preferred
Cartesian axes nor a metric or orientation identifying bivectors with axial
vectors. For a chosen positively oriented Cartesian frame, `L(eₓ,eᵧ)` is the
usual `L_z`. The construction is natural under linear changes of directions.

When a localizer `M` commutes with both position components, its commutator
with `L(u,v)` depends only on the momentum-localizer commutators. Thus a
continuum orbital quantity does not automatically satisfy the commutation
hypothesis of the conventional localized-current theorem.

The operators are complex-linear endomorphisms on a shared invariant algebraic
domain. No unbounded-operator or second-quantization structure is assumed.
-/

namespace QuantumMechanics
namespace SingleParticle

attribute [local instance 100] LieRing.ofAssociativeRing

variable {E V : Type*}
variable [AddCommGroup E] [Module ℂ E]
variable [AddCommGroup V] [Module ℂ V]

/-- The oriented-plane orbital-angular-momentum component
`L(u,v) = X(u) P(v) - X(v) P(u)`.

`E` models complexified spatial directions; concrete continuum models can
supply position and momentum maps on a common invariant test-function space. -/
noncomputable def orbitalAngularMomentum
    (X P : E →ₗ[ℂ] (V →ₗ[ℂ] V)) (u v : E) : V →ₗ[ℂ] V :=
  (X u).comp (P v) - (X v).comp (P u)

/-- Orbital angular momentum vanishes on two equal directions. -/
@[simp] theorem orbitalAngularMomentum_self
    (X P : E →ₗ[ℂ] (V →ₗ[ℂ] V)) (u : E) :
    orbitalAngularMomentum X P u u = 0 := by
  simp [orbitalAngularMomentum]

/-- Reversing the orientation of a plane reverses its orbital component. -/
theorem orbitalAngularMomentum_swap
    (X P : E →ₗ[ℂ] (V →ₗ[ℂ] V)) (u v : E) :
    orbitalAngularMomentum X P v u = -orbitalAngularMomentum X P u v := by
  unfold orbitalAngularMomentum
  module

/-- The orbital component is natural under any linear reparametrization of
directions; it therefore does not depend on a chosen coordinate frame. -/
theorem orbitalAngularMomentum_comp
    {F : Type*} [AddCommGroup F] [Module ℂ F]
    (X P : E →ₗ[ℂ] (V →ₗ[ℂ] V)) (T : F →ₗ[ℂ] E) (u v : F) :
    orbitalAngularMomentum (X.comp T) (P.comp T) u v =
      orbitalAngularMomentum X P (T u) (T v) := by
  rfl

/-- Product expansion of a localization commutator with orbital angular momentum
in an arbitrary oriented plane. -/
theorem lie_orbitalAngularMomentum
    (M : V →ₗ[ℂ] V) (X P : E →ₗ[ℂ] (V →ₗ[ℂ] V)) (u v : E) :
    ⁅M, orbitalAngularMomentum X P u v⁆ =
      ((⁅M, X u⁆).comp (P v) + (X u).comp (⁅M, P v⁆)) -
        ((⁅M, X v⁆).comp (P u) + (X v).comp (⁅M, P u⁆)) := by
  ext w
  simp [orbitalAngularMomentum, LieRing.of_associative_ring_bracket,
    Module.End.mul_eq_comp]
  module

/-- When localization commutes with positions in the two directions,
only the momentum-localization commutators remain. -/
theorem lie_orbitalAngularMomentum_of_commutes_position
    (M : V →ₗ[ℂ] V) (X P : E →ₗ[ℂ] (V →ₗ[ℂ] V)) (u v : E)
    (hXu : ⁅M, X u⁆ = 0) (hXv : ⁅M, X v⁆ = 0) :
    ⁅M, orbitalAngularMomentum X P u v⁆ =
      (X u).comp (⁅M, P v⁆) - (X v).comp (⁅M, P u⁆) := by
  rw [lie_orbitalAngularMomentum, hXu, hXv]
  simp

/-- Supplied directional derivative-localizers `Du` and `Dv`
represent the momentum-localization commutators with a common coefficient `c`. -/
theorem lie_orbitalAngularMomentum_of_derivative_localizers
    (M : V →ₗ[ℂ] V) (X P : E →ₗ[ℂ] (V →ₗ[ℂ] V)) (u v : E)
    (Du Dv : V →ₗ[ℂ] V) (c : ℂ)
    (hXu : ⁅M, X u⁆ = 0) (hXv : ⁅M, X v⁆ = 0)
    (hPu : ⁅M, P u⁆ = c • Du) (hPv : ⁅M, P v⁆ = c • Dv) :
    ⁅M, orbitalAngularMomentum X P u v⁆ =
      (X u).comp (c • Dv) - (X v).comp (c • Du) := by
  rw [lie_orbitalAngularMomentum_of_commutes_position M X P u v hXu hXv,
    hPu, hPv]

/-- Exact obstruction to localizer commutation in an arbitrary oriented plane. -/
theorem lie_orbitalAngularMomentum_ne_zero_iff
    (M : V →ₗ[ℂ] V) (X P : E →ₗ[ℂ] (V →ₗ[ℂ] V)) (u v : E)
    (hXu : ⁅M, X u⁆ = 0) (hXv : ⁅M, X v⁆ = 0) :
    ⁅M, orbitalAngularMomentum X P u v⁆ ≠ 0 ↔
      (X u).comp (⁅M, P v⁆) - (X v).comp (⁅M, P u⁆) ≠ 0 := by
  rw [lie_orbitalAngularMomentum_of_commutes_position M X P u v hXu hXv]

/-- Continuum-sign specialization `P(w) = -i ℏ ∂_w`. The assumptions
identify the supplied directional localizer derivatives with the
momentum-localization commutators; no analytic domain result is asserted. -/
theorem lie_orbitalAngularMomentum_continuum_sign
    (M : V →ₗ[ℂ] V) (X P : E →ₗ[ℂ] (V →ₗ[ℂ] V)) (u v : E)
    (Du Dv : V →ₗ[ℂ] V) (ℏ : ℝ)
    (hXu : ⁅M, X u⁆ = 0) (hXv : ⁅M, X v⁆ = 0)
    (hPu : ⁅M, P u⁆ = (Complex.I * (ℏ : ℂ)) • Du)
    (hPv : ⁅M, P v⁆ = (Complex.I * (ℏ : ℂ)) • Dv) :
    ⁅M, orbitalAngularMomentum X P u v⁆ =
      (X u).comp ((Complex.I * (ℏ : ℂ)) • Dv) -
        (X v).comp ((Complex.I * (ℏ : ℂ)) • Du) := by
  exact lie_orbitalAngularMomentum_of_derivative_localizers
    M X P u v Du Dv (Complex.I * (ℏ : ℂ)) hXu hXv hPu hPv

/-- Localizing the continuum orbital generator by a multiplication operator gives its
left-localized action with the half-density correction. The supplied derivative-localizers
represent the directional product rule; no existence or differentiability of the underlying
diffeomorphism flow is assumed. -/
theorem orbitalAngularMomentum_symmetrizedLocalization_eq
    (M : V →ₗ[ℂ] V) (X P : E →ₗ[ℂ] (V →ₗ[ℂ] V)) (u v : E)
    (Du Dv : V →ₗ[ℂ] V) (ℏ : ℝ)
    (hXu : ⁅M, X u⁆ = 0) (hXv : ⁅M, X v⁆ = 0)
    (hPu : ⁅M, P u⁆ = (Complex.I * (ℏ : ℂ)) • Du)
    (hPv : ⁅M, P v⁆ = (Complex.I * (ℏ : ℂ)) • Dv) :
    LinearMap.symmetrizedProduct (K := ℂ) M (orbitalAngularMomentum X P u v) =
      M.comp (orbitalAngularMomentum X P u v) -
        (1 / 2 : ℂ) •
          ((X u).comp ((Complex.I * (ℏ : ℂ)) • Dv) -
            (X v).comp ((Complex.I * (ℏ : ℂ)) • Du)) := by
  rw [LinearMap.symmetrizedProduct_eq_mul_sub_half_lie,
    lie_orbitalAngularMomentum_continuum_sign M X P u v Du Dv ℏ hXu hXv hPu hPv,
    Module.End.mul_eq_comp]

/-- Canonical position-momentum commutators identify the orbital generator's infinitesimal
action on a position component. In orthonormal Cartesian directions the scalars are the
corresponding metric components times `iℏ`. This is a commutator identity on the algebraic
domain, not yet a differentiation theorem for finite rotations. -/
theorem lie_position_orbitalAngularMomentum_of_canonical
    (X P : E →ₗ[ℂ] (V →ₗ[ℂ] V)) (u v w : E) (a b : ℂ)
    (hXu : ⁅X w, X u⁆ = 0) (hXv : ⁅X w, X v⁆ = 0)
    (hPu : ⁅X w, P u⁆ = a • LinearMap.id)
    (hPv : ⁅X w, P v⁆ = b • LinearMap.id) :
    ⁅X w, orbitalAngularMomentum X P u v⁆ = b • X u - a • X v := by
  rw [lie_orbitalAngularMomentum_of_commutes_position (X w) X P u v hXu hXv,
    hPu, hPv]
  ext z
  simp

/-- Inverse rotation in the oriented Cartesian plane, specified independently of any
position or momentum operator. Wavefunctions transform by pullback along this map. -/
noncomputable def inversePlanarRotation (angle : ℝ) (x : ℝ × ℝ) : ℝ × ℝ :=
  Real.cos angle • x + Real.sin angle • (x.2, -x.1)

/-- Inverse planar rotations compose by addition of angles. -/
theorem inversePlanarRotation_add (t s : ℝ) (x : ℝ × ℝ) :
    inversePlanarRotation (t + s) x =
      inversePlanarRotation t (inversePlanarRotation s x) := by
  apply Prod.ext
  · simp [inversePlanarRotation, Real.sin_add, Real.cos_add, smul_eq_mul]
    ring
  · simp [inversePlanarRotation, Real.sin_add, Real.cos_add, smul_eq_mul]
    ring

/-- Infinitesimal inverse rotation of a point, allowing arbitrary real angular speed. -/
private theorem hasDerivAt_inversePlanarRotation_zero (x : ℝ × ℝ) (speed : ℝ) :
    HasDerivAt (fun t : ℝ => inversePlanarRotation (t * speed) x)
      (speed • (x.2, -x.1)) 0 := by
  have ht : HasDerivAt (fun t : ℝ => t * speed) speed 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).mul_const speed
  have hc : HasDerivAt (fun t : ℝ => Real.cos (t * speed)) 0 0 := by
    simpa [Function.comp_def] using (Real.hasDerivAt_cos (0 * speed)).comp 0 ht
  have hs : HasDerivAt (fun t : ℝ => Real.sin (t * speed)) speed 0 := by
    simpa [Function.comp_def] using (Real.hasDerivAt_sin (0 * speed)).comp 0 ht
  simpa [inversePlanarRotation] using
    (hc.smul_const x).add (hs.smul_const (x.2, -x.1))

/-- Pointwise derivative of the geometric pullback of a differentiable wavefunction.
The angular speed can depend on position; this theorem concerns a fixed position. -/
theorem hasDerivAt_planarRotationPullback_zero {W : Type*}
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    (ψ : (ℝ × ℝ) → W) (x : ℝ × ℝ) (D : (ℝ × ℝ) →L[ℝ] W)
    (hψ : HasFDerivAt ψ D x) (speed : ℝ) :
    HasDerivAt (fun t : ℝ => ψ (inversePlanarRotation (t * speed) x))
      (speed • D (x.2, -x.1)) 0 := by
  have hbase : inversePlanarRotation (0 * speed) x = x := by
    simp [inversePlanarRotation]
  have h := hψ
  rw [← hbase] at h
  simpa [Function.comp_def, map_smul] using
    h.comp_hasDerivAt 0 (hasDerivAt_inversePlanarRotation_zero x speed)

/-- The physical angular momentum obtained from the pullback derivative is the Cartesian
position-momentum expression. The representation assumptions concern only the individual
position and momentum actions, not angular momentum or its rotation law. -/
theorem orbitalAngularMomentum_eq_rotationDerivative
    (X P : E →ₗ[ℂ] (V →ₗ[ℂ] V)) (u v : E)
    (evaluate : V →ₗ[ℂ] ((ℝ × ℝ) → ℂ)) (ψ : V) (x : ℝ × ℝ)
    (D : (ℝ × ℝ) →L[ℝ] ℂ) (ℏ : ℝ)
    (hψ : HasFDerivAt (evaluate ψ) D x)
    (hXu : ∀ χ : V, evaluate (X u χ) x = (x.1 : ℂ) * evaluate χ x)
    (hXv : ∀ χ : V, evaluate (X v χ) x = (x.2 : ℂ) * evaluate χ x)
    (hPu : evaluate (P u ψ) x = -Complex.I * (ℏ : ℂ) * D (1, 0))
    (hPv : evaluate (P v ψ) x = -Complex.I * (ℏ : ℂ) * D (0, 1)) :
    evaluate (orbitalAngularMomentum X P u v ψ) x =
      Complex.I * (ℏ : ℂ) *
        deriv (fun t : ℝ => evaluate ψ (inversePlanarRotation t x)) 0 := by
  have hd : HasDerivAt (fun t : ℝ => evaluate ψ (inversePlanarRotation t x))
      (D (x.2, -x.1)) 0 := by
    simpa using hasDerivAt_planarRotationPullback_zero (evaluate ψ) x D hψ 1
  have hv : (x.2, -x.1) =
      x.2 • ((1, 0) : ℝ × ℝ) - x.1 • ((0, 1) : ℝ × ℝ) := by
    ext <;> simp
  rw [hd.deriv]
  simp only [orbitalAngularMomentum, LinearMap.sub_apply, LinearMap.comp_apply,
    map_sub, Pi.sub_apply, hXu, hXv, hPu, hPv]
  rw [hv, map_sub, map_smul, map_smul]
  simp only [Complex.real_smul]
  ring

/-- Directional derivatives of the two Cartesian components of a spatially varying
inverse rotation. The angle is `t * f(x)`, not an independently supplied generator. -/
private theorem localPlanarRotation_componentDerivatives
    (f : (ℝ × ℝ) → ℝ) (x v : ℝ × ℝ) (Df : (ℝ × ℝ) →L[ℝ] ℝ)
    (hf : HasFDerivAt f Df x) (t : ℝ) :
    let c := Real.cos (t * f x)
    let s := Real.sin (t * f x)
    HasDerivAt (fun r : ℝ =>
      (inversePlanarRotation (t * f (x + r • v)) (x + r • v)).1)
      (c * v.1 + s * v.2 + (t * Df v) * (-s * x.1 + c * x.2)) 0 ∧
    HasDerivAt (fun r : ℝ =>
      (inversePlanarRotation (t * f (x + r • v)) (x + r • v)).2)
      (c * v.2 - s * v.1 + (t * Df v) * (-s * x.2 - c * x.1)) 0 := by
  dsimp only
  have hx : HasDerivAt (fun r : ℝ => x + r • v) v 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add x
  have hf' : HasDerivAt (fun r : ℝ => f (x + r • v)) (Df v) 0 := by
    have h : HasFDerivAt f Df (x + (0 : ℝ) • v) := by simpa using hf
    exact h.comp_hasDerivAt 0 hx
  have ha := hf'.const_mul t
  have hc := (Real.hasDerivAt_cos (t * f (x + (0 : ℝ) • v))).comp 0 ha
  have hs := (Real.hasDerivAt_sin (t * f (x + (0 : ℝ) • v))).comp 0 ha
  have h1 : HasDerivAt (fun r : ℝ => x.1 + r * v.1) v.1 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const v.1).const_add x.1
  have h2 : HasDerivAt (fun r : ℝ => x.2 + r * v.2) v.2 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const v.2).const_add x.2
  constructor
  · convert (hc.mul h1).add (hs.mul h2) using 1
    · funext r
      simp [Function.comp_def, inversePlanarRotation, smul_eq_mul]
    · simp [Function.comp_def]
      ring
  · convert (hc.mul h2).sub (hs.mul h1) using 1
    · funext r
      simp [Function.comp_def, inversePlanarRotation, smul_eq_mul, sub_eq_add_neg]
      <;> ring
    · simp [Function.comp_def]
      ring

/-- The signed Jacobian determinant of the local inverse rotation in Cartesian
coordinates. Its columns are the derivatives along the two coordinate lines. -/
noncomputable def localPlanarRotationJacobian (f : (ℝ × ℝ) → ℝ) (x : ℝ × ℝ)
    (t : ℝ) : ℝ :=
  let a := fun r : ℝ => inversePlanarRotation
    (t * f (x + r • ((1, 0) : ℝ × ℝ))) (x + r • ((1, 0) : ℝ × ℝ))
  let b := fun r : ℝ => inversePlanarRotation
    (t * f (x + r • ((0, 1) : ℝ × ℝ))) (x + r • ((0, 1) : ℝ × ℝ))
  deriv (fun r => (a r).1) 0 * deriv (fun r => (b r).2) 0 -
    deriv (fun r => (b r).1) 0 * deriv (fun r => (a r).2) 0

/-- The local inverse rotation has exact Jacobian `1 + t * Df(Jx)`.
Thus the first variation of the Jacobian is the divergence of the inverse
rotation vector field, rather than an operator-ordering assumption. -/
theorem localPlanarRotationJacobian_eq
    (f : (ℝ × ℝ) → ℝ) (x : ℝ × ℝ) (Df : (ℝ × ℝ) →L[ℝ] ℝ)
    (hf : HasFDerivAt f Df x) (t : ℝ) :
    localPlanarRotationJacobian f x t = 1 + t * Df (x.2, -x.1) := by
  have h1 := localPlanarRotation_componentDerivatives f x (1, 0) Df hf t
  have h2 := localPlanarRotation_componentDerivatives f x (0, 1) Df hf t
  dsimp only at h1 h2
  unfold localPlanarRotationJacobian
  dsimp only
  rw [h1.1.deriv, h1.2.deriv, h2.1.deriv, h2.2.deriv]
  have hv : (x.2, -x.1) =
      x.2 • ((1, 0) : ℝ × ℝ) - x.1 • ((0, 1) : ℝ × ℝ) := by
    ext <;> simp
  rw [hv, map_sub, map_smul, map_smul]
  simp only [smul_eq_mul, mul_one, mul_zero, add_zero, zero_add, sub_zero, zero_sub]
  calc
    _ = (Real.sin (t * f x) ^ 2 + Real.cos (t * f x) ^ 2) *
        (1 + t * (x.2 * Df (1, 0) - x.1 * Df (0, 1))) := by ring
    _ = _ := by rw [Real.sin_sq_add_cos_sq, one_mul]

/-- A half-density pullback with the geometric weight's value and derivative supplied.
If the weight is the square root of the inverse map's Jacobian determinant, its first
variation is half the divergence of the inverse rotation vector field. The resulting
generator is precisely the symmetric localization of the global rotation generator.
This is a pointwise chain/product-rule theorem; the Jacobian and flow existence are
separate geometric obligations. -/
private theorem localPlanarRotationDerivative_eq_symmetrized
    (ψ : (ℝ × ℝ) → ℂ) (f : (ℝ × ℝ) → ℝ) (x : ℝ × ℝ)
    (Dψ : (ℝ × ℝ) →L[ℝ] ℂ) (Df : (ℝ × ℝ) →L[ℝ] ℝ)
    (hψ : HasFDerivAt ψ Dψ x) (hf : HasFDerivAt f Df x)
    (weight : ℝ → ℝ) (hw0 : weight 0 = 1)
    (hw : HasDerivAt weight (Df (x.2, -x.1) / 2) 0) :
    deriv (fun t : ℝ => (weight t : ℂ) *
      ψ (inversePlanarRotation (t * f x) x)) 0 =
      (1 / 2 : ℂ) * ((f x : ℂ) *
        deriv (fun t : ℝ => ψ (inversePlanarRotation t x)) 0 +
        deriv (fun t : ℝ => (f (inversePlanarRotation t x) : ℂ) *
          ψ (inversePlanarRotation t x)) 0) := by
  have hdψ : HasDerivAt (fun t : ℝ => ψ (inversePlanarRotation t x))
      (Dψ (x.2, -x.1)) 0 := by
    simpa using hasDerivAt_planarRotationPullback_zero ψ x Dψ hψ 1
  have hdf : HasDerivAt (fun t : ℝ => f (inversePlanarRotation t x))
      (Df (x.2, -x.1)) 0 := by
    simpa using hasDerivAt_planarRotationPullback_zero f x Df hf 1
  have hlocal := hw.ofReal_comp.mul
    (hasDerivAt_planarRotationPullback_zero ψ x Dψ hψ (f x))
  have hproduct := hdf.ofReal_comp.mul hdψ
  rw [hlocal.deriv, hdψ.deriv, hproduct.deriv]
  simp [inversePlanarRotation, hw0, Complex.real_smul]
  ring

/-- Local planar rotation acting on a wavefunction with its geometric half-density
weight. The exact Jacobian computation supplies the weight derivative and hence
the symmetric localization formula, without assuming it. The result is pointwise
at zero angle; global invertibility and the unitary realization on a Hilbert
space remain separate analytic questions. -/
theorem halfDensityPlanarRotationDerivative_eq_symmetrized
    (ψ : (ℝ × ℝ) → ℂ) (f : (ℝ × ℝ) → ℝ) (x : ℝ × ℝ)
    (Dψ : (ℝ × ℝ) →L[ℝ] ℂ) (Df : (ℝ × ℝ) →L[ℝ] ℝ)
    (hψ : HasFDerivAt ψ Dψ x) (hf : HasFDerivAt f Df x) :
    deriv (fun t : ℝ => (Real.sqrt (localPlanarRotationJacobian f x t) : ℂ) *
      ψ (inversePlanarRotation (t * f x) x)) 0 =
      (1 / 2 : ℂ) * ((f x : ℂ) *
        deriv (fun t : ℝ => ψ (inversePlanarRotation t x)) 0 +
        deriv (fun t : ℝ => (f (inversePlanarRotation t x) : ℂ) *
          ψ (inversePlanarRotation t x)) 0) := by
  have hlin : HasDerivAt (fun t : ℝ => 1 + t * Df (x.2, -x.1))
      (Df (x.2, -x.1)) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (Df (x.2, -x.1))).const_add 1
  have hweight : HasDerivAt (fun t : ℝ => Real.sqrt (localPlanarRotationJacobian f x t))
      (Df (x.2, -x.1) / 2) 0 := by
    simp only [localPlanarRotationJacobian_eq f x Df hf]
    have hs : HasDerivAt Real.sqrt (1 / 2)
        (1 + (0 : ℝ) * Df (x.2, -x.1)) := by
      simpa using (Real.hasDerivAt_sqrt (x := (1 : ℝ)) one_ne_zero)
    simpa [Function.comp_def, div_eq_mul_inv, mul_comm] using hs.comp 0 hlin
  exact localPlanarRotationDerivative_eq_symmetrized ψ f x Dψ Df hψ hf
    (fun t => Real.sqrt (localPlanarRotationJacobian f x t))
    (by simp [localPlanarRotationJacobian_eq f x Df hf]) hweight

/-- The geometric local rotation generator is the existing symmetrically localized orbital
observable in any supplied Cartesian differential representation on a common domain.
Position, momentum, and multiplication actions are the representation assumptions;
the operator ordering itself follows from the Jacobian-weighted pullback derivative. -/
theorem orbitalAngularMomentum_symmetrizedLocalization_eq_rotationDerivative
    (M : V →ₗ[ℂ] V) (X P : E →ₗ[ℂ] (V →ₗ[ℂ] V)) (u v : E)
    (evaluate : V →ₗ[ℂ] ((ℝ × ℝ) → ℂ)) (ψ : V) (x : ℝ × ℝ) (ℏ : ℝ)
    (f : (ℝ × ℝ) → ℝ) (Dψ DMψ : (ℝ × ℝ) →L[ℝ] ℂ)
    (Df : (ℝ × ℝ) →L[ℝ] ℝ)
    (hψ : HasFDerivAt (evaluate ψ) Dψ x)
    (hMψ : HasFDerivAt (evaluate (M ψ)) DMψ x)
    (hf : HasFDerivAt f Df x)
    (hM : ∀ χ : V, ∀ y, evaluate (M χ) y = (f y : ℂ) * evaluate χ y)
    (hXu : ∀ χ : V, evaluate (X u χ) x = (x.1 : ℂ) * evaluate χ x)
    (hXv : ∀ χ : V, evaluate (X v χ) x = (x.2 : ℂ) * evaluate χ x)
    (hP : ∀ (χ : V) (D : (ℝ × ℝ) →L[ℝ] ℂ), HasFDerivAt (evaluate χ) D x →
      evaluate (P u χ) x = -Complex.I * (ℏ : ℂ) * D (1, 0) ∧
      evaluate (P v χ) x = -Complex.I * (ℏ : ℂ) * D (0, 1)) :
    evaluate (LinearMap.symmetrizedProduct (K := ℂ) M
      (orbitalAngularMomentum X P u v) ψ) x =
      Complex.I * (ℏ : ℂ) * deriv (fun t : ℝ =>
        (Real.sqrt (localPlanarRotationJacobian f x t) : ℂ) *
          evaluate ψ (inversePlanarRotation (t * f x) x)) 0 := by
  have hp := hP ψ Dψ hψ
  have hmp := hP (M ψ) DMψ hMψ
  have hL := orbitalAngularMomentum_eq_rotationDerivative
    X P u v evaluate ψ x Dψ ℏ hψ hXu hXv hp.1 hp.2
  have hLM := orbitalAngularMomentum_eq_rotationDerivative
    X P u v evaluate (M ψ) x DMψ ℏ hMψ hXu hXv hmp.1 hmp.2
  have hfun : (fun t : ℝ => evaluate (M ψ) (inversePlanarRotation t x)) =
      (fun t : ℝ => (f (inversePlanarRotation t x) : ℂ) *
        evaluate ψ (inversePlanarRotation t x)) := by
    funext t
    exact hM ψ _
  rw [hfun] at hLM
  rw [halfDensityPlanarRotationDerivative_eq_symmetrized (evaluate ψ) f x Dψ Df hψ hf]
  simp only [LinearMap.symmetrizedProduct_apply, map_smul, map_add, Pi.smul_apply,
    Pi.add_apply, smul_eq_mul, hM, hL, hLM]
  ring

end SingleParticle
end QuantumMechanics
