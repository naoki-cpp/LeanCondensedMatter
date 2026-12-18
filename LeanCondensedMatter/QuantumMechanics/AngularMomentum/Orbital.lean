import LeanCondensedMatter.Math.Analysis.ConservationLaw.SymmetricLocalizationAlgebra
import LeanCondensedMatter.QuantumTheory.Dynamics.InfinitesimalGenerator
import Mathlib.Algebra.Lie.OfAssociative
import Mathlib.LinearAlgebra.Alternating.Basic
import Mathlib.Basic.Complex.Basic
import Mathlib.Tactic.Ext
import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.Analysis.Calculus.Deriv.Prod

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

Orbital currents use the generic `ConservationLaw.localizationCorrectionCurrentFlux`
and `QuantumTheory.ConservationLaw.heisenbergTransportFunctional` and `dipoleDerivative`
with the orbital observable substituted for the transported quantity. A nonzero
localization commutator alone does not imply a nonzero double-commutator correction.

The operators are complex-linear endomorphisms on a shared invariant algebraic
domain. No unbounded-operator or second-quantization structure is assumed.
-/

namespace QuantumMechanics
namespace SingleParticle

attribute [local instance 100] LieRing.ofAssociativeRing

variable {E V : Type*}
variable [AddCommGroup E] [Module ℂ E]
variable [AddCommGroup V] [Module ℂ V]

open scoped Matrix

/-- The orbital angular momentum is an alternating bilinear operator-valued
map on spatial directions, requiring no metric or choice of axes.
Its value on `![u, v]` is `X(u) P(v) - X(v) P(u)`.
The usual alternation and change-of-directions operations are provided by
Mathlib's `AlternatingMap`. -/
noncomputable def orbitalAngularMomentum
    (X P : E →ₗ[ℂ] (V →ₗ[ℂ] V)) : AlternatingMap ℂ E (V →ₗ[ℂ] V) (Fin 2) where
  toFun w := (X (w 0)).comp (P (w 1)) - (X (w 1)).comp (P (w 0))
  map_update_add' := by
    intro _ w i a b
    fin_cases i <;> ext z <;>
      simp [Function.update, map_add] <;> module
  map_update_smul' := by
    intro _ w i c a
    fin_cases i <;> ext z <;>
      simp [Function.update, map_smul] <;> module
  map_eq_zero_of_eq' := by
    intro w i j h hij
    fin_cases i <;> fin_cases j <;> simp_all

/-- Coordinate evaluation of the alternating orbital map. -/
theorem orbitalAngularMomentum_apply
    (X P : E →ₗ[ℂ] (V →ₗ[ℂ] V)) (u v : E) :
    orbitalAngularMomentum X P ![u, v] =
      (X u).comp (P v) - (X v).comp (P u) := rfl

/-- Product expansion of a localization commutator with orbital angular momentum
in an arbitrary oriented plane. -/
theorem lie_orbitalAngularMomentum
    (M : V →ₗ[ℂ] V) (X P : E →ₗ[ℂ] (V →ₗ[ℂ] V)) (u v : E) :
    ⁅M, orbitalAngularMomentum X P ![u, v]⁆ =
      ((⁅M, X u⁆).comp (P v) + (X u).comp (⁅M, P v⁆)) -
        ((⁅M, X v⁆).comp (P u) + (X v).comp (⁅M, P u⁆)) := by
  ext w
  simp [orbitalAngularMomentum_apply, LieRing.of_associative_ring_bracket,
    Module.End.mul_eq_comp]
  module

/-- When localization commutes with positions in the two directions,
only the momentum-localization commutators remain. -/
theorem lie_orbitalAngularMomentum_of_commutes_position
    (M : V →ₗ[ℂ] V) (X P : E →ₗ[ℂ] (V →ₗ[ℂ] V)) (u v : E)
    (hXu : ⁅M, X u⁆ = 0) (hXv : ⁅M, X v⁆ = 0) :
    ⁅M, orbitalAngularMomentum X P ![u, v]⁆ =
      (X u).comp (⁅M, P v⁆) - (X v).comp (⁅M, P u⁆) := by
  rw [lie_orbitalAngularMomentum, hXu, hXv]
  simp

section LocalizedTransport

open ConservationLaw

variable {Test OneForm : Type*}
variable [AddCommGroup Test] [Module ℂ Test] [AddCommGroup OneForm] [Module ℂ OneForm]
variable (X P : E →ₗ[ℂ] (V →ₗ[ℂ] V)) (u v : E) (ℏ : ℝ)

/-- For multiplication by a test localizer, `P = -iℏ ∂` gives the *positive*
coefficient in `[M,P] = iℏ ∂M`. The two derivative actions on the chosen
invariant domain are hypotheses, not unbounded operator identities. -/
theorem lie_orbitalAngularMomentum_of_derivative_localizers
    (M Du Dv : V →ₗ[ℂ] V) (hXu : ⁅M, X u⁆ = 0) (hXv : ⁅M, X v⁆ = 0)
    (hPu : ⁅M, P u⁆ = (Complex.I * (ℏ : ℂ)) • Du)
    (hPv : ⁅M, P v⁆ = (Complex.I * (ℏ : ℂ)) • Dv) :
    ⁅M, orbitalAngularMomentum X P ![u, v]⁆ =
      (Complex.I * (ℏ : ℂ)) • ((X u).comp Dv - (X v).comp Du) := by
  rw [lie_orbitalAngularMomentum_of_commutes_position M X P u v hXu hXv,
    hPu, hPv, smul_sub, LinearMap.comp_smul, LinearMap.comp_smul]

/-- The derivative-localizer contribution to the existing orbital current flux.
A nonzero inner commutator need not survive the outer velocity commutator. -/
theorem localizationCorrectionCurrentFlux_orbitalAngularMomentum
    (velocity : V →ₗ[ℂ] V) (N : OneForm →ₗ[ℂ] (V →ₗ[ℂ] V)) (α : OneForm)
    (Du Dv : V →ₗ[ℂ] V) (hXu : ⁅N α, X u⁆ = 0) (hXv : ⁅N α, X v⁆ = 0)
    (hPu : ⁅N α, P u⁆ = (Complex.I * (ℏ : ℂ)) • Du)
    (hPv : ⁅N α, P v⁆ = (Complex.I * (ℏ : ℂ)) • Dv) :
    localizationCorrectionCurrentFlux velocity (orbitalAngularMomentum X P ![u, v]) N α =
      ((1 / 4 : ℂ) * (Complex.I * (ℏ : ℂ))) • ⁅velocity, (X u).comp Dv - (X v).comp Du⁆ := by
  rw [localizationCorrectionCurrentFlux_apply,
    lie_orbitalAngularMomentum_of_derivative_localizers X P u v ℏ (N α) Du Dv hXu hXv hPu hPv,
    lie_smul, smul_smul]

/-- For nonzero `ℏ`, the conventional representative agrees with canonical weak
transport exactly when velocity commutes with the angular derivative on every
*exact differential*. Taking `L = δₕ ∘ M` gives the Heisenberg transport
functional. This does not select a unique current on all one-forms. -/
theorem orbitalTransport_eq_symmetrizedCurrentFlux_comp_iff
    (hℏ : ℏ ≠ 0) (velocity : V →ₗ[ℂ] V) (L : Test →ₗ[ℂ] (V →ₗ[ℂ] V))
    (d : Test →ₗ[ℂ] OneForm) (N : OneForm →ₗ[ℂ] (V →ₗ[ℂ] V))
    (hvelocity : L = (localizedQuantityFunctional N velocity).comp d)
    (Du Dv : Test → (V →ₗ[ℂ] V))
    (hXu : ∀ f, ⁅N (d f), X u⁆ = 0) (hXv : ∀ f, ⁅N (d f), X v⁆ = 0)
    (hPu : ∀ f, ⁅N (d f), P u⁆ = (Complex.I * (ℏ : ℂ)) • Du f)
    (hPv : ∀ f, ⁅N (d f), P v⁆ = (Complex.I * (ℏ : ℂ)) • Dv f) :
    localizedQuantityFunctional L (orbitalAngularMomentum X P ![u, v]) =
        (symmetrizedCurrentFlux velocity (orbitalAngularMomentum X P ![u, v]) N).comp d ↔
      ∀ f, ⁅velocity, (X u).comp (Dv f) - (X v).comp (Du f)⁆ = 0 := by
  rw [nestedSymmetrizedCurrentFlux_eq_comp L _ velocity d N hvelocity,
    nestedSymmetrizedCurrentFlux_eq_symmetrized_add_correction, LinearMap.ext_iff]
  simp only [LinearMap.comp_apply, LinearMap.add_apply, add_eq_left,
    fun f => localizationCorrectionCurrentFlux_orbitalAngularMomentum X P u v ℏ velocity N
      (d f) (Du f) (Dv f) (hXu f) (hXv f) (hPu f) (hPv f)]
  simp [hℏ]

end LocalizedTransport

/-- Canonical position-momentum commutators identify the orbital generator's infinitesimal
action on a position component. In orthonormal Cartesian directions the scalars are the
corresponding metric components times `iℏ`. This is a commutator identity on the algebraic
domain, not yet a differentiation theorem for finite rotations. -/
theorem lie_position_orbitalAngularMomentum_of_canonical
    (X P : E →ₗ[ℂ] (V →ₗ[ℂ] V)) (u v w : E) (a b : ℂ)
    (hXu : ⁅X w, X u⁆ = 0) (hXv : ⁅X w, X v⁆ = 0)
    (hPu : ⁅X w, P u⁆ = a • LinearMap.id)
    (hPv : ⁅X w, P v⁆ = b • LinearMap.id) :
    ⁅X w, orbitalAngularMomentum X P ![u, v]⁆ = b • X u - a • X v := by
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
  apply Prod.ext <;>
    simp [inversePlanarRotation, Real.sin_add, Real.cos_add, smul_eq_mul] <;> ring

/-- Differentiate inverse rotations along an affine spatial line with a varying angle. -/
private theorem inversePlanarRotation_affine_componentDerivatives
    (x v : ℝ × ℝ) {a : ℝ → ℝ} {da : ℝ} (ha : HasDerivAt a da 0) :
    let c := Real.cos (a 0)
    let s := Real.sin (a 0)
    HasDerivAt (fun r : ℝ => (inversePlanarRotation (a r) (x + r • v)).1)
      (c * v.1 + s * v.2 + da * (-s * x.1 + c * x.2)) 0 ∧
    HasDerivAt (fun r : ℝ => (inversePlanarRotation (a r) (x + r • v)).2)
      (c * v.2 - s * v.1 + da * (-s * x.2 - c * x.1)) 0 := by
  dsimp only
  have line (y w : ℝ) : HasDerivAt (fun r : ℝ => y + r * w) w 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const w).const_add y
  have h1 := line x.1 v.1
  have h2 := line x.2 v.2
  constructor
  · convert (ha.cos.mul h1).add (ha.sin.mul h2) using 1 <;> try funext r
    all_goals simp [inversePlanarRotation, smul_eq_mul]; ring
  · convert (ha.cos.mul h2).sub (ha.sin.mul h1) using 1 <;> try funext r
    all_goals simp [inversePlanarRotation, smul_eq_mul, sub_eq_add_neg]; ring

private theorem planarTangent_eq (x : ℝ × ℝ) :
    (x.2, -x.1) = x.2 • ((1, 0) : ℝ × ℝ) - x.1 • ((0, 1) : ℝ × ℝ) := by
  ext <;> simp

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
  have ht : HasDerivAt (fun t : ℝ => t * speed) speed 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).mul_const speed
  have hpath : HasDerivAt (fun t : ℝ => inversePlanarRotation (t * speed) x)
      (speed • (x.2, -x.1)) 0 := by
    simpa [inversePlanarRotation, Pi.add_def] using
      (ht.cos.smul_const x).add (ht.sin.smul_const (x.2, -x.1))
  rw [← D.map_smul]
  exact HasFDerivAt.comp_hasDerivAt_of_eq (𝕜 := ℝ) (F := ℝ × ℝ) (E := W)
    (l := ψ) (l' := D) (f := fun t : ℝ => inversePlanarRotation (t * speed) x)
    (f' := speed • (x.2, -x.1)) 0 hψ hpath hbase.symm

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
    evaluate (orbitalAngularMomentum X P ![u, v] ψ) x =
      (Complex.I * (ℏ : ℂ)) • deriv (fun t : ℝ => evaluate ψ (inversePlanarRotation t x)) 0 := by
  have hd : HasDerivAt (fun t : ℝ => evaluate ψ (inversePlanarRotation t x))
      (D (x.2, -x.1)) 0 := by
    simpa using hasDerivAt_planarRotationPullback_zero (evaluate ψ) x D hψ 1
  rw [hd.deriv]
  simp only [smul_eq_mul, orbitalAngularMomentum_apply, LinearMap.sub_apply, LinearMap.comp_apply,
    map_sub, Pi.sub_apply, hXu, hXv, hPu, hPv]
  rw [planarTangent_eq x, map_sub, map_smul, map_smul]
  simp only [Complex.real_smul]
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
  have hangle (v : ℝ × ℝ) :
      HasDerivAt (fun r : ℝ => t * f (x + r • v)) (t * Df v) 0 := by
    have hx : HasDerivAt (fun r : ℝ => x + r • v) v 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add x
    have hbase : x + (0 : ℝ) • v = x := by rw [zero_smul, add_zero]
    have hcomp : HasDerivAt (fun r : ℝ => f (x + r • v)) (Df v) 0 :=
      HasFDerivAt.comp_hasDerivAt_of_eq (𝕜 := ℝ) (F := ℝ × ℝ) (E := ℝ)
        (l := f) (l' := Df) (f := fun r : ℝ => x + r • v) (f' := v)
        0 hf hx hbase.symm
    exact hcomp.const_mul t
  have h1 := inversePlanarRotation_affine_componentDerivatives x (1, 0) (hangle (1, 0))
  have h2 := inversePlanarRotation_affine_componentDerivatives x (0, 1) (hangle (0, 1))
  dsimp only at h1 h2
  simp only [zero_smul, add_zero] at h1 h2
  unfold localPlanarRotationJacobian
  dsimp only
  rw [h1.1.deriv, h1.2.deriv, h2.1.deriv, h2.2.deriv]
  rw [planarTangent_eq x, map_sub, map_smul, map_smul]
  simp only [smul_eq_mul, mul_one, mul_zero, add_zero, zero_add, sub_zero, zero_sub]
  calc
    _ = (Real.sin (t * f x) ^ 2 + Real.cos (t * f x) ^ 2) *
        (1 + t * (x.2 * Df (1, 0) - x.1 * Df (0, 1))) := by ring
    _ = _ := by rw [Real.sin_sq_add_cos_sq, one_mul]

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
    simpa using hlin.sqrt (by simp)
  have hdψ : HasDerivAt (fun t : ℝ => ψ (inversePlanarRotation t x))
      (Dψ (x.2, -x.1)) 0 := by
    simpa using hasDerivAt_planarRotationPullback_zero ψ x Dψ hψ 1
  have hdf : HasDerivAt (fun t : ℝ => f (inversePlanarRotation t x))
      (Df (x.2, -x.1)) 0 := by
    simpa using hasDerivAt_planarRotationPullback_zero f x Df hf 1
  have hlocal := hweight.ofReal_comp.mul
    (hasDerivAt_planarRotationPullback_zero ψ x Dψ hψ (f x))
  have hproduct := hdf.ofReal_comp.mul hdψ
  change HasDerivAt (fun t : ℝ => (Real.sqrt (localPlanarRotationJacobian f x t) : ℂ) *
    ψ (inversePlanarRotation (t * f x) x)) _ 0 at hlocal
  change HasDerivAt (fun t : ℝ => (f (inversePlanarRotation t x) : ℂ) *
    ψ (inversePlanarRotation t x)) _ 0 at hproduct
  rw [hlocal.deriv, hdψ.deriv, hproduct.deriv]
  simp [inversePlanarRotation, localPlanarRotationJacobian_eq f x Df hf, Complex.real_smul]
  ring

/-- The geometric local rotation generator is the existing symmetrically localized orbital
observable in any supplied Cartesian differential representation on a common domain.
Position, momentum, and multiplication actions are the representation assumptions;
the localized state's derivative follows from the product rule, and operator ordering
follows from the Jacobian-weighted pullback derivative. -/
theorem orbitalAngularMomentum_symmetrizedLocalization_eq_rotationDerivative
    (M : V →ₗ[ℂ] V) (X P : E →ₗ[ℂ] (V →ₗ[ℂ] V)) (u v : E)
    (evaluate : V →ₗ[ℂ] ((ℝ × ℝ) → ℂ)) (ψ : V) (x : ℝ × ℝ) (ℏ : ℝ)
    (f : (ℝ × ℝ) → ℝ) (Dψ : (ℝ × ℝ) →L[ℝ] ℂ)
    (Df : (ℝ × ℝ) →L[ℝ] ℝ)
    (hψ : HasFDerivAt (evaluate ψ) Dψ x)
    (hf : HasFDerivAt f Df x)
    (hM : ∀ χ : V, ∀ y, evaluate (M χ) y = (f y : ℂ) * evaluate χ y)
    (hXu : ∀ χ : V, evaluate (X u χ) x = (x.1 : ℂ) * evaluate χ x)
    (hXv : ∀ χ : V, evaluate (X v χ) x = (x.2 : ℂ) * evaluate χ x)
    (hP : ∀ (χ : V) (D : (ℝ × ℝ) →L[ℝ] ℂ), HasFDerivAt (evaluate χ) D x →
      evaluate (P u χ) x = -Complex.I * (ℏ : ℂ) * D (1, 0) ∧
      evaluate (P v χ) x = -Complex.I * (ℏ : ℂ) * D (0, 1)) :
    evaluate (LinearMap.symmetrizedProduct (K := ℂ) M
      (orbitalAngularMomentum X P ![u, v]) ψ) x =
      (Complex.I * (ℏ : ℂ)) • deriv (fun t : ℝ =>
        (Real.sqrt (localPlanarRotationJacobian f x t) : ℂ) *
          evaluate ψ (inversePlanarRotation (t * f x) x)) 0 := by
  have hmul : evaluate (M ψ) = f • evaluate ψ := by
    funext y
    change evaluate (M ψ) y = f y • evaluate ψ y
    rw [Complex.real_smul, hM]
  have hMψ := hf.smul hψ
  rw [← hmul] at hMψ
  have hp := hP ψ Dψ hψ
  have hmp := hP (M ψ) _ hMψ
  have hL := orbitalAngularMomentum_eq_rotationDerivative
    X P u v evaluate ψ x Dψ ℏ hψ hXu hXv hp.1 hp.2
  have hLM := orbitalAngularMomentum_eq_rotationDerivative
    X P u v evaluate (M ψ) x _ ℏ hMψ hXu hXv hmp.1 hmp.2
  simp only [smul_eq_mul] at hL hLM
  simp_rw [hM ψ] at hLM
  rw [halfDensityPlanarRotationDerivative_eq_symmetrized (evaluate ψ) f x Dψ Df hψ hf]
  simp only [smul_eq_mul, LinearMap.symmetrizedProduct_apply, map_smul, map_add, Pi.smul_apply,
    Pi.add_apply, smul_eq_mul, hM, hL, hLM]
  ring

end SingleParticle
end QuantumMechanics
