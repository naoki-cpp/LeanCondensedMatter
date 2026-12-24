import Mathlib.Algebra.Lie.OfAssociative
import Mathlib.Basic.Complex.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.LinearAlgebra.Alternating.Basic
import Mathlib.Tactic.Ext
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Module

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

The operators are complex-linear endomorphisms on a shared invariant algebraic
domain. No unbounded-operator or second-quantization structure is assumed.
-/

namespace QuantumMechanics.SingleParticle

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

end QuantumMechanics.SingleParticle
