import Mathlib.Algebra.Lie.Sl2
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module
import Mathlib.Tactic.Omega
import Mathlib.Tactic.Ring

set_option linter.style.header false

/-!
# Angular momentum from highest-weight representations

Use Mathlib's `IsSl2Triple` and `HasPrimitiveVectorWith` directly, with the
dimensionless conventions h = 2 J_z/ℏ, e = J_+/ℏ, f = J_-/ℏ.
The highest weight n = 2j is a natural number in a finite-dimensional
nontrivial highest-weight representation by Mathlib's
`HasPrimitiveVectorWith.exists_nat`. Its lowering chain has n+1 distinct
weights; Mathlib's `pow_toEnd_f_eq_zero_of_eq_nat` gives the endpoint under
the finite-dimensional hypothesis.

The quadratic Casimir is J²/ℏ². These are algebraic angular-momentum
multiplets, not a construction of a unitary SO(3) or SU(2) representation,
an atomic Schrödinger eigenfunction, or an orthonormal orbital basis.
Integer orbital j requires the additional full-rotation periodicity
condition, as opposed to the spinor double-cover convention.
See e.g. Sakurai and Napolitano, Modern Quantum Mechanics, chapter
"Theory of Angular Momentum"; the underlying sl₂ ladder identities are
already formalized in Mathlib.Algebra.Lie.Sl2.
-/

namespace QuantumTheory.AngularMomentum

open LieModule

variable {L V : Type*} [LieRing L] [LieAlgebra ℂ L]
variable [AddCommGroup V] [Module ℂ V] [LieRingModule L V] [LieModule ℂ L V]

/-- The dimensionless quadratic angular momentum, written in the highest-weight
normalization as H²/4 + H/2 + FE. Here H, E and F denote the representation
actions of h, e and f. -/
noncomputable def casimir (h e f : L) : Module.End ℂ V :=
  (1 / 4 : ℂ) • (toEnd ℂ L V h ^ 2) +
    (1 / 2 : ℂ) • toEnd ℂ L V h + toEnd ℂ L V f * toEnd ℂ L V e

variable {h e f : L} {t : IsSl2Triple h e f} {v : V}

/-- The lowering descendants indexed by k = 0,...,n are linearly independent:
their h weights n-2k are distinct and each descendant is nonzero. Thus their
span has the canonical algebraic multiplet basis (use LinearIndependent.span).
For orbital angular momentum n = 2l, this gives 2l+1 independent states. -/
theorem highestWeight_linearIndependent {n : ℕ}
    (P : t.HasPrimitiveVectorWith v (n : ℂ)) :
    LinearIndependent ℂ (fun k : Fin (n + 1) => (toEnd ℂ L V f ^ k.val) v) := by
  apply (toEnd ℂ L V h).eigenvectors_linearIndependent'
    (fun k : Fin (n + 1) => (n : ℂ) - 2 * (k.val : ℂ))
  · intro i j hij
    apply Fin.ext
    have hc : (i.val : ℂ) = (j.val : ℂ) := by
      linear_combination (-1 / 2 : ℂ) * hij
    exact_mod_cast hc
  · intro k
    rw [Module.End.hasEigenvector_iff, Module.End.mem_eigenspace_iff]
    exact ⟨P.lie_h_pow_toEnd_f k.val,
      P.pow_toEnd_f_ne_zero_of_eq_nat rfl (Nat.le_of_lt_succ k.isLt)⟩

/-- The Casimir acts on every lowering descendant by j(j+1), with j=n/2.
This applies to any supplied sl₂ representation; no radial potential, site
geometry, or specific spin/orbital model enters the proof. -/
theorem casimir_apply_highestWeight {n : ℕ}
    (P : t.HasPrimitiveVectorWith v (n : ℂ)) (k : ℕ) :
    casimir (V := V) h e f ((toEnd ℂ L V f ^ k) v) =
      ((n : ℂ) / 2 * ((n : ℂ) / 2 + 1)) • ((toEnd ℂ L V f ^ k) v) := by
  let H := toEnd ℂ L V h
  let E := toEnd ℂ L V e
  let F := toEnd ℂ L V f
  have hh : H ((F ^ k) v) = ((n : ℂ) - 2 * (k : ℂ)) • ((F ^ k) v) :=
    P.lie_h_pow_toEnd_f k
  have hfe : F (E ((F ^ k) v)) =
      ((k : ℂ) * ((n : ℂ) - (k : ℂ) + 1)) • ((F ^ k) v) := by
    cases k with
    | zero =>
      have he : E v = 0 := P.lie_e
      simp [he]
    | succ k =>
      have he : E ((F ^ (k + 1)) v) =
          (((k : ℂ) + 1) * ((n : ℂ) - (k : ℂ))) • ((F ^ k) v) := by
        simpa only [Nat.cast_add, Nat.cast_one] using P.lie_e_pow_succ_toEnd_f k
      rw [he, map_smul, ← Module.End.mul_apply, ← pow_succ']
      push_cast
      congr 1
      ring
  change ((1 / 4 : ℂ) • H ^ 2 + (1 / 2 : ℂ) • H + F * E) ((F ^ k) v) = _
  simp only [LinearMap.add_apply, LinearMap.smul_apply, pow_two, Module.End.mul_apply,
    hfe, hh, map_smul, smul_smul]
  module

end QuantumTheory.AngularMomentum

namespace QuantumTheory.AngularMomentum

/-- If the highest-weight rotation phase for a full 2π turn is trivial,
the highest weight n=2j is even. The phase condition must be supplied by a
rotation representation; this is not a proof that every sl₂ action integrates
to SO(3). The opposite sign convention for the phase is equivalent. -/
theorem highestWeight_even_of_fullRotation (n : ℕ)
    (h : Complex.exp ((n : ℂ) * ((Real.pi : ℂ) * Complex.I)) = 1) : Even n := by
  obtain ⟨z, hz⟩ := Complex.exp_eq_one_iff.mp h
  have hπ : (Real.pi : ℂ) * Complex.I ≠ 0 :=
    mul_ne_zero (by exact_mod_cast Real.pi_ne_zero) Complex.I_ne_zero
  have heq : (n : ℂ) * ((Real.pi : ℂ) * Complex.I) =
      (2 * (z : ℂ)) * ((Real.pi : ℂ) * Complex.I) := by
    rw [hz]
    ring
  have hc : (n : ℂ) = 2 * (z : ℂ) := mul_right_cancel₀ hπ heq
  have hi : (n : ℤ) = 2 * z := by exact_mod_cast hc
  exact ⟨z.toNat, by omega⟩

end QuantumTheory.AngularMomentum
