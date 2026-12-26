import LeanCondensedMatter.Math.RingTheory.HarmonicPolynomial
import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.RepresentationTheory.Basic
import Mathlib.Analysis.Complex.Basic

/-! # Rotations of solid harmonics by inverse substitution -/

namespace MvPolynomial

open Matrix
open scoped Matrix

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {l : ℕ}

omit [DecidableEq ι] in
theorem harmonic_ext {p q : harmonicHomogeneous ι ℂ l}
    (h : ∀ x : ι → ℂ, eval x p.val = eval x q.val) : p = q :=
  Subtype.ext (IsHomogeneous.funext (mem_harmonicHomogeneous.mp p.property).1
    (mem_harmonicHomogeneous.mp q.property).1 h)

/-- Real spatial rotations act on degree-l complex solid harmonics by inverse pullback. -/
noncomputable def harmonicRepresentation (ι : Type*) [Fintype ι] [DecidableEq ι] (l : ℕ) :
    Representation ℂ (specialOrthogonalGroup ι ℝ) (harmonicHomogeneous ι ℂ l) where
  toFun g :=
    let R := Complex.ofRealHom.mapMatrix g.val
    (linearSubstitution Rᵀ).toLinearMap.restrict (by
      intro p hp
      refine linearSubstitution_mem _ ?_ hp
      rw [transpose_transpose]
      change Complex.ofRealHom.mapMatrix g.valᵀ * Complex.ofRealHom.mapMatrix g.val = _
      rw [← map_mul, (mem_orthogonalGroup_iff' ι ℝ).mp g.property.1, map_one])
  map_one' := by
    refine LinearMap.ext fun p => harmonic_ext fun x => ?_
    change eval x (linearSubstitution (Complex.ofRealHom.mapMatrix (1 : Matrix ι ι ℝ))ᵀ p.val) =
      eval x p.val
    rw [eval_linearSubstitution, map_one, transpose_one, one_mulVec]
  map_mul' g h := by
    refine LinearMap.ext fun p => harmonic_ext fun x => ?_
    change eval x (linearSubstitution (Complex.ofRealHom.mapMatrix (g.val * h.val))ᵀ p.val) =
      eval x (linearSubstitution (Complex.ofRealHom.mapMatrix g.val)ᵀ
        (linearSubstitution (Complex.ofRealHom.mapMatrix h.val)ᵀ p.val))
    rw [map_mul, transpose_mul, eval_linearSubstitution, eval_linearSubstitution,
      eval_linearSubstitution, mulVec_mulVec]

theorem eval_harmonicRepresentation (g : specialOrthogonalGroup ι ℝ)
    (p : harmonicHomogeneous ι ℂ l) (x : ι → ℂ) :
    eval x (harmonicRepresentation ι l g p).val =
      eval ((Complex.ofRealHom.mapMatrix g.val)ᵀ *ᵥ x) p.val :=
  eval_linearSubstitution (Complex.ofRealHom.mapMatrix g.val)ᵀ p.val x

end MvPolynomial
