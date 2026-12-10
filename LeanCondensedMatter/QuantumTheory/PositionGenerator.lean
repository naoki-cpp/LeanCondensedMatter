import LeanCondensedMatter.QuantumTheory.InfinitesimalGenerator
import LeanCondensedMatter.Math.Geometry.Lattice.Discrete
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

set_option linter.style.header false

/-!
# Position and translations

Position is the coordinate multiplication operator in a configuration
representation. Its phase action is meaningful even without a momentum
representation. Canonical commutation requires the additional physical
assumption of spatial translation covariance.
-/

namespace LatticeGeometry

variable {Site E : Type*} [AddCommGroup E] [Module ℝ E]

/-- The existing coordinate multiplication operator is also the generator
of its position-dependent phase. This does not assume that the lattice
admits a momentum representation. -/
theorem directionalPosition_eq_physicalGenerator
    (geometry : LatticeGeometry Site E) (d : E →ₗ[ℝ] ℝ)
    (ℏ : ℝ) (hℏ : ℏ ≠ 0) (ψ : Site →₀ ℂ) (x : Site) :
    geometry.directionalPosition d ψ x =
      QuantumTheory.physicalGenerator ℏ (fun t : ℝ =>
        Complex.exp ((t : ℂ) * (-(Complex.I / (ℏ : ℂ)) *
          (d (geometry.position x) : ℂ))) * ψ x) :=
  (QuantumTheory.physicalGenerator_phase ℏ hℏ (d (geometry.position x)) (ψ x)).symm

end LatticeGeometry

namespace QuantumTheory

open scoped InnerProductSpace
attribute [local instance 100] LieRing.ofAssociativeRing

/-- Position-translation covariance implies the canonical position-momentum
commutator on a common invariant complex-linear domain.

The map `j` realizes the algebraic domain in the Hilbert space. Position is
symmetric on this domain, not necessarily bounded. Translation preserves the
domain, and its strong derivative in the ambient norm has the Schrödinger
normalization with momentum `P`. The scalar `c` is the pairing of a position
measurement direction and a translation direction.

The physical covariance assumption is the intertwining form of
`U(t)† X U(t) = X + t c I` for a unitary translation (Sakurai and Napolitano,
Modern Quantum Mechanics, 3rd ed., §§1.6.4–1.6.5). Differentiation of weak
matrix elements avoids differentiating the unbounded position operator.
Neither a universal quantum axiom nor boundedness of position or momentum
is imposed. -/
theorem lie_position_momentum_of_translationCovariance
    {D H : Type*} [AddCommGroup D] [Module ℂ D]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (j : D →ₗ[ℂ] H) (hj : Function.Injective j)
    (X P : D →ₗ[ℂ] D) (U : ℝ → D →ₗ[ℂ] D)
    (ℏ c : ℝ) (hℏ : ℏ ≠ 0)
    (hzero : ∀ ψ : D, U 0 ψ = ψ)
    (hsym : ∀ φ ψ : D, inner ℂ (j (X φ)) (j ψ) = inner ℂ (j φ) (j (X ψ)))
    (hP : ∀ ψ : D, HasDerivAt (fun t : ℝ => j (U t ψ))
      ((-(Complex.I / (ℏ : ℂ))) • j (P ψ)) 0)
    (hcov : ∀ (t : ℝ) (ψ : D), X (U t ψ) =
      U t (X ψ) + ((t : ℂ) * (c : ℂ)) • U t ψ) :
    ⁅X, P⁆ = (Complex.I * (ℏ : ℂ) * (c : ℂ)) • LinearMap.id := by
  let k : ℂ := -(Complex.I / (ℏ : ℂ))
  have hn : (ℏ : ℂ) ≠ 0 := by exact_mod_cast hℏ
  have hk : (Complex.I * (ℏ : ℂ)) * k = 1 := by
    dsimp only [k]
    field_simp
    simp [Complex.I_sq]
  have hinner (φ ψ : D) :
      HasDerivAt (fun t : ℝ => inner ℂ (j φ) (j (U t ψ)))
        (k * inner ℂ (j φ) (j (P ψ))) 0 := by
    have hd := (hasDerivAt_const (0 : ℝ) (j φ)).inner ℂ (hP ψ)
    simpa only [inner_smul_right, inner_zero_left, add_zero] using hd
  apply LinearMap.ext
  intro ψ
  change X (P ψ) - P (X ψ) = (Complex.I * (ℏ : ℂ) * (c : ℂ)) • ψ
  let z := X (P ψ) - P (X ψ) - (Complex.I * (ℏ : ℂ) * (c : ℂ)) • ψ
  have hz (φ : D) : inner ℂ (j φ) (j z) = 0 := by
    have hfun :
        (fun t : ℝ => inner ℂ (j (X φ)) (j (U t ψ))) =
          (fun t : ℝ => inner ℂ (j φ) (j (U t (X ψ))) +
            (t * c) • inner ℂ (j φ) (j (U t ψ))) := by
      funext t
      rw [hsym, hcov, map_add, map_smul, inner_add_right, inner_smul_right,
        Complex.real_smul, Complex.ofReal_mul]
    have hproduct : HasDerivAt
        (fun t : ℝ => (t * c) • inner ℂ (j φ) (j (U t ψ)))
        ((c : ℂ) * inner ℂ (j φ) (j ψ)) 0 := by
      have ht : HasDerivAt (fun t : ℝ => t * c) c 0 := by
        simpa only [id_eq, one_mul] using (hasDerivAt_id (0 : ℝ)).mul_const c
      have hd := ht.smul (hinner φ ψ)
      change HasDerivAt (fun t : ℝ => (t * c) • inner ℂ (j φ) (j (U t ψ))) _ 0 at hd
      simpa [hzero, Complex.real_smul] using hd
    have hl := hinner (X φ) ψ
    rw [hfun] at hl
    have he := hl.unique ((hinner φ (X ψ)).add hproduct)
    rw [hsym φ (P ψ)] at he
    have he' := congrArg (fun a : ℂ => (Complex.I * (ℏ : ℂ)) * a) he
    change (Complex.I * (ℏ : ℂ)) * (k * inner ℂ (j φ) (j (X (P ψ)))) =
      (Complex.I * (ℏ : ℂ)) * (k * inner ℂ (j φ) (j (P (X ψ))) +
        (c : ℂ) * inner ℂ (j φ) (j ψ)) at he'
    simp only [mul_add, ← mul_assoc, hk, one_mul] at he'
    simp only [z, map_sub, map_smul, inner_sub_right, inner_smul_right]
    rw [he']
    ring
  have hzero' : j z = 0 := inner_self_eq_zero.mp (hz z)
  have hz' : z = 0 := hj (by rw [map_zero]; exact hzero')
  exact sub_eq_zero.mp hz'

end QuantumTheory
