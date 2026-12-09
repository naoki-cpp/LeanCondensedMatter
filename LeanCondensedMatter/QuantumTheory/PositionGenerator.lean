import LeanCondensedMatter.QuantumTheory.InfinitesimalGenerator
import LeanCondensedMatter.Math.Geometry.Lattice.Discrete

set_option linter.style.header false

/-!
# Position from momentum translations

The real-space representation of a momentum translation multiplies each
configuration by its position phase. The existing lattice position
operator is recovered coordinatewise on the algebraic finite-support
space. The continuum momentum-space derivative is supplied by
`physicalGenerator_momentumTranslation`; Fourier equivalence on a
specified analytic domain is a separate statement.
-/

namespace LatticeGeometry

variable {Site E : Type*} [AddCommGroup E] [Module ℝ E]

/-- Momentum translation in the real-space lattice representation.
The phase sign corresponds to forward pullback in momentum space. -/
noncomputable def momentumTranslation (geometry : LatticeGeometry Site E)
    (d : E →ₗ[ℝ] ℝ) (ℏ t : ℝ) :
    (Site →₀ ℂ) →ₗ[ℂ] (Site →₀ ℂ) :=
  Finsupp.diagonalOperator (fun x =>
    Complex.exp ((t : ℂ) * (-(Complex.I / (ℏ : ℂ)) *
      (d (geometry.position x) : ℂ))))

/-- The already defined lattice position is the infinitesimal generator of
the momentum-translation phase at every site. No finite lattice assumption
or norm on the algebraic state space is needed. -/
theorem directionalPosition_eq_physicalGenerator
    (geometry : LatticeGeometry Site E) (d : E →ₗ[ℝ] ℝ)
    (ℏ : ℝ) (hℏ : ℏ ≠ 0) (ψ : Site →₀ ℂ) (x : Site) :
    geometry.directionalPosition d ψ x =
      QuantumTheory.physicalGenerator ℏ (fun t : ℝ =>
        geometry.momentumTranslation d ℏ t ψ x) := by
  change Finsupp.diagonalOperator (fun y => (d (geometry.position y) : ℂ)) ψ x = _
  simp only [momentumTranslation, Finsupp.diagonalOperator_apply]
  exact (QuantumTheory.physicalGenerator_phase ℏ hℏ (d (geometry.position x)) (ψ x)).symm

/-- The momentum-translation phases compose by addition of their parameters. -/
theorem momentumTranslation_add (geometry : LatticeGeometry Site E)
    (d : E →ₗ[ℝ] ℝ) (ℏ t s : ℝ) :
    geometry.momentumTranslation d ℏ (t + s) =
      geometry.momentumTranslation d ℏ t * geometry.momentumTranslation d ℏ s := by
  apply LinearMap.ext
  intro ψ
  apply Finsupp.ext
  intro x
  simp only [momentumTranslation, Module.End.mul_eq_comp, LinearMap.comp_apply, Finsupp.diagonalOperator_apply,
    Complex.ofReal_add, add_mul, Complex.exp_add, mul_assoc]

end LatticeGeometry
