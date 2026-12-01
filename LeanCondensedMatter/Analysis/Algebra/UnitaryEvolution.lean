import Mathlib.Basic.Complex.Basic
import Mathlib.Analysis.CStarAlgebra.Basic
import Mathlib.Algebra.Star.UnitaryStarAlgAut
import Mathlib.Algebra.Group.TypeTags.Basic
import Mathlib.Algebra.Lie.OfAssociative

set_option linter.style.header false

/-!
# Unitary-group conjugation

A unitary representation of an additive group induces the conjugation automorphisms
`A ↦ U(t)⋆ A U(t)`, also called Heisenberg evolution. The algebraic laws require only a
complex star algebra; the norm law additionally requires a C-star ring. No Hilbert space,
Hamiltonian, continuity or differentiability is assumed.
-/

attribute [local instance 100] LieRing.ofAssociativeRing

noncomputable section

section Algebraic

variable {G R : Type*} [AddGroup G] [Ring R] [StarRing R] [Algebra ℂ R]
variable (U : Multiplicative G →* unitary R)

/-- Heisenberg evolution induced by the supplied one-parameter Schrödinger unitary group. -/
def UnitaryEvolution.conjugation (t : G) : R ≃⋆ₐ[ℂ] R :=
  Unitary.conjStarAlgAut ℂ R (star (U (Multiplicative.ofAdd t)))

/-- The observable is conjugated by the adjoint of the Schrödinger propagator. -/
theorem heisenbergEvolution_apply (t : G) (A : R) :
    UnitaryEvolution.conjugation U t A =
      star (U (Multiplicative.ofAdd t) : R) * A *
        (U (Multiplicative.ofAdd t) : R) := by
  exact Unitary.conjStarAlgAut_star_apply (U (Multiplicative.ofAdd t)) A

@[simp]
theorem heisenbergEvolution_zero (A : R) :
    UnitaryEvolution.conjugation U 0 A = A := by
  simp [UnitaryEvolution.conjugation]

/-- Successive Heisenberg evolutions add their time parameters. -/
@[simp]
theorem heisenbergEvolution_heisenbergEvolution (A : R) (t s : G) :
    UnitaryEvolution.conjugation U s (UnitaryEvolution.conjugation U t A) =
      UnitaryEvolution.conjugation U (t + s) A := by
  have htime := U.map_mul (Multiplicative.ofAdd t) (Multiplicative.ofAdd s)
  change U (Multiplicative.ofAdd (t + s)) =
    U (Multiplicative.ofAdd t) * U (Multiplicative.ofAdd s) at htime
  unfold UnitaryEvolution.conjugation
  rw [← Unitary.conjStarAlgAut_mul_apply, ← star_mul, ← htime]

/-- A two-time commutator is the evolution of a relative-time commutator. -/
theorem lie_heisenbergEvolution_eq_relativeTime (A B : R) (t s : G) :
    ⁅UnitaryEvolution.conjugation U t A, UnitaryEvolution.conjugation U s B⁆ =
      UnitaryEvolution.conjugation U s ⁅UnitaryEvolution.conjugation U (t - s) A, B⁆ := by
  have htime : UnitaryEvolution.conjugation U s (UnitaryEvolution.conjugation U (t - s) A) =
      UnitaryEvolution.conjugation U t A := by
    rw [heisenbergEvolution_heisenbergEvolution, sub_add_cancel]
  rw [← htime]
  simp only [LieRing.of_associative_ring_bracket, map_sub, map_mul]

end Algebraic

section Normed

variable {G R : Type*} [AddGroup G] [NormedRing R] [StarRing R] [Algebra ℂ R] [CStarRing R]
variable (U : Multiplicative G →* unitary R)

/-- Unitary conjugation preserves the norm in any complex C-star ring. -/
@[simp]
theorem norm_heisenbergEvolution (A : R) (t : G) :
    ‖UnitaryEvolution.conjugation U t A‖ = ‖A‖ := by
  have hU := (U (Multiplicative.ofAdd t)).property
  rw [heisenbergEvolution_apply]
  calc
    ‖star (U (Multiplicative.ofAdd t) : R) * A *
        (U (Multiplicative.ofAdd t) : R)‖ =
        ‖star (U (Multiplicative.ofAdd t) : R) * A‖ :=
      CStarRing.norm_mul_mem_unitary _ hU
    _ = ‖A‖ := CStarRing.norm_mem_unitary_mul A (Unitary.star_mem hU)

end Normed

end
