import LeanCondensedMatter.QuantumTheory.Scattering.TMatrix
import Mathlib.Tactic.Ring

set_option linter.style.header false

/-!
# Density-linear impurity self-energy
-/

namespace QuantumTheory.Transport

variable {R : Type*} [Ring R] [Algebra ℂ R]

/-- Density-linear approximation `Σ_T = n_imp T` (Onoda–Sugimoto–Nagaosa,
arXiv:cond-mat/0605580, Eqs. (12)–(13)). The subscript 0 there means zero electric
field, not zero disorder. The loop is supplied, not solved from their Dyson equation (5). -/
noncomputable def scalarImpuritySelfEnergy (density strength : ℝ) (greenLoop : R)
    (hinvertible : IsUnit (1 - (strength : ℂ) • greenLoop)) : R :=
  (density : ℂ) • scalarImpurityTMatrix (strength : ℂ) greenLoop hinvertible

/-- Two exact scattering iterations separate the mean potential, the quadratic
term (Born for a clean loop) and all subsequent rescattering. -/
theorem scalarImpuritySelfEnergy_eq_meanPotential_add_quadratic_add_rescattering
    (density strength : ℝ) (greenLoop : R)
    (hinvertible : IsUnit (1 - (strength : ℂ) • greenLoop)) :
    scalarImpuritySelfEnergy density strength greenLoop hinvertible =
      ((density * strength : ℝ) : ℂ) • (1 : R) +
      ((density * strength ^ 2 : ℝ) : ℂ) • greenLoop +
      ((density * strength ^ 2 : ℝ) : ℂ) •
        (greenLoop ^ 2 * scalarImpurityTMatrix (strength : ℂ) greenLoop hinvertible) := by
  unfold scalarImpuritySelfEnergy
  have h := scalarImpurityTMatrix_fixedPoint (strength : ℂ) greenLoop hinvertible
  conv_lhs => rw [h, h]
  simp only [mul_add, mul_smul_comm, mul_one, smul_add, smul_smul, pow_two, mul_assoc,
    Complex.ofReal_mul, add_assoc]

end QuantumTheory.Transport
