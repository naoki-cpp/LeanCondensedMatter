import LeanCondensedMatter.SecondQuantization.Common.Algebra.AlgebraicFock
import LeanCondensedMatter.SecondQuantization.Common.Algebra.Statistics
import Mathlib.Tactic.Abel

set_option linter.style.header false

/-!
# Imaginary-time ordering `T_τ`, generic over the occupation-state type

`timeOrderedProduct` orders two time-labelled endomorphisms of `AlgebraicFock Config`.
It does not evolve the operators. With `ζ = s.zetaInt`, the convention is

`T_τ[A(τ_A) B(τ_B)] = θ(τ_A - τ_B) A(τ_A) B(τ_B) + ζ · θ(τ_B - τ_A) B(τ_B) A(τ_A)`.

Here `θ(0) = 1/2`, so equal times give `½(AB + ζ BA)`.

**Scope of the exchange sign.** `timeOrderedProduct_swap` holds for arbitrary endomorphisms.
For graded time ordering, choose `ζ = -1` when both operators have odd fermion parity and
`ζ = +1` when either is even (for example, a number operator). The types do not enforce parity.
-/

namespace SecondQuantization
namespace Common

/-- The later operator stands on the left and acts last: for `τB < τA`, `(A * B) v = A (B v)`.
Swapping contributes `s.zetaInt`; equal times give the signed average. -/
noncomputable def timeOrderedProduct {Config : Type*} (s : Statistics)
    (A B : AlgebraicFock Config →ₗ[ℂ] AlgebraicFock Config) (τA τB : ℝ) :
    AlgebraicFock Config →ₗ[ℂ] AlgebraicFock Config :=
  if τB < τA then A * B
  else if τA < τB then (s.zetaInt : ℂ) • (B * A)
  else (2⁻¹ : ℂ) • (A * B + (s.zetaInt : ℂ) • (B * A))

theorem timeOrderedProduct_of_gt {Config : Type*} (s : Statistics)
    (A B : AlgebraicFock Config →ₗ[ℂ] AlgebraicFock Config) {τA τB : ℝ} (h : τB < τA) :
    timeOrderedProduct s A B τA τB = A * B := by
  rw [timeOrderedProduct, ite_eq_left h]

theorem timeOrderedProduct_of_lt {Config : Type*} (s : Statistics)
    (A B : AlgebraicFock Config →ₗ[ℂ] AlgebraicFock Config) {τA τB : ℝ} (h : τA < τB) :
    timeOrderedProduct s A B τA τB = (s.zetaInt : ℂ) • (B * A) := by
  rw [timeOrderedProduct, ite_eq_right (not_lt.2 h.le), ite_eq_left h]

@[simp]
theorem timeOrderedProduct_self_time {Config : Type*} (s : Statistics)
    (A B : AlgebraicFock Config →ₗ[ℂ] AlgebraicFock Config) (τ : ℝ) :
    timeOrderedProduct s A B τ τ =
      (2⁻¹ : ℂ) • (A * B + (s.zetaInt : ℂ) • (B * A)) := by
  rw [timeOrderedProduct, ite_eq_right (lt_irrefl τ), ite_eq_right (lt_irrefl τ)]

/-- **Swapping the pair of operators (with their times) and multiplying by the exchange sign
returns the same time-ordered product**:
`T_τ[B(τ_B) A(τ_A)] = s.zetaInt · T_τ[A(τ_A) B(τ_B)]`.
`Statistics.zeta_sq` supplies the fact that the exchange sign squares to one. See the module
docstring's scope note on which operators admit the usual physical reading. -/
theorem timeOrderedProduct_swap {Config : Type*} (s : Statistics)
    (A B : AlgebraicFock Config →ₗ[ℂ] AlgebraicFock Config) (τA τB : ℝ) :
    timeOrderedProduct s B A τB τA =
      (s.zetaInt : ℂ) • timeOrderedProduct s A B τA τB := by
  have hζC : (s.zetaInt : ℂ) * (s.zetaInt : ℂ) = 1 := by
    exact_mod_cast Statistics.zeta_sq s
  rcases lt_trichotomy τA τB with hlt | heq | hlt
  · rw [timeOrderedProduct_of_gt s B A hlt, timeOrderedProduct_of_lt s A B hlt, smul_smul,
      hζC, one_smul]
  · subst heq
    rw [timeOrderedProduct_self_time, timeOrderedProduct_self_time]
    rw [smul_add, smul_add, smul_add, smul_smul, smul_smul, smul_smul, smul_smul,
      mul_comm (s.zetaInt : ℂ) (2⁻¹ : ℂ), mul_assoc, hζC, mul_one]
    abel
  · rw [timeOrderedProduct_of_lt s B A hlt, timeOrderedProduct_of_gt s A B hlt]

end Common
end SecondQuantization
