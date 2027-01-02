import LeanCondensedMatter.QuantumTheory.Scattering.TMatrix
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

set_option linter.style.header false

/-!
# Density-linear impurity self-energy

For impurity density n, scalar strength u and a supplied Green function loop G,
the self-energy nT splits exactly into the mean potential, the quadratic term
n u² G and repeated scattering. Under |u| ‖G‖ ≤ 1/2 the remainder admits a cubic
bound in |u| with explicit dependence on G. The loop may depend on the impurity
parameters and is supplied independently of any self-consistency equation.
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

/-- For any supplied loop in the weak-scattering regime the shift is invertible
and the density-linear self-energy has a cubic remainder. The quadratic term
uses that same loop, which may itself depend on the impurity parameters. -/
theorem norm_scalarImpuritySelfEnergy_sub_mean_sub_quadratic_le
    {A : Type*} [NormedRing A] [NormedAlgebra ℂ A] [NormOneClass A] [HasSummableGeomSeries A]
    (n u : ℝ) (G : A) (hsmall : |u| * ‖G‖ ≤ 1 / 2) :
    ∃ h : IsUnit (1 - (u : ℂ) • G),
      ‖scalarImpuritySelfEnergy n u G h - ((n * u : ℝ) : ℂ) • (1 : A) -
        ((n * u ^ 2 : ℝ) : ℂ) • G‖ ≤ 2 * |n| * ‖G‖ ^ 2 * |u| ^ 3 := by
  have hs : ‖(u : ℂ)‖ * ‖G‖ ≤ 1 / 2 := by simpa only [Complex.norm_real, Real.norm_eq_abs] using hsmall
  have h : IsUnit (1 - (u : ℂ) • G) := by
    apply isUnit_one_sub_of_norm_lt_one
    rw [norm_smul]
    exact hs.trans_lt (by norm_num)
  refine ⟨h, ?_⟩
  have he := scalarImpuritySelfEnergy_eq_meanPotential_add_quadratic_add_rescattering n u G h
  rw [he, add_assoc, add_sub_cancel_left, add_sub_cancel_left, norm_smul]
  have ht := norm_scalarImpurityTMatrix_le_two_mul (u : ℂ) G h hs
  have hg : ‖G ^ 2‖ ≤ ‖G‖ ^ 2 := by rw [pow_two, pow_two]; exact norm_mul_le _ _
  refine (mul_le_mul_of_nonneg_left (norm_mul_le_of_le hg ht) (norm_nonneg _)).trans_eq ?_
  rw [Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_pow, Complex.norm_real, Real.norm_eq_abs]
  ring

end QuantumTheory.Transport
