import Mathlib.Analysis.Complex.Exponential
import Mathlib.Data.Matrix.Diagonal
import Mathlib.Basic.Complex.BigOperators
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import LeanCondensedMatter.Math.Analysis.InfiniteSum.FinsuppProduct
import LeanCondensedMatter.SecondQuantization.Bosonic.Algebra.FreeHamiltonian
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic

set_option linter.style.header false
set_option linter.unusedFintypeInType false

/-!
# Free bosonic partition function

For finitely many modes, the occupation sum factors into geometric series when every
scaled energy is positive. Klich (arXiv:cond-mat/0209642, §2, (8), (11)) gives the
inverse determinant for bosons: here the one-particle kernel is diagonal. A finite
mode set does not truncate the occupations or guarantee convergence.
-/

namespace SecondQuantization.Bosonic

noncomputable section

/-- The one-mode bosonic Boltzmann weight `e^{-βkε}`. -/
def oneModeBoltzmannWeight (β ε : ℝ) (k : ℕ) : ℝ :=
  Real.exp ((k : ℝ) * (-β * ε))

/-- The one-mode Boltzmann series sums to the geometric-series value when `0 < βε`. -/
theorem hasSum_oneModeBoltzmannWeight {β ε : ℝ} (h : 0 < β * ε) :
    HasSum (oneModeBoltzmannWeight β ε) (1 - Real.exp (-β * ε))⁻¹ := by
  have hr : Real.exp (-β * ε) < 1 := by
    rwa [Real.exp_lt_one_iff, neg_mul, neg_lt_zero]
  exact (hasSum_geometric_of_lt_one (Real.exp_nonneg _) hr).congr_fun fun k => by
    rw [oneModeBoltzmannWeight, Real.exp_nat_mul]

/-- The one-mode Boltzmann series is summable exactly when `0 < βε`. -/
theorem summable_oneModeBoltzmannWeight_iff {β ε : ℝ} :
    Summable (oneModeBoltzmannWeight β ε) ↔ 0 < β * ε := by
  unfold oneModeBoltzmannWeight
  simpa only [neg_mul, neg_lt_zero] using
    (Real.summable_exp_nat_mul_iff (a := -β * ε))

variable {Mode : Type*}

/-- The free bosonic Boltzmann weight `e^{-βE(n)}`. -/
def boltzmannWeight (ε : Mode → ℝ) (β : ℝ) (n : Occupation Mode) : ℝ :=
  Real.exp (-β * freeEigenvalue ε n)

variable [Fintype Mode]

/-- The free Boltzmann weight factors into one-mode Boltzmann weights. -/
theorem boltzmannWeight_eq_prod (ε : Mode → ℝ) (β : ℝ) (n : Occupation Mode) :
    boltzmannWeight ε β n = ∏ i, oneModeBoltzmannWeight β (ε i) (n i) := by
  rw [boltzmannWeight, freeEigenvalue_eq_finsupp_sum, Finsupp.sum_fintype _ _ (by simp),
    Finset.mul_sum, Real.exp_sum]
  exact Finset.prod_congr rfl fun i _ => by rw [oneModeBoltzmannWeight, mul_left_comm]

/-- The free multi-mode Boltzmann weight has the expected product sum. -/
theorem hasSum_boltzmannWeight (ε : Mode → ℝ)
    (β : ℝ) (hpos : ∀ i, 0 < β * ε i) :
    HasSum (boltzmannWeight ε β) (∏ i, (1 - Real.exp (-β * ε i))⁻¹) := by
  exact (Finsupp.hasSum_prod (fun i => oneModeBoltzmannWeight β (ε i))
    (fun i => (1 - Real.exp (-β * ε i))⁻¹) (fun i => hasSum_oneModeBoltzmannWeight (hpos i))
    (fun i => (hasSum_oneModeBoltzmannWeight (hpos i)).summable.norm)).congr_fun
      (boltzmannWeight_eq_prod ε β)

theorem tsum_boltzmannWeight (ε : Mode → ℝ)
    (β : ℝ) (hpos : ∀ i, 0 < β * ε i) :
    ∑' n, boltzmannWeight ε β n = ∏ i, (1 - Real.exp (-β * ε i))⁻¹ :=
  (hasSum_boltzmannWeight ε β hpos).tsum_eq

/-- The free bosonic partition sum is strictly positive. -/
theorem tsum_boltzmannWeight_pos (ε : Mode → ℝ) (β : ℝ)
    (hpos : ∀ i, 0 < β * ε i) : 0 < ∑' n, boltzmannWeight ε β n :=
  (hasSum_boltzmannWeight ε β hpos).summable.tsum_pos
    (fun _ => Real.exp_nonneg _) 0 (Real.exp_pos _)

open scoped Classical in
/-- The convergent finite-mode free-boson partition sum is the inverse determinant of
`1 - K`, with `K` the diagonal matrix of one-particle Boltzmann weights. -/
theorem tsum_boltzmannWeight_eq_inv_det_one_sub_diagonal_exp
    (ε : Mode → ℝ) (β : ℝ)
    (hpos : ∀ i, 0 < β * ε i) :
    ((∑' n, boltzmannWeight ε β n : ℝ) : ℂ) =
      (Matrix.det (1 - Matrix.diagonal
        (fun i : Mode => Complex.exp (-(β : ℂ) * (ε i : ℂ)))))⁻¹ := by
  rw [tsum_boltzmannWeight ε β hpos]
  have hdiag :
      (1 - Matrix.diagonal (fun i : Mode => Complex.exp (-(β : ℂ) * (ε i : ℂ)))
        : Matrix Mode Mode ℂ) =
        Matrix.diagonal (fun i => 1 - Complex.exp (-(β : ℂ) * (ε i : ℂ))) := by
    rw [← Matrix.diagonal_one, Matrix.diagonal_sub]
  rw [hdiag, Matrix.det_diagonal, Complex.ofReal_prod]
  simp only [Complex.ofReal_inv, Complex.ofReal_sub, Complex.ofReal_one,
    Complex.ofReal_exp, Complex.ofReal_mul, Complex.ofReal_neg, Finset.prod_inv_distrib]

end

end SecondQuantization.Bosonic
