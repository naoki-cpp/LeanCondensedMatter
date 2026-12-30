import LeanCondensedMatter.QuantumTheory.Gibbs.Boltzmann
import Mathlib.Analysis.SpecialFunctions.Log.Summable
import Mathlib.Data.Finsupp.Basic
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

For any mode set the occupation sum converges iff the scaled energies are positive
and the one-particle weights are summable. With finitely many modes the sum then
factors into geometric series. Klich (arXiv:cond-mat/0209642, §2, (8), (11)) gives the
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

open QuantumTheory

/-- The diagonal version of the confined Bose-gas criterion (Dereziński,
arXiv:math-ph/0511030, §11, (95)–(96) and §11.1). A single mode admits
arbitrarily many particles; the one-particle sector sees every mode. -/
theorem eigenbasisGibbsSummable_freeEigenvalue_iff (ε : Mode → ℝ) (β : ℝ) :
    EigenbasisGibbsSummable (freeEigenvalue ε) β ↔
      (∀ i, 0 < β * ε i) ∧ EigenbasisGibbsSummable ε β := by
  classical
  constructor
  · intro h
    have hs := eigenbasisBoltzmannWeight_summable _ _ h
    constructor
    · intro i
      apply summable_oneModeBoltzmannWeight_iff.mp
      refine (hs.comp_injective (Finsupp.single_injective i)).congr fun k => ?_
      simp [eigenbasisBoltzmannWeight, freeEigenvalue_eq_finsupp_sum,
        oneModeBoltzmannWeight, mul_left_comm]
    · have hinj : Function.Injective (singleOccupation : Mode → Occupation Mode) :=
        Finsupp.single_left_injective one_ne_zero
      apply Summable.norm
      refine (hs.comp_injective hinj).congr fun i => ?_
      simp [eigenbasisBoltzmannWeight, freeEigenvalue_singleOccupation]
  rintro ⟨hpos, hmode⟩
  let q : Mode → ℝ := fun i => Real.exp (-β * ε i)
  have hqpos (i : Mode) : 0 ≤ q i := Real.exp_nonneg _
  have hqlt (i : Mode) : q i < 1 :=
    Real.exp_lt_one_iff.2 (by rw [neg_mul]; exact neg_lt_zero.mpr (hpos i))
  have hqsum : Summable q := eigenbasisBoltzmannWeight_summable ε β hmode
  have hsmall : ∀ᶠ i in Filter.cofinite, q i ≤ (1 / 2 : ℝ) :=
    hqsum.tendsto_cofinite_zero.eventually_le_const (by norm_num)
  have _hden (i : Mode) : 1 - q i ≠ 0 := (sub_pos.mpr (hqlt i)).ne'
  have hratio : Summable (fun i : Mode => q i / (1 - q i)) := by
    apply (hqsum.mul_left (2 : ℝ)).of_norm_bounded_eventually
    filter_upwards [hsmall] with i hi
    have hden : 0 < 1 - q i := sub_pos.mpr (hqlt i)
    rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (hqpos i) hden.le)]
    apply (div_le_iff₀ hden).2
    nlinarith [mul_nonneg (hqpos i) (show 0 ≤ 1 - 2 * q i by linarith)]
  let g : Mode × ℕ → ℝ := fun p => if p.2 = 0 then 0 else q p.1 ^ p.2
  have hg_nonneg (p : Mode × ℕ) : 0 ≤ g p := by
    rcases p with ⟨i, k⟩
    simp only [g]
    split_ifs <;> positivity
  have hrow (i : Mode) : Summable (fun k : ℕ => g (i, k)) := by
    apply (summable_geometric_of_lt_one (hqpos i) (hqlt i)).summable_of_eq_zero_or_self
    intro k
    by_cases hk : k = 0 <;> simp [g, hk]
  have hrow_sum (i : Mode) :
      (∑' k : ℕ, g (i, k)) = q i / (1 - q i) := by
    have _htail : Summable fun k : ℕ => g (i, k + 1) :=
      (hrow i).comp_injective Nat.succ_injective
    have hgeo := summable_geometric_of_lt_one (hqpos i) (hqlt i)
    have hshift := hgeo.mul_right (q i)
    rw [(hrow i).tsum_eq_zero_add]
    simp [g, pow_succ, tsum_mul_right, tsum_geometric_of_lt_one (hqpos i) (hqlt i),
      div_eq_inv_mul]
  have hg_sum : Summable g :=
    (summable_prod_of_nonneg hg_nonneg).2
      ⟨hrow, hratio.congr (fun i => (hrow_sum i).symm)⟩
  have hfinset : Summable
      (fun s : Finset (Mode × ℕ) => ∏ p ∈ s, g p) :=
    summable_finsetProd_of_summable_nonneg hg_nonneg hg_sum
  apply Summable.norm
  refine (hfinset.comp_injective (Finsupp.graph_injective Mode ℕ)).congr fun n => ?_
  simp only [Function.comp_apply, Finsupp.graph, Finset.prod_map, eigenbasisBoltzmannWeight,
    freeEigenvalue_eq_finsupp_sum, Finsupp.sum, Finset.mul_sum, Real.exp_sum]
  apply Finset.prod_congr rfl
  intro i hi
  change g (i, n i) = _
  simp [g, Finsupp.mem_support_iff.mp hi, q, ← Real.exp_nat_mul, mul_left_comm]

/-- At positive inverse temperature a finite set of modes requires strictly positive energies. -/
theorem eigenbasisGibbsSummable_freeEigenvalue_iff_of_finite [Finite Mode]
    (ε : Mode → ℝ) (β : ℝ) (hβ : 0 < β) :
    EigenbasisGibbsSummable (freeEigenvalue ε) β ↔ ∀ i, 0 < ε i := by
  simp only [eigenbasisGibbsSummable_freeEigenvalue_iff, eigenbasisGibbsSummable_of_finite,
    and_true, mul_pos_iff_of_pos_left hβ]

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

open scoped Classical in
private theorem det_one_sub_diagonal_exp (ε : Mode → ℝ) (β : ℝ) :
    Matrix.det (1 - Matrix.diagonal
      (fun i : Mode => Complex.exp (-(β : ℂ) * (ε i : ℂ)))) =
      ((∏ i : Mode, (1 - Real.exp (-β * ε i)) : ℝ) : ℂ) := by
  have hdiag :
      (1 - Matrix.diagonal (fun i : Mode => Complex.exp (-(β : ℂ) * (ε i : ℂ)))
        : Matrix Mode Mode ℂ) =
        Matrix.diagonal (fun i => 1 - Complex.exp (-(β : ℂ) * (ε i : ℂ))) := by
    rw [← Matrix.diagonal_one, Matrix.diagonal_sub]
  rw [hdiag, Matrix.det_diagonal, Complex.ofReal_prod]
  simp only [Complex.ofReal_sub, Complex.ofReal_one, Complex.ofReal_exp,
    Complex.ofReal_mul, Complex.ofReal_neg]

open scoped Classical in
/-- The convergent finite-mode free-boson partition sum is the inverse determinant of
`1 - K`, with `K` the diagonal matrix of one-particle Boltzmann weights. -/
theorem tsum_boltzmannWeight_eq_inv_det_one_sub_diagonal_exp
    (ε : Mode → ℝ) (β : ℝ)
    (hpos : ∀ i, 0 < β * ε i) :
    have _hs := (hasSum_boltzmannWeight ε β hpos).summable
    have _hd : Matrix.det (1 - Matrix.diagonal
        (fun i : Mode => Complex.exp (-(β : ℂ) * (ε i : ℂ)))) ≠ 0 := by
      rw [det_one_sub_diagonal_exp]
      apply Complex.ofReal_ne_zero.mpr
      refine Finset.prod_ne_zero_iff.mpr fun i _ => (sub_pos.mpr ?_).ne'
      rw [Real.exp_lt_one_iff, neg_mul, neg_lt_zero]
      exact hpos i
    ((∑' n, boltzmannWeight ε β n : ℝ) : ℂ) =
      (Matrix.det (1 - Matrix.diagonal
        (fun i : Mode => Complex.exp (-(β : ℂ) * (ε i : ℂ)))))⁻¹ := by
  intro hs hd
  have _hne : ∏ i, (1 - Real.exp (-β * ε i)) ≠ 0 := by
    rw [det_one_sub_diagonal_exp] at hd
    exact Complex.ofReal_ne_zero.mp hd
  rw [det_one_sub_diagonal_exp, tsum_boltzmannWeight ε β hpos,
    Finset.prod_inv_distrib, Complex.ofReal_inv]

end

end SecondQuantization.Bosonic
