import LeanCondensedMatter.Math.Analysis.InfiniteSum.FinsuppTrace
import LeanCondensedMatter.SecondQuantization.Bosonic.Thermal.ConvergenceAwareGibbs
import LeanCondensedMatter.SecondQuantization.Bosonic.Thermal.BoltzmannWeightSummable
import LeanCondensedMatter.QuantumTheory.Gibbs.Boltzmann
import LeanCondensedMatter.SecondQuantization.Common.Thermal.GrandCanonical
import Mathlib.Analysis.SpecialFunctions.Log.Summable
import Mathlib.Data.Finsupp.Basic

set_option linter.style.header false

/-!
# Boltzmann summability for the free boson Gibbs state

The free Gibbs sum converges exactly when the one-particle weights are summable and
every mode has strictly positive scaled energy. The grand-canonical criterion uses
energies shifted by the chemical potential.

This module is representation-independent: it also identifies the convergence-aware algebraic
`grandCanonicalAlgebraicPartition` with the shared grand partition function. Completed-space heat and
density operators consume these results downstream.
-/

namespace SecondQuantization
namespace Bosonic

open QuantumTheory

noncomputable section

variable {Mode : Type*}

/-- The algebraic grand-canonical diagonal trace agrees with the shared
real grand partition function, for arbitrary mode types and chemical potential.
This coordinate identity does not claim convergence. -/
theorem grandCanonicalAlgebraicPartition_eq_coe_grandCanonicalPartitionFunction
    (ε : Mode → ℝ) (β μ : ℝ) :
    grandCanonicalAlgebraicPartition ε β μ =
      (Common.grandCanonicalPartitionFunction
        (Config := Occupation Mode) ε β μ : ℂ) := by
  change (∑' n, Common.matrixCoeff (imaginaryTimeEvolveFree (fun i => ε i - μ) (-β)) n n) = _
  rw [Common.grandCanonicalPartitionFunction_eq_shifted]
  unfold eigenbasisPartitionFunction
  rw [Complex.ofReal_tsum]
  apply tsum_congr
  intro n
  simp only [matrixCoeff_imaginaryTimeEvolveFree_self, eigenbasisBoltzmannWeight,
    Complex.ofReal_exp]
  rfl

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

/-- Grand-canonical convergence includes the one-particle summability condition;
positive gaps alone do not suffice for an infinite mode set. -/
theorem eigenbasisGibbsSummable_grandCanonicalEnergy_iff
    (ε : Mode → ℝ) (β μ : ℝ) :
    EigenbasisGibbsSummable
      (Common.grandCanonicalEnergy (Config := Occupation Mode) ε μ) β ↔
      (∀ i, 0 < β * (ε i - μ)) ∧ EigenbasisGibbsSummable (fun i => ε i - μ) β := by
  rw [Common.grandCanonicalGibbsSummable_iff_shifted]
  exact eigenbasisGibbsSummable_freeEigenvalue_iff (fun i => ε i - μ) β

variable [Finite Mode]

/-- At positive inverse temperature a finite set of modes requires strictly positive energies. -/
theorem eigenbasisGibbsSummable_freeEigenvalue_iff_of_finite
    (ε : Mode → ℝ) (β : ℝ) (hβ : 0 < β) :
    EigenbasisGibbsSummable (freeEigenvalue ε) β ↔ ∀ i, 0 < ε i := by
  simp only [eigenbasisGibbsSummable_freeEigenvalue_iff, eigenbasisGibbsSummable_of_finite,
    and_true, mul_pos_iff_of_pos_left hβ]

/-- For finite modes and positive inverse temperature, the chemical potential must
lie strictly below every energy, including degenerate levels. -/
theorem eigenbasisGibbsSummable_grandCanonicalEnergy_iff_of_finite
    (ε : Mode → ℝ) (β μ : ℝ) (hβ : 0 < β) :
    EigenbasisGibbsSummable
      (Common.grandCanonicalEnergy (Config := Occupation Mode) ε μ) β ↔ ∀ i, μ < ε i := by
  simp only [eigenbasisGibbsSummable_grandCanonicalEnergy_iff, eigenbasisGibbsSummable_of_finite,
    and_true, mul_pos_iff_of_pos_left hβ, sub_pos]

end
end Bosonic
end SecondQuantization
