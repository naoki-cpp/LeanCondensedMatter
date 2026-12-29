import LeanCondensedMatter.QuantumTheory.Gibbs.Boltzmann
import LeanCondensedMatter.SecondQuantization.Bosonic.Thermal.PartitionFunction
import LeanCondensedMatter.Math.Analysis.InfiniteSum.FinsuppProduct
import Mathlib.Analysis.SpecificLimits.Normed

set_option linter.style.header false
set_option linter.unusedFintypeInType false

/-!
# Occupation moments of the free bosonic Gibbs weight

For finitely many modes geometric series give the exact mode mean. For arbitrary
modes, a summable free Gibbs weight controls every fixed polynomial moment of total
particle number. Compare Lewin–Nam–Rougerie, arXiv:1410.0335, (2.7), Lemma 2.1 and
Appendix A. Here we lower all scaled energies slightly to absorb a polynomial.
-/

namespace SecondQuantization.Bosonic

variable {Mode : Type*}

private theorem modeDenominator_ne {β ε : ℝ} (h : 0 < β * ε) :
    1 - Real.exp (-β * ε) ≠ 0 :=
  (sub_pos.mpr (Real.exp_lt_one_iff.mpr (by rw [neg_mul]; exact neg_lt_zero.mpr h))).ne'

open scoped Classical in
/-- The unnormalized first moment of mode `j`, not the total particle number.
Only the geometric series at `j` acquires a factor of the occupation. -/
theorem hasSum_modeOccupation_boltzmannWeight [Fintype Mode] (ε : Mode → ℝ) (β : ℝ)
    (hpos : ∀ i, 0 < β * ε i) (j : Mode) :
    HasSum (fun n : Occupation Mode => (n j : ℝ) * boltzmannWeight ε β n)
      (Real.exp (-β * ε j) / (1 - Real.exp (-β * ε j)) ^ 2 *
        ∏ i ∈ Finset.univ.erase j, (1 - Real.exp (-β * ε i))⁻¹) := by
  have _hden (i : Mode) := modeDenominator_ne (hpos i)
  let g (i : Mode) (k : ℕ) :=
    (if i = j then (k : ℝ) else 1) * oneModeBoltzmannWeight β (ε i) k
  let b := Function.update (fun i => (1 - Real.exp (-β * ε i))⁻¹) j
    (Real.exp (-β * ε j) / (1 - Real.exp (-β * ε j)) ^ 2)
  have hg (i : Mode) : HasSum (g i) (b i) := by
    by_cases hi : i = j
    · subst i
      have hr : ‖Real.exp (-β * ε j)‖ < 1 := by
        rw [Real.norm_eq_abs, abs_of_nonneg (Real.exp_nonneg _), Real.exp_lt_one_iff,
          neg_mul, neg_lt_zero]
        exact hpos j
      simp only [b, Function.update_self]
      exact (hasSum_coe_mul_geometric_of_norm_lt_one hr).congr_fun fun k => by
        simp only [g, ite_true, oneModeBoltzmannWeight, Real.exp_nat_mul]
    · simp only [b, Function.update_of_ne hi]
      exact (hasSum_oneModeBoltzmannWeight (hpos i)).congr_fun fun k => by
        simp only [g, hi, ite_false, one_mul]
  have h := Finsupp.hasSum_prod g b hg (fun i => (hg i).summable.norm)
  unfold b at h
  rw [Finset.prod_update_of_mem (Finset.mem_univ j), Finset.sdiff_singleton_eq_erase] at h
  exact h.congr_fun fun n => by
    simp only [g, Finset.prod_mul_distrib, Fintype.prod_ite_eq', boltzmannWeight_eq_prod]

/-- A fixed shift of the occupation number does not spoil polynomially weighted one-mode Gibbs
summability.  This is the tail form needed after finitely many creation operators have acted. -/
theorem summable_shiftedPow_oneModeBoltzmannWeight
    (β energy : ℝ) (hpos : 0 < β * energy) (shift power : ℕ) :
    Summable (fun k : ℕ =>
      ((k + shift : ℕ) : ℝ) ^ power * oneModeBoltzmannWeight β energy k) := by
  have htail : Summable (fun k : ℕ =>
      ((k + shift : ℕ) : ℝ) ^ power * Real.exp (-(β * energy) * (k + shift : ℕ))) :=
    (Real.summable_pow_mul_exp_neg_nat_mul power hpos).comp_injective
      (fun _ _ hk => Nat.add_right_cancel hk)
  refine (htail.mul_left (Real.exp (β * energy * (shift : ℝ)))).congr fun k => ?_
  rw [mul_left_comm, ← Real.exp_add]
  unfold oneModeBoltzmannWeight
  rw [show β * energy * (shift : ℝ) + -(β * energy) * ((k + shift : ℕ) : ℝ) =
    (k : ℝ) * (-β * energy) by push_cast; ring]

/-- Mode-dependent shifted occupation powers are summable against the free bosonic Gibbs weight.

Each mode has its own natural-number shift and power. Zero shifts give occupation monomials;
constant shifts and powers give product estimates for all modes at once. -/
theorem summable_shiftedOccupationPowerProduct_boltzmannWeight [Fintype Mode]
    (ε : Mode → ℝ) (β : ℝ) (hpos : ∀ i, 0 < β * ε i) (shift power : Mode → ℕ) :
    Summable (fun n : Occupation Mode =>
      (∏ i, ((n i + shift i : ℕ) : ℝ) ^ power i) * boltzmannWeight ε β n) := by
  let g (i : Mode) (k : ℕ) :=
    ((k + shift i : ℕ) : ℝ) ^ power i * oneModeBoltzmannWeight β (ε i) k
  have hg (i : Mode) : Summable (g i) :=
    summable_shiftedPow_oneModeBoltzmannWeight β (ε i) (hpos i) (shift i) (power i)
  refine (Finsupp.hasSum_prod g _ (fun i => (hg i).hasSum)
    (fun i => (hg i).norm)).summable.congr fun n => ?_
  simp only [g, Finset.prod_mul_distrib, boltzmannWeight_eq_prod]

open QuantumTheory

/-- A summable free-boson partition sum controls every shifted polynomial moment
of particle number, even with infinitely many modes. The bound is not uniform in
the spectrum, temperature or order. -/
theorem summable_shiftedParticleNumberPow_boltzmannWeight (ε : Mode → ℝ) (β : ℝ)
    (hs : EigenbasisGibbsSummable (freeEigenvalue ε) β) (shift power : ℕ) :
    Summable (fun n : Occupation Mode =>
      ((particleNumber n + shift : ℕ) : ℝ) ^ power * boltzmannWeight ε β n) := by
  obtain ⟨hpos, hmode⟩ := (eigenbasisGibbsSummable_freeEigenvalue_iff ε β).mp hs
  rcases isEmpty_or_nonempty Mode with hempty | hne
  · haveI : Subsingleton (Occupation Mode) := ⟨fun _ _ => Finsupp.ext fun i => isEmptyElim i⟩
    exact Summable.of_finite
  have htop : Filter.Tendsto (fun i => β * ε i) Filter.cofinite Filter.atTop := by
    refine Filter.tendsto_atTop.mpr fun b => ?_
    filter_upwards [(eigenbasisBoltzmannWeight_summable ε β hmode).tendsto_cofinite_zero.eventually_le_const
      (Real.exp_pos (-b))] with i hi
    rwa [eigenbasisBoltzmannWeight, Real.exp_le_exp, neg_mul, neg_le_neg_iff] at hi
  obtain ⟨j, hj⟩ := htop.exists_forall_le
  let c := ε j / 2
  have hc : 0 < β * c := by
    unfold c
    rw [← mul_div_assoc]
    exact half_pos (hpos j)
  have hshift : EigenbasisGibbsSummable (freeEigenvalue (fun i => ε i - c)) β := by
    apply (eigenbasisGibbsSummable_freeEigenvalue_iff _ _).mpr
    refine ⟨fun i => ?_, ?_⟩
    · rw [mul_sub, sub_pos]
      exact lt_of_lt_of_le (by unfold c; rw [← mul_div_assoc]; exact half_lt_self (hpos j)) (hj i)
    · simpa only [sub_eq_add_neg] using eigenbasisGibbsSummable_add_const ε β (-c) hmode
  have hs₁ := summable_shiftedPow_oneModeBoltzmannWeight β c hc shift power
  refine ((eigenbasisBoltzmannWeight_summable _ _ hshift).mul_left
    (∑' k, ((k + shift : ℕ) : ℝ) ^ power * oneModeBoltzmannWeight β c k)).of_nonneg_of_le
    (fun n => mul_nonneg (by positivity) (Real.exp_nonneg _)) fun n => ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_right
    (hs₁.le_tsum (particleNumber n) (fun _ _ => mul_nonneg (by positivity) (Real.exp_nonneg _)))
    (eigenbasisBoltzmannWeight_nonneg _ _ _))
  apply le_of_eq
  rw [mul_assoc, boltzmannWeight, oneModeBoltzmannWeight, eigenbasisBoltzmannWeight,
    ← Real.exp_add, freeEigenvalue, freeEigenvalue, Common.occupationEnergy_sub_const]
  congr 2
  unfold particleNumber
  ring

end SecondQuantization.Bosonic
