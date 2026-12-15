import LeanCondensedMatter.SecondQuantization.Bosonic.Thermal.PartitionFunction
import LeanCondensedMatter.Math.Analysis.InfiniteSum.FinsuppProduct
import Mathlib.Analysis.SpecificLimits.Normed

set_option linter.style.header false
set_option linter.unusedFintypeInType false

/-!
# Occupation moments of the free bosonic Gibbs weight

For finitely many modes, one-mode geometric series give both the exact first moment
of a fixed occupation and polynomial bounds for finite ladder products. The total
particle number is the sum of all occupations (Lewin–Nam–Rougerie, arXiv:1410.0335,
(2.7), (2.10) and Appendix A).
-/

namespace SecondQuantization.Bosonic

variable {Mode : Type*} [Fintype Mode]

open scoped Classical in
/-- The unnormalized first moment of mode `j`, not the total particle number.
Only the geometric series at `j` acquires a factor of the occupation. -/
theorem hasSum_modeOccupation_boltzmannWeight (ε : Mode → ℝ) (β : ℝ)
    (hpos : ∀ i, 0 < β * ε i) (j : Mode) :
    HasSum (fun n : Occupation Mode => (n j : ℝ) * boltzmannWeight ε β n)
      (Real.exp (-β * ε j) / (1 - Real.exp (-β * ε j)) ^ 2 *
        ∏ i ∈ Finset.univ.erase j, (1 - Real.exp (-β * ε i))⁻¹) := by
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
constant shifts and powers give the majorants needed by fixed-length ladder products. -/
theorem summable_shiftedOccupationPowerProduct_boltzmannWeight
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

/-- Every fixed polynomial moment of the shifted total occupation is finite.
No uniformity in the number of modes, temperature or order is claimed. -/
theorem summable_shiftedParticleNumberPow_boltzmannWeight (ε : Mode → ℝ) (β : ℝ)
    (hpos : ∀ i, 0 < β * ε i) (shift power : ℕ) :
    Summable (fun n : Occupation Mode =>
      ((particleNumber n + shift : ℕ) : ℝ) ^ power * boltzmannWeight ε β n) := by
  classical
  have hs := summable_shiftedOccupationPowerProduct_boltzmannWeight ε β hpos
    (fun _ => 1) (fun _ => power)
  refine (hs.mul_left (((shift + 1 : ℕ) : ℝ) ^ power)).of_nonneg_of_le
    (fun n => mul_nonneg (by positivity) (Real.exp_nonneg _)) fun n => ?_
  rw [← mul_assoc, Finset.prod_pow, ← mul_pow]
  refine mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) ?_ _) (Real.exp_nonneg _)
  have h (s : Finset Mode) : (∑ i ∈ s, n i) + 1 ≤ ∏ i ∈ s, (n i + 1) := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert i s hi ih =>
      rw [Finset.sum_insert hi, Finset.prod_insert hi]
      refine le_trans ?_ (Nat.mul_le_mul_left (n i + 1) ih)
      rw [Nat.add_mul, Nat.one_mul, Nat.mul_add, Nat.mul_one]
      omega
  rw [particleNumber_eq_sum_univ]
  have hle := Nat.mul_le_mul_left (shift + 1) (h Finset.univ)
  have hfinal : (∑ i, n i) + shift ≤ (shift + 1) * ∏ i, (n i + 1) := by
    refine le_trans ?_ hle
    rw [Nat.add_mul, Nat.one_mul, Nat.mul_add, Nat.mul_one]
    omega
  exact_mod_cast hfinal

end SecondQuantization.Bosonic
