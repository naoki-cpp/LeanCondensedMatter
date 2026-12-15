import LeanCondensedMatter.SecondQuantization.Bosonic.Thermal.BoltzmannWeightSummable

set_option linter.style.header false

/-!
# Polynomial occupation moments of the free bosonic Gibbs weight

Fixed finite products of bosonic ladder operators have occupation-basis coefficients with polynomial
growth.  This module owns the reusable finite-mode polynomial majorants for the genuinely infinite
bosonic occupation space.  The shifted total-particle-number moments
follow from the same modewise majorants.

On a finite mode type, each mode contributes a one-dimensional series `k^p r^k`, which is summable
for `|r| < 1`; `Finsupp.hasSum_prod` then reconstructs the infinite occupation-space sum.
Mode-dependent shifted powers use one analytic interface for monomials and tails of finite ladder
products.
-/

namespace SecondQuantization
namespace Bosonic

noncomputable section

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

variable {Mode : Type*} [Fintype Mode]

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

set_option linter.unusedFintypeInType false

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

end
end Bosonic
end SecondQuantization
