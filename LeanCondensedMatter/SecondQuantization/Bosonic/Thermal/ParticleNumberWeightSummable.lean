import LeanCondensedMatter.SecondQuantization.Bosonic.Thermal.BoltzmannWeightSummable

set_option linter.style.header false

/-!
# Summability of particle-number-weighted bosonic Gibbs weights

For a fixed mode `j`, the series `Σ n, n(j) e^{-βE(n)}` converges under the same positivity
assumption as the partition sum. The proof replaces the `j`th one-mode geometric series by its
index-weighted version and applies the same finite-product `Finsupp` summation theorem.
-/

namespace SecondQuantization
namespace Bosonic

noncomputable section

variable {Mode : Type*}

/-- File-local classical decidable equality, kept out of public theorem signatures. -/
local instance instDecidableEqParticleNumberWeightSummable : DecidableEq Mode := Classical.decEq Mode

section FintypeMode

variable [Fintype Mode]

/-- The particle-number-weighted free Boltzmann series has its product closed form. -/
theorem hasSum_particleNumber_boltzmannWeight (ε : Mode → ℝ) (β : ℝ)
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

end FintypeMode

end
end Bosonic
end SecondQuantization
