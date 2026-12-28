import LeanCondensedMatter.QuantumTheory.LinearResponse.Lehmann.FiniteTable

set_option linter.style.header false

/-!
# Passivity of the finite Lehmann response

For source coupling `−F B`, a probe paired with its adjoint has spectral product
`Aₘₙ Bₙₘ = ‖Aₘₙ‖²`. If the populations decrease with energy across the active
transitions, `z χ(z)` is a scalar Herglotz function (nonnegative imaginary part
on the upper half-plane). For the standard convention see Welters, Avniel and
Johnson, arXiv:1405.0238, §II.B, Eqs. (6)–(7).

The result is algebraic at nonzero imaginary energy. It assumes neither a Gibbs
ensemble nor a physical relaxation mechanism.
-/

namespace QuantumTheory.LinearResponse

open Complex
open scoped ComplexConjugate

noncomputable section

variable {ι : Type*} [Fintype ι] (table : FiniteLehmannTable ι)

private theorem im_mul_ofReal_div_add (z : ℂ) (w d : ℝ) (_hd : (d : ℂ) + z ≠ 0) :
    (z * ((w : ℂ) / ((d : ℂ) + z))).im =
      z.im * (d * w) / normSq ((d : ℂ) + z) := by
  rw [← mul_div_assoc, div_im, ← sub_div, mul_div_assoc]
  simp only [mul_im, mul_re, ofReal_re, ofReal_im, add_re, add_im, mul_zero, sub_zero, zero_add]
  ring

/-- The imaginary part of the frequency-weighted susceptibility is a sum of broadened
signed spectral weights. This identity includes arbitrary diagonal populations. -/
theorem im_mul_finiteLehmannTableComplexEnergyResponse_of_adjoint
    (hB : ∀ m n, table.matrixB n m = conj (table.matrixA m n)) (z : ℂ) :
    (z * finiteLehmannTableComplexEnergyResponse table z).im =
      ∑ mn : ι × ι,
        if ((table.energy mn.1 - table.energy mn.2 : ℝ) : ℂ) + z = 0 then 0 else
        z.im * ((table.energy mn.1 - table.energy mn.2) *
          ((table.probability mn.2 - table.probability mn.1) *
            normSq (table.matrixA mn.1 mn.2))) /
          normSq (((table.energy mn.1 - table.energy mn.2 : ℝ) : ℂ) + z) := by
  simp only [finiteLehmannTableComplexEnergyResponse, Finset.mul_sum, im_sum]
  apply Finset.sum_congr rfl
  intro mn _
  rw [FiniteLehmannTable.transitionNumerator, hB, mul_assoc, mul_conj, ← ofReal_mul]
  by_cases hd : ((table.energy mn.1 - table.energy mn.2 : ℝ) : ℂ) + z = 0
  · rw [ite_eq_left hd, hd, Complex.simplePoleFinitePart_at_zero, mul_zero, zero_im]
  · rw [ite_eq_right hd, Complex.simplePoleFinitePart_eq_div _ _ hd]
    exact im_mul_ofReal_div_add z _ _ hd

/-- Population ordering only on transitions addressed by the probe implies the passivity
inequality. Inversions on transitions with a vanishing matrix element do not enter. -/
theorem im_mul_finiteLehmannTableComplexEnergyResponse_nonneg_of_passive
    (hB : ∀ m n, table.matrixB n m = conj (table.matrixA m n))
    (hp : ∀ m n, table.matrixA m n ≠ 0 →
      0 ≤ (table.energy m - table.energy n) * (table.probability n - table.probability m))
    {z : ℂ} (hz : 0 ≤ z.im) :
    0 ≤ (z * finiteLehmannTableComplexEnergyResponse table z).im := by
  rw [im_mul_finiteLehmannTableComplexEnergyResponse_of_adjoint table hB]
  apply Finset.sum_nonneg
  intro mn _
  split
  · exact le_rfl
  by_cases ha : table.matrixA mn.1 mn.2 = 0
  · rw [ha, normSq_zero, mul_zero, mul_zero, mul_zero, zero_div]
  · rw [← mul_assoc (table.energy mn.1 - table.energy mn.2)]
    exact div_nonneg (mul_nonneg hz (mul_nonneg (hp _ _ ha) (normSq_nonneg _))) (normSq_nonneg _)

end

end QuantumTheory.LinearResponse
