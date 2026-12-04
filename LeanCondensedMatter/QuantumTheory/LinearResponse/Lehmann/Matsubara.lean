import LeanCondensedMatter.QuantumTheory.LinearResponse.Lehmann.FiniteTable
import LeanCondensedMatter.QuantumTheory.Gibbs.Boltzmann
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex

set_option linter.style.header false

/-!
# Finite Gibbs Matsubara response

In energy units for imaginary time, the positive Matsubara energy is
`ν = 2π n / β`. The connected Euclidean correlation with positive sign
has Fourier coefficient equal to the canonical Lehmann response at
`omega = 0, eta = ν / hbar`. This matches the response convention
`+i / hbar` used in the transition weights. No zero-frequency limit or
analytic continuation of an infinite system is asserted.
-/

namespace QuantumTheory
namespace LinearResponse

open scoped BigOperators

noncomputable section

variable {ι : Type*} [Fintype ι]

/-- The finite spectral expression for the connected ordered Euclidean
correlation. The imaginary-time coordinate is in inverse-energy units. -/
def finiteLehmannTableConnectedEuclidean
    (table : FiniteLehmannTable ι) (τ : ℝ) : ℂ :=
  (∑ mn : ι × ι,
    (table.probability mn.1 : ℂ) *
      Complex.exp ((table.energy mn.1 - table.energy mn.2 : ℝ) * (τ : ℂ)) *
      table.matrixA mn.1 mn.2 * table.matrixB mn.2 mn.1) -
    (∑ m, (table.probability m : ℂ) * table.matrixA m m) *
      (∑ n, (table.probability n : ℂ) * table.matrixB n n)

private theorem integral_matsubara_mode (β ν d : ℝ) (hν : ν ≠ 0)
    (hphase : Complex.exp (Complex.I * (ν : ℂ) * (β : ℂ)) = 1) :
    (∫ τ in (0 : ℝ)..β,
      Complex.exp (((d : ℂ) + Complex.I * (ν : ℂ)) * (τ : ℂ))) =
      (Complex.exp ((d : ℂ) * (β : ℂ)) - 1) /
        ((d : ℂ) + Complex.I * (ν : ℂ)) := by
  have hne : (d : ℂ) + Complex.I * (ν : ℂ) ≠ 0 := by
    intro h
    apply hν
    simpa using congrArg Complex.im h
  rw [integral_exp_mul_complex hne]
  simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero]
  rw [add_mul, Complex.exp_add, hphase, mul_one]

/-- At every positive bosonic Matsubara energy the Fourier coefficient of
the connected finite Gibbs spectral correlation agrees with the canonical
fixed-rate Lehmann response. In particular, the constant disconnected term
and all degenerate-energy transitions vanish at these frequencies. -/
theorem integral_finiteLehmannTableConnectedEuclidean_eq_response
    (table : FiniteLehmannTable ι) (β hbar : ℝ)
    (hβ : 0 < β) (hhbar : 0 < hbar) (n : ℕ) (hn : 0 < n)
    (hp : ∀ m, table.probability m = eigenbasisGibbsProbability table.energy β m) :
    let ν := 2 * Real.pi * (n : ℝ) / β
    (∫ τ in (0 : ℝ)..β,
      Complex.exp (Complex.I * (ν : ℂ) * (τ : ℂ)) *
        finiteLehmannTableConnectedEuclidean table τ) =
      finiteLehmannTableResponse hbar 0 (ν / hbar) table := by
  classical
  dsimp only
  let ν := 2 * Real.pi * (n : ℝ) / β
  have hν : 0 < ν := div_pos (mul_pos (mul_pos (by norm_num) Real.pi_pos)
    (by exact_mod_cast hn)) hβ
  have hphase : Complex.exp (Complex.I * (ν : ℂ) * (β : ℂ)) = 1 := by
    rw [show Complex.I * (ν : ℂ) * (β : ℂ) =
      (n : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) by
        dsimp [ν]
        push_cast
        field_simp [ne_of_gt hβ]
        <;> ring]
    exact Complex.exp_nat_mul_two_pi_mul_I n
  let d (mn : ι × ι) := table.energy mn.1 - table.energy mn.2
  let w (mn : ι × ι) := (table.probability mn.1 : ℂ) *
    table.matrixA mn.1 mn.2 * table.matrixB mn.2 mn.1
  let c := (∑ m, (table.probability m : ℂ) * table.matrixA m m) *
    (∑ m, (table.probability m : ℂ) * table.matrixB m m)
  let f (mn : ι × ι) (τ : ℝ) :=
    w mn * Complex.exp (((d mn : ℂ) + Complex.I * (ν : ℂ)) * (τ : ℂ))
  have hf : ∀ mn, Continuous (f mn) := by intro mn; unfold f; fun_prop
  have hconst : Continuous (fun τ : ℝ =>
      c * Complex.exp ((0 + Complex.I * (ν : ℂ)) * (τ : ℂ))) := by fun_prop
  change (∫ τ in (0 : ℝ)..β,
    Complex.exp (Complex.I * (ν : ℂ) * (τ : ℂ)) *
      finiteLehmannTableConnectedEuclidean table τ) = _
  have hfun (τ : ℝ) :
      Complex.exp (Complex.I * (ν : ℂ) * (τ : ℂ)) *
        finiteLehmannTableConnectedEuclidean table τ =
      (∑ mn, f mn τ) -
        c * Complex.exp ((0 + Complex.I * (ν : ℂ)) * (τ : ℂ)) := by
    unfold finiteLehmannTableConnectedEuclidean
    rw [mul_sub, Finset.mul_sum]
    congr 1
    · apply Finset.sum_congr rfl
      intro mn _
      unfold f w d
      push_cast
      rw [add_mul, Complex.exp_add]
      ring
    · simp [c, mul_comm]
  simp_rw [hfun]
  rw [intervalIntegral.integral_sub
    ((continuous_finset_sum _ fun mn _ => hf mn).intervalIntegrable _ _)
    (hconst.intervalIntegrable _ _),
    intervalIntegral.integral_finsetSum (fun mn _ => (hf mn).intervalIntegrable _ _),
    intervalIntegral.integral_const_mul]
  have hz := integral_matsubara_mode β ν 0 hν.ne' hphase
  push_cast at hz
  simp only [zero_mul, Complex.exp_zero, sub_self, zero_div] at hz
  rw [hz, mul_zero, sub_zero, finiteLehmannTableResponse]
  apply Finset.sum_congr rfl
  intro mn _
  unfold f
  rw [intervalIntegral.integral_const_mul, integral_matsubara_mode β ν (d mn) hν.ne' hphase]
  have hbalance : (table.probability mn.1 : ℂ) *
      Complex.exp ((d mn : ℂ) * (β : ℂ)) = (table.probability mn.2 : ℂ) := by
    rw [hp mn.1, hp mn.2]
    rw [← Complex.ofReal_mul, ← Complex.ofReal_exp, ← Complex.ofReal_mul]
    congr 1
    rw [mul_comm]
    exact (eigenbasisGibbsProbability_eq_exp_gap_mul table.energy β mn.1 mn.2).symm
  have hd : (d mn : ℂ) + Complex.I * (ν : ℂ) ≠ 0 := by
    intro h
    exact hν.ne' (by simpa using congrArg Complex.im h)
  have hden : lehmannDenominator hbar 0 (ν / hbar) (d mn) ≠ 0 :=
    lehmannDenominator_ne_zero _ _ _ _ (div_pos hν hhbar).ne'
  have hbarC : (hbar : ℂ) ≠ 0 := by exact_mod_cast hhbar.ne'
  change w mn * ((Complex.exp ((d mn : ℂ) * (β : ℂ)) - 1) /
    ((d mn : ℂ) + Complex.I * (ν : ℂ))) =
    (finiteLehmannTableTransitionData hbar table mn).frequencyTerm 0 (ν / hbar)
  simp only [LehmannTransitionData.frequencyTerm, lehmannTerm,
    finiteLehmannTableTransitionData, orderedLehmannTransitionData_weight,
    orderedLehmannTransitionData_energyGap, orderedLehmannTransitionWeight]
  change _ = _ * (lehmannDenominator hbar 0 (ν / hbar) (d mn))⁻¹
  have hdform : lehmannDenominator hbar 0 (ν / hbar) (d mn) =
      (-Complex.I / (hbar : ℂ)) * ((d mn : ℂ) + Complex.I * (ν : ℂ)) := by
    rw [lehmannDenominator_eq_energyDenominator _ _ _ _ hhbar.ne']
    push_cast
    rw [mul_zero, add_zero, mul_div_cancel₀ _ hbarC]
  unfold w
  rw [show (table.probability mn.1 : ℂ) *
      table.matrixA mn.1 mn.2 * table.matrixB mn.2 mn.1 *
      ((Complex.exp ((d mn : ℂ) * (β : ℂ)) - 1) /
        ((d mn : ℂ) + Complex.I * (ν : ℂ))) =
      (((table.probability mn.1 : ℂ) *
        Complex.exp ((d mn : ℂ) * (β : ℂ)) -
          (table.probability mn.1 : ℂ)) *
        table.matrixA mn.1 mn.2 * table.matrixB mn.2 mn.1) /
        ((d mn : ℂ) + Complex.I * (ν : ℂ)) by ring, hbalance]
  rw [← div_eq_mul_inv]
  apply (div_eq_div_iff hd hden).2
  rw [hdform]
  push_cast
  ring

end
end LinearResponse
end QuantumTheory
