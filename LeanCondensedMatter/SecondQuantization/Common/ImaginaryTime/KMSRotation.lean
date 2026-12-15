import LeanCondensedMatter.Math.Analysis.InfiniteSum.FinsuppTrace
import LeanCondensedMatter.SecondQuantization.Common.ImaginaryTime.DiagonalEvolution

set_option linter.style.header false

/-!
# KMS-type trace rotation for a fixed energy shift

With `D = exp(-βH₀)` and `q = E_out - E_in`, the conjugation eigenvalue gives
`D C = exp(-βq) C D`. Rotating the rightmost factor in a trace uses the inverse:
`Tr[D (A C)] = exp(βq) Tr[D (C A)]`. Thus annihilation (`q = -εᵢ`) contributes
`exp(-βεᵢ)`, and creation (`q = +εᵢ`) contributes `exp(βεᵢ)`. Compare the
oscillator annihilation step in Schönhammer, arXiv:2008.11005, Eq. (18).

The configuration-general `hasSum_diagonalEvolution_comp_rotate` theorem takes a sufficient
double-series summability condition explicitly. In finite configurations it is automatic. The
trace peel identity combining this rotation with scalar exchange lives in
`Common/Thermal/BlochDeDominicis/Unnormalized/PeelFirstTrace.lean`.
-/

namespace SecondQuantization
namespace Common

variable {Config : Type*}

/-- The KMS-type trace rotation on any configuration type, obtained from
`Finsupp.hasSum_diagonal_comp_comm`. The double-series summability hypothesis `h` is explicit; finite
configuration spaces discharge it automatically, while infinite bosonic occupation spaces require
analytic estimates. -/
theorem hasSum_diagonalEvolution_comp_rotate
    (energy : Config → ℝ) (β q : ℝ) (A C : AlgebraicFock Config →ₗ[ℂ] AlgebraicFock Config)
    (hC : heisenbergEvolve energy (-β) C = Complex.exp ((q * (-β) : ℝ) : ℂ) • C)
    (h : Summable (Function.uncurry (fun n k =>
      matrixCoeff (diagonalEvolution energy (-β) * A) n k * matrixCoeff C k n))) :
    HasSum (fun n => matrixCoeff (diagonalEvolution energy (-β) * (A * C)) n n)
      (Complex.exp ((q * β : ℝ) : ℂ) *
        Finsupp.tsumTrace (diagonalEvolution energy (-β) * (C * A))) ∧
      Summable (fun n => matrixCoeff (diagonalEvolution energy (-β) * (C * A)) n n) := by
  have hKMS := diagonalEvolution_mul_of_heisenbergEvolve_eq_smul hC
  have hKMS' : C * diagonalEvolution energy (-β) =
      Complex.exp ((q * β : ℝ) : ℂ) • (diagonalEvolution energy (-β) * C) := by
    rw [show ((q * β : ℝ) : ℂ) = -((q * -β : ℝ) : ℂ) by rw [mul_neg, Complex.ofReal_neg, neg_neg],
      Complex.exp_neg]
    exact (eq_inv_smul_iff₀ (Complex.exp_ne_zero _)).2 hKMS.symm
  have hcyc := Finsupp.hasSum_diagonal_comp_comm (diagonalEvolution energy (-β) * A) C h
  simp only [← Module.End.mul_eq_comp, mul_assoc] at hcyc
  rw [← mul_assoc C, hKMS', smul_mul_assoc, mul_assoc, Finsupp.tsumTrace_smul] at hcyc
  exact ⟨hcyc.1, (summable_mul_left_iff (Complex.exp_ne_zero ((q * β : ℝ) : ℂ))).mp hcyc.2⟩

end Common
end SecondQuantization
