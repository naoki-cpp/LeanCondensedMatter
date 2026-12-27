import LeanCondensedMatter.Math.Analysis.InfiniteSum.FinsuppTrace
import LeanCondensedMatter.Math.Algebra.QCommutator
import LeanCondensedMatter.SecondQuantization.Common.ImaginaryTime.DiagonalEvolution

set_option linter.style.header false

/-!
# Gibbs trace rotation and peel-first identity

Let `D = exp(-βH₀)` be the diagonal thermal weight and `q = E_out - E_in` the energy
shift of `C`. From `D C = exp(-βq) C D`, the right-to-left KMS trace rotation gives
`Tr[D(A C)] = exp(βq) Tr[D(C A)]`. A free annihilator contributes
`exp(-βεᵢ)`, as in Schönhammer, arXiv:2008.11005, Eq. (18). For a grand-canonical
weight the shift is computed with `H₀ - μN`, replacing `εᵢ` by `εᵢ - μ`. This is a diagonal trace
identity, not the analytic strip condition of a KMS state.

One summable double series controls both diagonal sums. This is automatic for a
finite configuration space, not for arbitrary operators on infinite bosonic Fock
space. Scalar exchange then gives the peel-first factor `1 - ζ ^ l.length * exp(βq)`
without a partition function or division by this factor. The ratio identity normalizes
the whole peel before expanding it into a sum, so no additivity of a totalized trace
is assumed.
-/

namespace SecondQuantization
namespace Common

variable {Config : Type*}

/-- Rotate a fixed-shift operator in a summable diagonal Gibbs trace without normalizing. -/
theorem hasSum_diagonalEvolution_comp_rotate
    (energy : Config → ℝ) (β q : ℝ) (A C : AlgebraicFock Config →ₗ[ℂ] AlgebraicFock Config)
    (hC : heisenbergEvolve (diagonalEvolutionEquiv energy) (-β) C = Complex.exp ((q * (-β) : ℝ) : ℂ) • C)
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

/-- Scalar exchange and trace rotation reduce a word to its position-indexed peel sum. -/
theorem tsumTrace_diagonalEvolution_comp_peel
    (energy : Config → ℝ) (β q1 : ℝ) (ζ : ℂ)
    (C1 : AlgebraicFock Config →ₗ[ℂ] AlgebraicFock Config)
    (l : List ((AlgebraicFock Config →ₗ[ℂ] AlgebraicFock Config) × ℂ))
    (hC1 : heisenbergEvolve (diagonalEvolutionEquiv energy) (-β) C1 = Complex.exp ((q1 * (-β) : ℝ) : ℂ) • C1)
    (hcomm : ∀ p ∈ l, ScalarExchange.qCommutator ζ C1 p.1 =
      p.2 • (1 : AlgebraicFock Config →ₗ[ℂ] AlgebraicFock Config))
    (hRotate : Summable (Function.uncurry (fun n k =>
      matrixCoeff (diagonalEvolution energy (-β) * (List.prod (l.map Prod.fst))) n k *
        matrixCoeff C1 k n))) :
    (1 - ζ ^ l.length * Complex.exp ((q1 * β : ℝ) : ℂ)) *
        Finsupp.tsumTrace (diagonalEvolution energy (-β) *
          (C1 * (List.prod (l.map Prod.fst)))) =
      Finsupp.tsumTrace (diagonalEvolution energy (-β) * (ScalarExchange.peelSum Prod.fst Prod.snd ζ l)) := by
  have hex := ScalarExchange.mul_prod_eq_peelSum Prod.fst Prod.snd ζ C1 l
    (fun p hp => sub_eq_iff_eq_add.mp (hcomm p hp))
  obtain ⟨hrot, hfront⟩ := hasSum_diagonalEvolution_comp_rotate energy β q1
    (l.map Prod.fst).prod C1 hC1 hRotate
  have hdiff := hfront.hasSum.sub (hrot.mul_left (ζ ^ l.length))
  rw [sub_mul, one_mul, mul_assoc]
  symm
  unfold Finsupp.tsumTrace
  apply HasSum.tsum_eq
  refine hdiff.congr_fun fun n => ?_
  rw [← sub_eq_iff_eq_add.mpr hex, mul_sub, mul_smul_comm]
  rfl

/-- Normalize the peel by the partition trace and the nonzero exchange
denominator. For a Gibbs-state interpretation the partition trace must
also be summable and nonzero; the equality of totalized ratios itself
does not divide out the partition trace. -/
theorem normalizedTsumTrace_eq_peel_div
    (energy : Config → ℝ) (β q1 : ℝ) (ζ : ℂ)
    (C1 : AlgebraicFock Config →ₗ[ℂ] AlgebraicFock Config)
    (l : List ((AlgebraicFock Config →ₗ[ℂ] AlgebraicFock Config) × ℂ))
    (hC1 : heisenbergEvolve (diagonalEvolutionEquiv energy) (-β) C1 = Complex.exp ((q1 * (-β) : ℝ) : ℂ) • C1)
    (hcomm : ∀ p ∈ l, ScalarExchange.qCommutator ζ C1 p.1 =
      p.2 • (1 : AlgebraicFock Config →ₗ[ℂ] AlgebraicFock Config))
    (hRotate : Summable (Function.uncurry (fun n k =>
      matrixCoeff (diagonalEvolution energy (-β) * (List.prod (l.map Prod.fst))) n k *
        matrixCoeff C1 k n)))
    (hne : (1 : ℂ) - ζ ^ l.length * Complex.exp ((q1 * β : ℝ) : ℂ) ≠ 0) :
    (Finsupp.tsumTrace (diagonalEvolution energy (-β) * (C1 * (List.prod (l.map Prod.fst)))) /
      Finsupp.tsumTrace (diagonalEvolution energy (-β))) =
      (Finsupp.tsumTrace (diagonalEvolution energy (-β) * (ScalarExchange.peelSum Prod.fst Prod.snd ζ l)) /
        Finsupp.tsumTrace (diagonalEvolution energy (-β))) /
        (1 - ζ ^ l.length * Complex.exp ((q1 * β : ℝ) : ℂ)) := by
  apply (eq_div_iff hne).2
  rw [mul_comm, ← mul_div_assoc,
    tsumTrace_diagonalEvolution_comp_peel energy β q1 ζ C1 l hC1 hcomm hRotate]

end Common
end SecondQuantization
