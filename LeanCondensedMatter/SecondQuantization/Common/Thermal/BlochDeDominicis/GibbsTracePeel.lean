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
the whole peel before expanding it into a sum. The convergence proof for that peel
comes from the difference of the two summable diagonals.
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
    ∃ z, HasSum (fun n => matrixCoeff (diagonalEvolution energy (-β) * (A * C)) n n)
        (Complex.exp ((q * β : ℝ) : ℂ) * z) ∧
      HasSum (fun n => matrixCoeff (diagonalEvolution energy (-β) * (C * A)) n n) z := by
  have hKMS := diagonalEvolution_mul_of_heisenbergEvolve_eq_smul hC
  have hKMS' : C * diagonalEvolution energy (-β) =
      Complex.exp ((q * β : ℝ) : ℂ) • (diagonalEvolution energy (-β) * C) := by
    rw [show ((q * β : ℝ) : ℂ) = -((q * -β : ℝ) : ℂ) by rw [mul_neg, Complex.ofReal_neg, neg_neg],
      Complex.exp_neg]
    exact (eq_inv_smul_iff₀ (Complex.exp_ne_zero _)).2 hKMS.symm
  obtain ⟨z, hl, hr⟩ := Finsupp.hasSum_diagonal_comp_comm (diagonalEvolution energy (-β) * A) C h
  simp only [← Module.End.mul_eq_comp, mul_assoc] at hl hr
  rw [← mul_assoc C, hKMS', smul_mul_assoc, mul_assoc] at hr
  have hne := Complex.exp_ne_zero ((q * β : ℝ) : ℂ)
  refine ⟨(Complex.exp ((q * β : ℝ) : ℂ))⁻¹ * z, ?_, ?_⟩
  · rw [mul_inv_cancel_left₀ hne]
    exact hl
  · refine (hr.mul_left _).congr_fun ?_
    intro n
    simp only [LinearMap.smul_apply, Finsupp.smul_apply, smul_eq_mul, inv_mul_cancel_left₀ hne]
    rfl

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
    ∃ (hfront : Summable fun n => matrixCoeff (diagonalEvolution energy (-β) *
        (C1 * (List.prod (l.map Prod.fst)))) n n)
      (hpeel : Summable fun n => matrixCoeff (diagonalEvolution energy (-β) *
        ScalarExchange.peelSum Prod.fst Prod.snd ζ l) n n),
      (1 - ζ ^ l.length * Complex.exp ((q1 * β : ℝ) : ℂ)) *
          Finsupp.tsumTrace (diagonalEvolution energy (-β) *
            (C1 * (List.prod (l.map Prod.fst)))) hfront =
        Finsupp.tsumTrace (diagonalEvolution energy (-β) *
          ScalarExchange.peelSum Prod.fst Prod.snd ζ l) hpeel := by
  have hex := ScalarExchange.mul_prod_eq_peelSum Prod.fst Prod.snd ζ C1 l
    (fun p hp => sub_eq_iff_eq_add.mp (hcomm p hp))
  obtain ⟨z, hrot, hfront⟩ := hasSum_diagonalEvolution_comp_rotate energy β q1
    (l.map Prod.fst).prod C1 hC1 hRotate
  have hdiff := hfront.sub (hrot.mul_left (ζ ^ l.length))
  have hpeel := hdiff.congr_fun (g := fun n => matrixCoeff (diagonalEvolution energy (-β) *
      ScalarExchange.peelSum Prod.fst Prod.snd ζ l) n n) (fun n => by
    rw [← sub_eq_iff_eq_add.mpr hex, mul_sub, mul_smul_comm]
    rfl)
  refine ⟨hfront.summable, hpeel.summable, ?_⟩
  have htrace : Finsupp.tsumTrace (diagonalEvolution energy (-β) *
      (C1 * (List.prod (l.map Prod.fst)))) hfront.summable = z := hfront.tsum_eq
  rw [sub_mul, one_mul, mul_assoc, htrace]
  exact hpeel.tsum_eq.symm

/-- Normalize the peel with nonzero partition trace and exchange denominator. -/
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
    (hβ : Summable fun n => matrixCoeff (diagonalEvolution energy (-β)) n n)
    (_hZ : Finsupp.tsumTrace (diagonalEvolution energy (-β)) hβ ≠ 0)
    (hne : (1 : ℂ) - ζ ^ l.length * Complex.exp ((q1 * β : ℝ) : ℂ) ≠ 0) :
    ∃ (hfront : Summable fun n => matrixCoeff (diagonalEvolution energy (-β) *
        (C1 * (List.prod (l.map Prod.fst)))) n n)
      (hpeel : Summable fun n => matrixCoeff (diagonalEvolution energy (-β) *
        ScalarExchange.peelSum Prod.fst Prod.snd ζ l) n n),
      (Finsupp.tsumTrace (diagonalEvolution energy (-β) * (C1 * (List.prod (l.map Prod.fst)))) hfront /
        Finsupp.tsumTrace (diagonalEvolution energy (-β)) hβ) =
        (Finsupp.tsumTrace (diagonalEvolution energy (-β) *
            ScalarExchange.peelSum Prod.fst Prod.snd ζ l) hpeel /
          Finsupp.tsumTrace (diagonalEvolution energy (-β)) hβ) /
          (1 - ζ ^ l.length * Complex.exp ((q1 * β : ℝ) : ℂ)) := by
  obtain ⟨hfront, hpeel, he⟩ := tsumTrace_diagonalEvolution_comp_peel energy β q1 ζ C1 l hC1 hcomm hRotate
  refine ⟨hfront, hpeel, (eq_div_iff hne).2 ?_⟩
  rw [mul_comm, ← mul_div_assoc, he]

end Common
end SecondQuantization
