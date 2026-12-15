import LeanCondensedMatter.Math.Analysis.InfiniteSum.FinsuppTrace
import LeanCondensedMatter.Math.Algebra.QCommutator
import LeanCondensedMatter.SecondQuantization.Common.ImaginaryTime.KMSRotation

set_option linter.style.header false

/-!
# Trace-level peel-first identity from KMS cyclicity

Combining the generic scalar-exchange product identity with KMS cyclicity for an arbitrary-length
remaining product gives a self-referential trace equation. Moving `C₁` from the end of the product back to
the front contributes `w₁ = exp(q₁ β)`, while the exchange algebra contributes
`ζ ^ l.length`, yielding

`(1 - ζ^{l.length} w₁) Tr[e^{-βH₀}(C₁ B₁⋯Bₖ)]
  = Tr[e^{-βH₀} ScalarExchange.peelSum Prod.fst Prod.snd ζ [(B₁,c₁),…,(Bₖ,cₖ)]]`.

The identity is expressed through `Finsupp.tsumTrace` with one double-series summability hypothesis, independently
of configuration cardinality. Finite Gibbs expectations specialize it through automatic summability
and the finite trace-coordinate bridge; infinite bosonic occupation spaces provide convergence proofs.
Both diagonal sums follow from the same rotation, so their difference needs no extra hypothesis.

`ScalarExchange.peelSum` is defined in the position-indexed form used to
match individual exchange terms with perfect-pairing recursion.
-/

namespace SecondQuantization
namespace Common

variable {Config : Type*}

/-- The configuration-general trace-level peel-first identity. It requires the scalar-exchange
relations and the imaginary-time eigenvalue-shift equation. The summable rotation controls
both orders in the exchange relation (compare Schönhammer, arXiv:2008.11005, Eq. (18)). -/
theorem tsumTrace_diagonalEvolution_comp_peel
    (energy : Config → ℝ) (β q1 : ℝ) (ζ : ℂ)
    (C1 : AlgebraicFock Config →ₗ[ℂ] AlgebraicFock Config)
    (l : List ((AlgebraicFock Config →ₗ[ℂ] AlgebraicFock Config) × ℂ))
    (hC1 : heisenbergEvolve energy (-β) C1 = Complex.exp ((q1 * (-β) : ℝ) : ℂ) • C1)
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

end Common
end SecondQuantization
