import LeanCondensedMatter.SecondQuantization.Common.Algebra.ExchangeAlgebra
import LeanCondensedMatter.SecondQuantization.Common.Algebra.FieldLabel

set_option linter.style.header false

/-!
# Exchange relation for labelled ladder operators

The reverse mixed bracket follows from the forward one because the exchange sign squares to one.
-/

namespace SecondQuantization.Common.ExchangeAlgebra

/-- On algebraic Fock space both ordered mixed brackets and both equal-kind brackets
are scalar identities. No thermal state or finiteness of the modes is required. -/
theorem qCommutator_ladderOperator (s : Statistics) {Mode : Type*} (Config : Type*)
    [DecidableEq Mode] [E : ExchangeAlgebra s Mode Config] (C D : FieldLabel Mode) :
    ScalarExchange.qCommutator (s.zetaInt : ℂ)
      (C.ladderOperator E.create E.annihilate) (D.ladderOperator E.create E.annihilate) =
      FieldLabel.exchangeValue s C D • (LinearMap.id : AlgebraicFock Config →ₗ[ℂ] AlgebraicFock Config) := by
  cases C <;> cases D <;>
    simp only [FieldLabel.ladderOperator, FieldLabel.exchangeValue, E.annihilate_annihilate,
      E.create_create, E.annihilate_create, zero_smul, ite_smul, one_smul]
  rename_i i j
  have h := E.annihilate_create j i
  have hz : (s.zetaInt : ℂ) * s.zetaInt = 1 := by exact_mod_cast s.zeta_sq
  simpa only [ScalarExchange.qCommutator_eq, smul_sub, smul_smul, hz, one_smul, neg_sub,
    smul_ite, smul_zero, neg_ite, neg_smul, neg_zero, eq_comm] using
    congrArg (fun x => -((s.zetaInt : ℂ) • x)) h

end SecondQuantization.Common.ExchangeAlgebra
