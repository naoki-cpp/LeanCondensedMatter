import LeanCondensedMatter.SecondQuantization.Bosonic.Algebra.CreationAnnihilation
import LeanCondensedMatter.Math.Algebra.QCommutator
import LeanCondensedMatter.SecondQuantization.Bosonic.Algebra.CCR
import LeanCondensedMatter.SecondQuantization.Common.Algebra.LadderLabel
import LeanCondensedMatter.SecondQuantization.Common.Algebra.LadderExchange
import Mathlib.Algebra.Module.LinearMap.End

set_option linter.style.header false

/-!
# Free-boson thermal operator data

Ordered products and their CCR peel use only algebraic Fock operators. The KMS rotation,
Gibbs convergence and normalized contractions are separate thermal steps.
-/

namespace SecondQuantization
namespace Bosonic

open Common

noncomputable section

variable {Mode : Type*}

@[simp] theorem orderedProduct_nil :
    Common.ladderProduct create annihilate ([] : List (Common.LadderLabel Mode)) = LinearMap.id := by
  simp [Common.ladderProduct, Module.End.one_eq_id]

@[simp] theorem orderedProduct_cons (field : Common.LadderLabel Mode)
    (fields : List (Common.LadderLabel Mode)) :
    Common.ladderProduct create annihilate (field :: fields) =
      (field.ladderOperator create annihilate).comp (Common.ladderProduct create annihilate fields) := by
  simp [Common.ladderProduct, Module.End.mul_eq_comp]

variable [DecidableEq Mode]

/-- Repeated CCR exchange of the first free thermal operator through an arbitrary finite tail. -/
theorem ladderOperator_comp_orderedProduct
    (C : Common.LadderLabel Mode) (fields : List (Common.LadderLabel Mode)) :
    (C.ladderOperator create annihilate).comp (Common.ladderProduct create annihilate fields) =
      ScalarExchange.peelSum (fun l : LadderLabel Mode => l.ladderOperator create annihilate)
        (LadderLabel.exchangeValue .boson C) 1 fields +
        (Common.ladderProduct create annihilate fields).comp (C.ladderOperator create annihilate) := by
  have h := ScalarExchange.mul_prod_eq_peelSum
    (fun l : LadderLabel Mode => l.ladderOperator create annihilate) (LadderLabel.exchangeValue .boson C) (1 : ℂ)
    (C.ladderOperator create annihilate) fields (fun D _ => by
      simpa only [Statistics.zetaInt_boson, Int.cast_one] using!
        sub_eq_iff_eq_add.mp
          (exchangeAlgebra.qCommutator_ladderOperator C D))
  simpa [Common.ladderProduct,
    Module.End.mul_eq_comp] using h

end
end Bosonic
end SecondQuantization
