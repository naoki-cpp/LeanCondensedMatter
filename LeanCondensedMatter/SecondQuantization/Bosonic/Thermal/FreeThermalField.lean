import LeanCondensedMatter.SecondQuantization.Bosonic.Algebra.CreationAnnihilation
import LeanCondensedMatter.Math.Algebra.QCommutator
import LeanCondensedMatter.SecondQuantization.Bosonic.Algebra.CCR
import LeanCondensedMatter.SecondQuantization.Common.Algebra.FieldLabel
import LeanCondensedMatter.SecondQuantization.Common.Algebra.LadderExchange
import Mathlib.Algebra.Module.LinearMap.End

set_option linter.style.header false

/-!
# Free-boson thermal field data

Ordered products and their CCR peel use only algebraic Fock operators. The KMS rotation,
Gibbs convergence and normalized contractions are separate thermal steps.
-/

namespace SecondQuantization
namespace Bosonic

open Common

noncomputable section

variable {Mode : Type*}

/-- Ordered composition of free thermal fields, with the leftmost list entry acting last. -/
def orderedProduct (fields : List (Common.FieldLabel Mode)) :
    FockSpace Mode →ₗ[ℂ] FockSpace Mode :=
  (fields.map (fun l : FieldLabel Mode => l.ladderOperator create annihilate)).prod

@[simp] theorem orderedProduct_nil :
    orderedProduct ([] : List (Common.FieldLabel Mode)) = LinearMap.id := by
  simp [orderedProduct, Module.End.one_eq_id]

@[simp] theorem orderedProduct_cons (field : Common.FieldLabel Mode)
    (fields : List (Common.FieldLabel Mode)) :
    orderedProduct (field :: fields) =
      (field.ladderOperator create annihilate).comp (orderedProduct fields) := by
  simp [orderedProduct, Module.End.mul_eq_comp]

variable [DecidableEq Mode]

/-- Repeated CCR exchange of the first free thermal field through an arbitrary finite tail. -/
theorem ladderOperator_comp_orderedProduct
    (C : Common.FieldLabel Mode) (fields : List (Common.FieldLabel Mode)) :
    (C.ladderOperator create annihilate).comp (orderedProduct fields) =
      ScalarExchange.peelSum (fun l : FieldLabel Mode => l.ladderOperator create annihilate)
        (FieldLabel.exchangeValue .boson C) 1 fields +
        (orderedProduct fields).comp (C.ladderOperator create annihilate) := by
  have h := ScalarExchange.mul_prod_eq_peelSum
    (fun l : FieldLabel Mode => l.ladderOperator create annihilate) (FieldLabel.exchangeValue .boson C) (1 : ℂ)
    (C.ladderOperator create annihilate) fields (fun D _ => by
      simpa only [Statistics.zetaInt_boson, Int.cast_one] using!
        sub_eq_iff_eq_add.mp
          (exchangeAlgebra.qCommutator_ladderOperator C D))
  simpa [orderedProduct,
    Module.End.mul_eq_comp] using h

end
end Bosonic
end SecondQuantization
