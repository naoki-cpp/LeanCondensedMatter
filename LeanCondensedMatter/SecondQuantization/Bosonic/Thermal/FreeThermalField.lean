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

/-- Free thermal fields use the common ladder label; only their realization is bosonic. -/
abbrev FreeThermalField (Mode : Type*) := Common.FieldLabel Mode

namespace FreeThermalField

variable {Mode : Type*}

/-- Algebraic-Fock realization of a free thermal field label. -/
def operator : FreeThermalField Mode → (FockSpace Mode →ₗ[ℂ] FockSpace Mode) :=
  fun field => field.ladderOperator Bosonic.create Bosonic.annihilate

/-- Ordered composition of free thermal fields, with the leftmost list entry acting last. -/
def orderedProduct (fields : List (FreeThermalField Mode)) :
    FockSpace Mode →ₗ[ℂ] FockSpace Mode :=
  (fields.map operator).prod

@[simp] theorem orderedProduct_nil :
    orderedProduct ([] : List (FreeThermalField Mode)) = LinearMap.id := by
  simp [orderedProduct, Module.End.one_eq_id]

@[simp] theorem orderedProduct_cons (field : FreeThermalField Mode)
    (fields : List (FreeThermalField Mode)) :
    orderedProduct (field :: fields) =
      field.operator.comp (orderedProduct fields) := by
  simp [orderedProduct, Module.End.mul_eq_comp]

variable [DecidableEq Mode]

/-- Bare bosonic CCR peel sum, before Gibbs/KMS rotation. -/
noncomputable def operatorPeelSum (C : FreeThermalField Mode)
    (fields : List (FreeThermalField Mode)) : FockSpace Mode →ₗ[ℂ] FockSpace Mode :=
  ScalarExchange.peelSum operator
    (FieldLabel.exchangeValue .boson C) 1 fields

/-- Repeated CCR exchange of the first free thermal field through an arbitrary finite tail. -/
theorem operator_comp_orderedProduct_eq_operatorPeelSum
    (C : FreeThermalField Mode) (fields : List (FreeThermalField Mode)) :
    (C.operator).comp (orderedProduct fields) =
      C.operatorPeelSum fields +
        (orderedProduct fields).comp C.operator := by
  have h := ScalarExchange.mul_prod_eq_peelSum
    operator (FieldLabel.exchangeValue .boson C) (1 : ℂ)
    C.operator fields (fun D _ => by
      simpa only [Statistics.zetaInt_boson, Int.cast_one] using!
        sub_eq_iff_eq_add.mp
          (ExchangeAlgebra.qCommutator_ladderOperator .boson (Occupation Mode) C D))
  simpa [orderedProduct, operatorPeelSum,
    Module.End.mul_eq_comp] using h

end FreeThermalField

end
end Bosonic
end SecondQuantization
