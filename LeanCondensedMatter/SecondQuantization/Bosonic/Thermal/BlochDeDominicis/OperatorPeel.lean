import LeanCondensedMatter.Math.Algebra.QCommutator
import LeanCondensedMatter.SecondQuantization.Bosonic.Algebra.CCR
import LeanCondensedMatter.SecondQuantization.Bosonic.Thermal.FreeThermalField
import LeanCondensedMatter.SecondQuantization.Common.Algebra.FieldLabel

set_option linter.style.header false

/-!
# Bosonic free-thermal operator peel

Instantiates the generic scalar-exchange peel identity for free bosonic creation/annihilation
fields.
-/

namespace SecondQuantization
namespace Bosonic

open Common

noncomputable section

variable {Mode : Type*} [DecidableEq Mode]

/-- Concrete free bosonic fields satisfy the scalar relation used by the generic exchange peel. -/
theorem FreeThermalField.operator_comp_operator_eq_exchangeValue
    (C D : FreeThermalField Mode) :
    (C.operator).comp D.operator =
      FieldLabel.exchangeValue .boson C D • (LinearMap.id : FockSpace Mode →ₗ[ℂ] FockSpace Mode) +
        (D.operator).comp C.operator := by
  rw [← sub_eq_iff_eq_add, ← one_smul ℂ (D.operator.comp C.operator)]
  change ScalarExchange.qCommutator (1 : ℂ) C.operator D.operator = _
  cases C <;> cases D <;>
    simp [FreeThermalField.operator, FieldLabel.exchangeValue, comm_annihilate_annihilate,
      comm_annihilate_create, comm_create_annihilate, comm_create_create]

/-- Bare bosonic CCR peel sum, before Gibbs/KMS rotation. -/
noncomputable def FreeThermalField.operatorPeelSum (C : FreeThermalField Mode)
    (fields : List (FreeThermalField Mode)) : FockSpace Mode →ₗ[ℂ] FockSpace Mode :=
  ScalarExchange.peelSum FreeThermalField.operator
    (FieldLabel.exchangeValue .boson C) 1 fields

/-- Repeated CCR exchange of the first free thermal field through an arbitrary finite tail. -/
theorem FreeThermalField.operator_comp_orderedProduct_eq_operatorPeelSum
    (C : FreeThermalField Mode) (fields : List (FreeThermalField Mode)) :
    (C.operator).comp (FreeThermalField.orderedProduct fields) =
      C.operatorPeelSum fields +
        (FreeThermalField.orderedProduct fields).comp C.operator := by
  have h := ScalarExchange.mul_prod_eq_peelSum
    FreeThermalField.operator (FieldLabel.exchangeValue .boson C) (1 : ℂ)
    C.operator fields (fun D _ => by
      simpa [Module.End.mul_eq_comp, Module.End.one_eq_id] using
        FreeThermalField.operator_comp_operator_eq_exchangeValue C D)
  simpa [FreeThermalField.orderedProduct, FreeThermalField.operatorPeelSum,
    Module.End.mul_eq_comp] using h

end
end Bosonic
end SecondQuantization
