import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.DeriveFintype
import LeanCondensedMatter.SecondQuantization.Common.Algebra.FieldLabel

set_option linter.style.header false

/-!
# Number-conserving two-body vertex labels

The four mode labels and their local field order specify the physical two-body
specialization of the general field-product constructors.
-/

namespace SecondQuantization
namespace Common

noncomputable section

variable {Mode Config : Type*}

/-- The four mode labels of a number-conserving quartic interaction vertex. -/
structure QuarticVertexLabel (Mode : Type*) where
  /-- The first creation mode. -/
  create₁ : Mode
  /-- The second creation mode. -/
  create₂ : Mode
  /-- The first annihilation mode. -/
  annihilate₁ : Mode
  /-- The second annihilation mode. -/
  annihilate₂ : Mode
  deriving DecidableEq, Fintype

/-- The four semantic local legs of a quartic vertex, in fixed operator-composition order. -/
abbrev quarticLocalLeg (q : QuarticVertexLabel Mode) : Fin 4 → FieldLabel Mode :=
  ![.creation q.create₁, .creation q.create₂, .annihilation q.annihilate₂, .annihilation q.annihilate₁]

/-- Explicit four-ladder composition, for coordinate calculations on a quartic vertex. -/
theorem quarticVertexOperator_eq_comp
    (create annihilate : Mode → AlgebraicFock Config →ₗ[ℂ] AlgebraicFock Config)
    (q : QuarticVertexLabel Mode) :
    fieldVertexOperator create annihilate quarticLocalLeg q =
      (create q.create₁).comp
        ((create q.create₂).comp ((annihilate q.annihilate₂).comp (annihilate q.annihilate₁))) := by
  simp [fieldVertexOperator, orderedOperatorProduct, List.ofFn_succ, Module.End.mul_eq_comp, Module.End.one_eq_id]

end
end Common
end SecondQuantization
