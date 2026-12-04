import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.DeriveFintype
import Mathlib.Tactic.FinCases
import LeanCondensedMatter.SecondQuantization.Common.Algebra.FieldLabel

set_option linter.style.header false

/-!
# Number-conserving vertex labels

Ordered creation and annihilation families specify arbitrary number-conserving
monomials. The two-body interaction is the k = 2 specialization.
-/

namespace SecondQuantization
namespace Common

noncomputable section

variable {Mode Config : Type*}

/-- Labels of a number-conserving k-body vertex: k creation and k annihilation modes. -/
structure NumberConservingVertexLabel (Mode : Type*) (k : ℕ) where
  /-- Creation modes, in left-to-right operator order. -/
  creationModes : Fin k → Mode
  /-- Annihilation modes, in right-to-left operator order. -/
  annihilationModes : Fin k → Mode
  deriving DecidableEq, Fintype

/-- The normal-ordered fields of a number-conserving vertex, with annihilation modes
in reverse order so that the first annihilation acts first. -/
def NumberConservingVertexLabel.localLeg {k : ℕ} (q : NumberConservingVertexLabel Mode k) :
    Fin (k + k) → FieldLabel Mode :=
  Fin.addCases (fun i => .creation (q.creationModes i))
    (fun i => .annihilation (q.annihilationModes i.rev))

/-- A two-body interaction vertex is the k = 2 specialization. -/
abbrev QuarticVertexLabel (Mode : Type*) := NumberConservingVertexLabel Mode 2

/-- The four semantic local legs of a two-body vertex. -/
abbrev quarticLocalLeg (q : QuarticVertexLabel Mode) : Fin 4 → FieldLabel Mode :=
  q.localLeg

@[simp]
theorem NumberConservingVertexLabel.localLeg_two (q : QuarticVertexLabel Mode) :
    q.localLeg = ![.creation (q.creationModes 0), .creation (q.creationModes 1),
      .annihilation (q.annihilationModes 1), .annihilation (q.annihilationModes 0)] := by
  funext l
  fin_cases l <;> rfl

/-- Explicit four-ladder composition, for coordinate calculations on a quartic vertex. -/
theorem quarticVertexOperator_eq_comp
    (create annihilate : Mode → AlgebraicFock Config →ₗ[ℂ] AlgebraicFock Config)
    (q : QuarticVertexLabel Mode) :
    fieldVertexOperator create annihilate quarticLocalLeg q =
      (create (q.creationModes 0)).comp
        ((create (q.creationModes 1)).comp ((annihilate (q.annihilationModes 1)).comp (annihilate (q.annihilationModes 0)))) := by
  simp [fieldVertexOperator, orderedOperatorProduct, quarticLocalLeg,
    NumberConservingVertexLabel.localLeg_two, List.ofFn_succ, Module.End.mul_eq_comp,
    Module.End.one_eq_id]

end
end Common
end SecondQuantization
