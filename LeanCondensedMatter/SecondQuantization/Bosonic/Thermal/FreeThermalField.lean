import LeanCondensedMatter.SecondQuantization.Bosonic.Algebra.CreationAnnihilation
import LeanCondensedMatter.SecondQuantization.Common.Thermal.Occupation
import Mathlib.Algebra.Module.LinearMap.End
import Mathlib.Analysis.Complex.Exponential

set_option linter.style.header false
set_option linter.unusedFintypeInType false

/-!
# Free-boson thermal field data

Free thermal field labels and their ordered algebraic-Fock products. The shared normalized free
pair kernel is identified with the KMS ratio times the CCR coefficient in
`Thermal/BlochDeDominicis/FreeFirstPair`. These data are independent of the pairing-recursion
construction and its convergence-aware Gibbs functional.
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

end FreeThermalField

end
end Bosonic
end SecondQuantization
