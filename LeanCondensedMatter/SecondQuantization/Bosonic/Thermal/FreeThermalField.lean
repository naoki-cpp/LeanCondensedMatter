import LeanCondensedMatter.SecondQuantization.Bosonic.Algebra.CreationAnnihilation
import LeanCondensedMatter.SecondQuantization.Common.Algebra.FieldLabel
import Mathlib.Algebra.Module.LinearMap.End
import Mathlib.Analysis.Complex.Exponential

set_option linter.style.header false
set_option linter.unusedFintypeInType false

/-!
# Free-boson thermal field data

Free thermal field labels, their ordered algebraic-Fock products, and the normalized free pair
kernel. The kernel's equality to Gibbs two-field expectations is proved in
`Thermal/BlochDeDominicis/ConcretePairKernel`. These data are independent of the pairing-recursion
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
def operator : FreeThermalField Mode → (FockSpace Mode →ₗ[ℂ] FockSpace Mode)
  | .annihilation i => Bosonic.annihilate i
  | .creation i => Bosonic.create i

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

variable {Mode : Type*} [Fintype Mode] [DecidableEq Mode]

/-- The canonical normalized free-boson pair kernel.

The `annihilate/create` entry is the two-point value proved in `ConcreteMixedTwoPoint`. The reverse
entry is its KMS-rotated Bose occupation value.  Equal-type entries vanish. -/
def freeThermalPairValue (ε : Mode → ℝ) (β : ℝ) :
    FreeThermalField Mode → FreeThermalField Mode → ℂ
  | .annihilation i, .creation j =>
      if i = j then (1 - Complex.exp ((-(ε i) * β : ℝ) : ℂ))⁻¹ else 0
  | .creation i, .annihilation j =>
      if i = j then Complex.exp ((-(ε j) * β : ℝ) : ℂ) *
        (1 - Complex.exp ((-(ε j) * β : ℝ) : ℂ))⁻¹ else 0
  | .annihilation _, .annihilation _ => 0
  | .creation _, .creation _ => 0

end
end Bosonic
end SecondQuantization
