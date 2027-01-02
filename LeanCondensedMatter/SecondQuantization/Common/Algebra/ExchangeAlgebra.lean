import Mathlib.Tactic.Abel
import LeanCondensedMatter.Math.Algebra.QCommutator
import LeanCondensedMatter.SecondQuantization.Common.Algebra.Statistics

set_option linter.style.header false

/-!
# Exchange-algebra interface

`ExchangeAlgebra` packages the all-index CAR/CCR relations through the statistics-selected
`ScalarExchange.qCommutator`. Concrete fermionic and bosonic instances remain in their own layers.
-/

namespace SecondQuantization
namespace Common

/-- Creation/annihilation operators satisfying the exchange statistics `s`. -/
structure ExchangeAlgebra (s : Statistics) (Mode A : Type*) [DecidableEq Mode]
    [Ring A] [Algebra ℂ A] where
  /-- Annihilation operator for a mode. -/
  annihilate : Mode → A
  /-- Creation operator for a mode. -/
  create : Mode → A
  /-- `a_i a_j† - ζ a_j† a_i = δᵢⱼ`. -/
  annihilate_create :
    ∀ i j, ScalarExchange.qCommutator (s.zetaInt : ℂ) (annihilate i) (create j) = if i = j then 1 else 0
  /-- `a_i a_j - ζ a_j a_i = 0`. -/
  annihilate_annihilate :
    ∀ i j, ScalarExchange.qCommutator (s.zetaInt : ℂ) (annihilate i) (annihilate j) = 0
  /-- `a_i† a_j† - ζ a_j† a_i† = 0`. -/
  create_create :
    ∀ i j, ScalarExchange.qCommutator (s.zetaInt : ℂ) (create i) (create j) = 0

namespace ExchangeAlgebra

variable {s : Statistics} {Mode A : Type*} [DecidableEq Mode] [Ring A] [Algebra ℂ A]
  (a : ExchangeAlgebra s Mode A)

open ScalarExchange

/-- Both CAR and CCR give the same commutator with the mode number operator. -/
theorem number_create (i j : Mode) :
    a.create i * a.annihilate i * a.create j - a.create j * (a.create i * a.annihilate i) =
      if i = j then a.create j else 0 := by
  calc
    _ = a.create i * qCommutator (s.zetaInt : ℂ) (a.annihilate i) (a.create j) -
        qCommutator (s.zetaInt : ℂ) (a.create j) (a.create i) * a.annihilate i := by
      simp only [qCommutator_eq, mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc, mul_assoc]
      abel
    _ = _ := by
      rw [a.annihilate_create, a.create_create]
      by_cases h : i = j <;> simp [h]

/-- Commuting an annihilator through a number-conserving bilinear contracts
the creation index for either exchange statistic. -/
theorem annihilate_bilinear (i j k : Mode) :
    a.annihilate i * (a.create j * a.annihilate k) - a.create j * a.annihilate k * a.annihilate i =
      if i = j then a.annihilate k else 0 := by
  calc
    _ = qCommutator (s.zetaInt : ℂ) (a.annihilate i) (a.create j) * a.annihilate k -
        a.create j * qCommutator (s.zetaInt : ℂ) (a.annihilate k) (a.annihilate i) := by
      simp only [qCommutator_eq, mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc, mul_assoc]
      abel
    _ = _ := by rw [a.annihilate_create, a.annihilate_annihilate]; simp [ite_mul]

/-- Annihilation lowers precisely the occupation of its own mode. -/
theorem number_annihilate (i j : Mode) :
    a.create i * a.annihilate i * a.annihilate j -
      a.annihilate j * (a.create i * a.annihilate i) =
      if i = j then -a.annihilate j else 0 := by
  rw [← neg_sub, a.annihilate_bilinear]
  by_cases h : i = j
  · simp [h]
  · simp [h, Ne.symm h]

end ExchangeAlgebra

end Common
end SecondQuantization
