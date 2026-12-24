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

end Common
end SecondQuantization
