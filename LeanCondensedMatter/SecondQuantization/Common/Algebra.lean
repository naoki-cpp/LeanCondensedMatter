import LeanCondensedMatter.SecondQuantization.Common.Algebra.Statistics
import LeanCondensedMatter.SecondQuantization.Common.Algebra.OccupationBasis
import LeanCondensedMatter.SecondQuantization.Common.Algebra.AlgebraicFock
import LeanCondensedMatter.SecondQuantization.Common.Algebra.LadderLabel
import LeanCondensedMatter.SecondQuantization.Common.Algebra.ExchangeAlgebra
import LeanCondensedMatter.SecondQuantization.Common.Algebra.LadderExchange

set_option linter.style.header false

/-!
# Statistics-independent second-quantization algebra

Particle statistics, occupation-basis interfaces, ladder labels, algebraic Fock spaces, and
the common CAR/CCR exchange-algebra interface.

Mode labels are represented by an arbitrary type. The common algebra imposes no project-wide
finiteness or decidable-equality requirement on that type; such assumptions belong only on the
operations that need them.
-/
