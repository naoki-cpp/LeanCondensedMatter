import LeanCondensedMatter.Math.Combinatorics.FiniteIndex
import LeanCondensedMatter.Math.Combinatorics.FiniteSetDecomposition
import LeanCondensedMatter.Math.Combinatorics.FiniteSumModEq
import LeanCondensedMatter.Math.Combinatorics.FintypeProduct
import LeanCondensedMatter.Math.Combinatorics.OrbitRepresentatives
import LeanCondensedMatter.Math.Combinatorics.Order.LegOrder
import LeanCondensedMatter.Math.Combinatorics.Order.ListFlatMap
import LeanCondensedMatter.Math.Combinatorics.Order.StableEvents
import LeanCondensedMatter.Math.Combinatorics.Order.StableEventProduct
import LeanCondensedMatter.Math.Combinatorics.StirlingPolynomial
import LeanCondensedMatter.Math.Combinatorics.Shuffle
import LeanCondensedMatter.Math.Combinatorics.IncidenceAlgebra.Mobius
import LeanCondensedMatter.Math.Combinatorics.SetPartition
import LeanCondensedMatter.Math.Combinatorics.Cumulant
import LeanCondensedMatter.Math.Combinatorics.PerfectPairing

set_option linter.style.header false

/-!
# Combinatorics

Finite-index operations, finite-set decompositions, stable event ordering, shuffles and their signs, incidence algebra, set partitions, cumulants,
and perfect pairings. Exchange-weighted permutation theory is exposed separately by `Combinatorics.Permutation` to keep the core umbrella independent of weighted permutation sums and trace-log identities.
-/
