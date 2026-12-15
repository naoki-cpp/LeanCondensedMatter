# Combinatorics (Track B)

Finite partitions, pairings and order-preserving reindexing support the thermal and
diagrammatic layers without postulating a quantum state.

## Partition-lattice Möbius theory

For `π ≤ σ`, [refinements of σ](../../LeanCondensedMatter/Math/Combinatorics/SetPartition/Refinement.lean)
factor over its blocks. [Incidence-algebra transport and products](../../LeanCondensedMatter/Math/Combinatorics/IncidenceAlgebra/Mobius.lean)
give [`Finpartition.mu_eq_prod_restrict`](../../LeanCondensedMatter/Math/Combinatorics/SetPartition/Mobius.lean)
over a commutative ring. In contrast, [coarsenings of π](../../LeanCondensedMatter/Math/Combinatorics/SetPartition/Coarsening.lean)
partition its block set, giving `mu_to_top_eq_mu_bot_top_parts`.

For a nonempty `n`-element set, [`Finpartition.mu_bot_top_eq_factorial`](../../LeanCondensedMatter/Math/Combinatorics/SetPartition/MobiusFormula.lean)
proves `μ(⊥, ⊤) = (-1)^(n-1) (n-1)!` over ℤ. The proof groups coarsenings
by block count and takes the linear coefficient of the
[Stirling expansion in falling factorials](../../LeanCondensedMatter/Math/Combinatorics/StirlingPolynomial.lean).
It uses `IncidenceAlgebra.moebius_inversion_top`, not cumulant inversion.
`mu_bot_top_eq_factorial_ite` gives one on empty support; `mu_to_top_eq_factorial`
uses the block count, and `mu_eq_prod_factorial` gives the product for `π ≤ σ`.

## Moment--cumulant inversion

Over a commutative semiring, [`Finpartition.momentFromCumulant`](../../LeanCondensedMatter/Math/Combinatorics/Cumulant/Moment.lean)
sums block products. Over a commutative ring,
[`Finpartition.cumulantFromMoment`](../../LeanCondensedMatter/Math/Combinatorics/Cumulant/Inversion.lean)
inverts this transform on nonempty supports:

```text
m(S) = ∑ π : Finpartition S, ∏ B ∈ π.parts, κ(B)
κ(S) = ∑ π : Finpartition S, μ(π, ⊤) ∏ B ∈ π.parts, m(B)   (S ≠ ∅).
```

Neither sum reads an empty block. `Finpartition.momentCumulantEquiv` extends the
equivalence to all supports by requiring `κ(∅) = 0` and `m(∅) = 1`.

[`Finpartition.weightedPartitionSum`](../../LeanCondensedMatter/Math/Combinatorics/SetPartition/WeightedSum.lean)
assigns each partition a coefficient `w S π`. Two hypotheses serve different purposes:

- **Uniqueness.** `eq_on_nonempty_of_weightedPartitionSum_eq` needs additive
  cancellation and left-cancellable top coefficients on every nonempty subset
  of the support. They need not be units (e.g. 2 over ℕ).
- **Reconstruction.** Over a commutative ring,
  `weightedPartitionSum_weightedCumulantFromMoment` assumes `w S ⊤ = 1` for
  nonempty `S`, not just invertibility. At `∅` the result is `w ∅ ⊤` regardless
  of the input moment. For constant weight one, `weightedCumulantFromMoment_one`
  identifies the recursive inverse with ordinary Möbius inversion.

## Cumulants and independence

Over a commutative ring, [`partitionProduct_inf_eq_iff_cumulant_support`](../../LeanCondensedMatter/Math/Combinatorics/Cumulant/Independence.lean)
equates invariance of moment products under `π ↦ π ⊓ σ` with vanishing of cumulant
products for `π ≰ σ`. Compare [Zwiernik, Theorem 5.2 (i) ↔ (iii)](https://arxiv.org/pdf/1011.1722#page=17):
Lean uses the full partition lattice and allows `σ = ⊤`.

`Finpartition.IsIndependentAcross` needs only a commutative monoid: disjoint regions,
`m(∅) = 1` and factorization on every subset of their union. Given this input over a
commutative ring, `cumulantFromMoment_eq_zero_of_straddles` gives zero for any
cumulant supported in the union and meeting both regions.

## Connected decompositions

[`ConnectedDecomposition.sum_objectWeight_eq_weightedPartitionSum`](../../LeanCondensedMatter/Math/Combinatorics/Cumulant/ConnectedDecomposition.lean)
uses weight factorization on the specified support and allows arbitrary partition
coefficients. Multiplicative component weights give the ordinary forward moment
formula over a commutative semiring; identifying the connected contribution by
cumulant inversion requires a commutative ring.

## Formal-log bridge

For a unit-constant series `Z` over a commutative ℚ-algebra,
[`Combinatorics.egfCoeff_logOf_eq_cumulantFromMoment`](../../LeanCondensedMatter/Math/RingTheory/PowerSeries/Cumulant.lean)
identifies `n! [Xⁿ] log Z` on a support of size `n` with the cumulant of
moments `m(S) = |S|! [X^|S|] Z`.
The [linked-cluster roadmap](linked-cluster-theorem.md#statistics-independent-moment-boundary)
records the additional moment hypothesis for diagram weights.

## Fixed-width blocks and Stirling enumeration

Mathlib's `finProdFinEquiv` supplies the fixed-width bijection.
[FiniteIndex/Block](../../LeanCondensedMatter/Math/Combinatorics/FiniteIndex/Block.lean)
tracks casts and lexicographic order with `blockEquiv_lt_iff`.
`blockMap_strictMono` assumes a strictly increasing block map.
For variable widths, `dependentBlockOrderIso` permits empty blocks and
`prod_ofFn_dependentBlockOrderIso` preserves product order in any monoid.

[`Finpartition.card_partitions_with_card_parts_eq_stirlingSecond`](../../LeanCondensedMatter/Math/Combinatorics/SetPartition/Stirling.lean)
counts partitions into `k` blocks via distinguished-block decomposition and
Mathlib's `Nat.stirlingSecond` recurrence ([NIST DLMF §26.8(i)](https://dlmf.nist.gov/26.8.i)).
`card_coarsenings_with_card_parts_eq_stirlingSecond` counts coarsenings of
`π` by applying the same formula to `π.parts`, not to the original support.

## Ordered-simplex shuffle identities

The [binary](../../LeanCondensedMatter/Math/Analysis/OrderedSimplex/BinarySlotShuffle.lean)
and [finite-family](../../LeanCondensedMatter/Math/Analysis/OrderedSimplex/FamilyShuffle.lean)
shuffle identities (R054) hold for real `β`. For `β < 0`,
[`orderedSimplexIntegral`](../../LeanCondensedMatter/Math/Analysis/OrderedSimplex/Integral.lean)
uses oriented intervals: integrating one over one slot gives `β`, not zero.

`FamilySlotShuffleTo.sum_integral_eq_mul_prod` assumes **pointwise** factorization:
each order-preserving shuffle gives the same scalar times the product of measurable,
locally bounded complex factors on their assigned slots. Summing the integrals
gives that scalar times the product of local integrals. The slot counts must
add up; zero-size blocks are allowed. Fixed-size owner and family-order forms
reindex this identity. Fermionic signs and [noncommuting extensions](unifying-structures.md#4-ordered-simplex-shuffle-extensions)
require separate arguments.

## Ownership boundary

In `Math/Combinatorics/`, `FiniteSetDecomposition` handles fibers and complements,
`FintypeProduct` counting and cancellation, and `Order/` increasing enumerations.
`Shuffle/` owns shuffle signs and partition order, `Permutation/SigmaPermutationSign`
fiberwise signs and `FiniteSumModEq` the modular sums for pairing crossings.
`SetPartition/GraphComponents` builds component partitions from Mathlib's
`SimpleGraph.reachableSetoid` and `Finpartition.ofSetoid`.

Keep power series in `Math/RingTheory/PowerSeries`, shared imaginary-time order
and diagram semantics in `SecondQuantization.Common`, and statistics-specific
amplitudes downstream.
