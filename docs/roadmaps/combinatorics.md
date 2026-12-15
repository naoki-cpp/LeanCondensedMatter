# Combinatorics (Track B)

Finite partitions, pairings and order-preserving reindexing support the thermal and
diagrammatic layers without postulating a quantum state.

## Partition-lattice Möbius theory

[Refinements](../../LeanCondensedMatter/Math/Combinatorics/SetPartition/Refinement.lean)
partition each block independently; [coarsenings](../../LeanCondensedMatter/Math/Combinatorics/SetPartition/Coarsening.lean)
partition the set of blocks. These order isomorphisms give
[`Finpartition.mu_eq_prod_restrict`](../../LeanCondensedMatter/Math/Combinatorics/SetPartition/Mobius.lean)
over a commutative ring, using the [incidence-algebra transport and product rules](../../LeanCondensedMatter/Math/Combinatorics/IncidenceAlgebra/Mobius.lean).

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

For a fixed partition `σ`, [`partitionProduct_inf_eq_iff_cumulant_support`](../../LeanCondensedMatter/Math/Combinatorics/Cumulant/Independence.lean)
equates invariance of moment products under `π ↦ π ⊓ σ` with vanishing of cumulant
products for `π ≰ σ`. Compare [Zwiernik, Theorem 5.2 (i) ↔ (iii)](https://arxiv.org/pdf/1011.1722#page=17):
the Lean statement uses the full partition lattice and also allows `σ = ⊤`.

`Finpartition.IsIndependentAcross` requires disjoint regions, `m(∅) = 1` and
factorization on every subset of their union. Over a commutative ring,
`cumulantFromMoment_eq_zero_of_straddles` proves that a cumulant vanishes if its
support lies in the union and meets both regions. Physical independence is a separate input.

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

Status: `proved` at the complex scalar finite-family boundary (R054).

[FamilyShuffle](../../LeanCondensedMatter/Math/Analysis/OrderedSimplex/FamilyShuffle.lean)
proves `FamilySlotShuffleTo.sum_integral_eq_mul_prod`: the sum over
order-preserving finite-family shuffles of a factored global integrand is
the scalar constant times the product of the local ordered-simplex integrals.
The local integrands are complex-valued and measurable locally bounded;
the total slot count agrees with the sum of the local sizes. The same file
provides fixed-size owner and family-order forms. These are general
integration results, not fermionic sign or diagram-amplitude theorems.
The existing slot-shuffle and Mathlib integration infrastructure are the
canonical owners; no additional shuffle-algebra type is needed for this
product identity. Weaker integrability or noncommutative ordered-product
extensions require distinct proofs and a concrete consumer.

## Ownership boundary

Within `Math/Combinatorics/`:

- `FiniteSetDecomposition` handles fibers and complements; `FintypeProduct` gives
  counting and cancellation identities. `Order/Finite` and `Order/ListFlatMap` handle increasing
  enumeration and flattened-list order.
- `Shuffle/` owns binary and family shuffles, signs, inversion counts and partition
  order adapters. `Permutation/SigmaPermutationSign` owns fiberwise signs.
  `FiniteSumModEq` supplies the modular sums used in pairing-crossing proofs.
- `SetPartition/GraphComponents` combines Mathlib's `SimpleGraph.reachableSetoid`
  with `Finpartition.ofSetoid` for component partitions, including ambient finite sets.

Keep power-series algebra in `Math/RingTheory/PowerSeries`. Imaginary-time
precedence and shared Fock or diagram semantics belong in `SecondQuantization.Common`;
statistics-specific amplitudes belong downstream.

## Open work

Add combinatorial infrastructure when a downstream proof exposes a reusable
statement that the partition, pairing, shuffle and indexing APIs do not cover.
