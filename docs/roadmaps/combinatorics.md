# Combinatorics (Track B)

Finite partitions, pairings and order-preserving reindexing support the thermal and
diagrammatic layers without postulating a quantum state.

## Partition-lattice Möbius theory

Write `π ≤ σ` when each block of `π` lies in a block of `σ`.
The [refinements of σ](../../LeanCondensedMatter/Math/Combinatorics/SetPartition/Refinement.lean)
factor over its blocks. [Incidence-algebra transport and products](../../LeanCondensedMatter/Math/Combinatorics/IncidenceAlgebra/Mobius.lean)
give [`Finpartition.mu_eq_prod_restrict`](../../LeanCondensedMatter/Math/Combinatorics/SetPartition/MobiusFormula.lean)
over a commutative ring. In contrast, [coarsenings of π](../../LeanCondensedMatter/Math/Combinatorics/SetPartition/Coarsening.lean)
partition its block set, giving `mu_to_top_eq_mu_bot_top_parts`.

## Explicit Möbius coefficients

For `π ≤ σ` in refinement order, count the blocks of `π` inside each block of `σ`.
Each count `k` contributes `(-1)^(k-1) (k-1)!` to the product for `μ(π, σ)` over ℤ.
On empty support the product is one.

For a nonempty `n`-element set, [`Finpartition.mu_bot_top_eq_factorial`](../../LeanCondensedMatter/Math/Combinatorics/SetPartition/MobiusFormula.lean)
proves `μ(⊥, ⊤) = (-1)^(n-1) (n-1)!`. It groups coarsenings
by block count and takes the linear coefficient of the
[Stirling expansion in falling factorials](../../LeanCondensedMatter/Math/Combinatorics/StirlingPolynomial.lean).
`mu_bot_top_eq_factorial_ite` includes the empty case, `mu_to_top_eq_factorial`
uses the block count of `π` and `mu_eq_prod_factorial` treats the general interval.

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

- **Uniqueness.** Over an additively cancellative commutative semiring,
  `eq_on_nonempty_of_weightedPartitionSum_eq` gives `κ(S) = κ′(S)` for nonempty `S`
  if the weighted sums agree on **every nonempty subset** `T ⊆ S`. Each `w T ⊤`
  must be left-cancellable, not necessarily a unit (e.g. 2 over ℕ).
- **Reconstruction.** Over a commutative ring,
  `weightedPartitionSum_weightedCumulantFromMoment` needs `w S ⊤ = 1` only
  at the chosen nonempty support. At `∅` it returns `w ∅ ⊤` regardless of the
  input moment. Inverting at `S` requires the moment identity and `w T ⊤ = 1`
  on each nonempty `T ⊆ S`, but not outside `S`; the inverse is zero at `∅`.
  For constant weight one, `weightedCumulantFromMoment_one` identifies the
  recursive inverse with ordinary Möbius inversion.

For nonempty `S`, if `κ` vanishes on each nonempty proper subset, then
`weightedPartitionSum w κ S = w S ⊤ * κ S` for arbitrary weights.
The value of `κ ∅` plays no role. Multiplying each input on `T` by the product
of element weights over `T` scales both the partition sum and the recursive
cumulant by the same product. This scaling law holds for every top coefficient
because the recursion only sums over proper partitions.

## Cumulants and independence

For disjoint `A, B`, `Finpartition.IsIndependentAcross` means `m(∅) = 1` and
`m(T) = m(T ∩ A) m(T ∩ B)` for every `T ⊆ A ∪ B`. This needs only a commutative monoid.

Over a commutative ring, `cumulantFromMoment_eq_zero_of_straddles` then gives
`κ(T) = 0` whenever such a `T` meets both regions. Checking only the union
would not suffice: take `A = {a,b}`, `B = {c}` and all moments one except
`m({a,c}) = 2` over ℤ. The union factors, but `κ({a,c}) = 1`.

The underlying [`partitionProduct_inf_eq_iff_cumulant_support`](../../LeanCondensedMatter/Math/Combinatorics/Cumulant/Independence.lean)
equates invariance of moment products under `π ↦ π ⊓ σ` with vanishing of cumulant
products for `π ≰ σ`. Compare [Zwiernik, Theorem 5.2 (i) ↔ (iii)](https://arxiv.org/pdf/1011.1722#page=17):
Lean uses the full partition lattice and allows `σ = ⊤`.

## Connected decompositions

[`ConnectedDecomposition.sum_objectWeight_eq_weightedPartitionSum`](../../LeanCondensedMatter/Math/Combinatorics/Cumulant/ConnectedDecomposition.lean)
uses weight factorization on the specified support and allows arbitrary partition
coefficients. Multiplicative component weights give the ordinary forward moment
formula over a commutative semiring; identifying the connected contribution by
cumulant inversion requires a commutative ring.

For a fixed external partition into even blocks, the
[even-block decomposition](../../LeanCondensedMatter/Math/Combinatorics/PerfectPairing/EvenBlockComponents.lean)
first excludes components without an external vertex. Mathlib's `Finset.piAntidiag`
indexes the distributions of the internal vertices among the blocks, including
zero counts. For each distribution, the shuffle records the positions and
`Equiv.piCongrRight` transports the connected diagrams to standard local slots.
The [Dyson factorization](../../LeanCondensedMatter/SecondQuantization/Fermionic/Diagrammatics/LinkedCluster/PartitionFactorization.lean)
uses this product after summing over orders, so its local sums depend only on
the counts. The Koszul sign depends on the external partition.

## Formal-log bridge

For a formal series `Z` over a commutative ℚ-algebra with `Z(0) = 1`, the
classical cumulant of order `n` is `n! [Xⁿ] log Z` for moments `mₙ = n! [Xⁿ] Z`.

[`Combinatorics.egfCoeff_logOf_eq_cumulantFromMoment`](../../LeanCondensedMatter/Math/RingTheory/PowerSeries/Cumulant.lean)
uses [all set partitions](https://arxiv.org/pdf/1408.2977#page=6), not just noncrossing ones. The constant cumulant is zero.
To read the same coefficient as a connected contribution,
`Combinatorics.factorial_mul_coeff_logOf_eq_connectedContribution` assumes
a function `κ` vanishing at `∅` with moment transform `mₙ` for **every** finite
label set of size `n`, at every size. Matching only the target order misses
lower moments: `κ₂ = m₂ − m₁²`. [Diagram applications](linked-cluster-theorem.md#statistics-independent-moment-boundary)
supply the weight factorization separately.

## Fixed-width blocks and Stirling enumeration

Mathlib's `finProdFinEquiv` supplies the fixed-width bijection.
[FiniteIndex/Block](../../LeanCondensedMatter/Math/Combinatorics/FiniteIndex/Block.lean)
tracks casts and lexicographic order with `blockEquiv_lt_iff`.
`blockMap_strictMono` assumes a strictly increasing block map.
For variable widths, `dependentBlockOrderIso` permits empty blocks and
`prod_ofFn_dependentBlockOrderIso` preserves product order in any monoid.
[`FamilySlotShuffleTo.ofBlockOrder`](../../LeanCondensedMatter/Math/Combinatorics/Shuffle/FamilySlotShuffle.lean)
turns a lexicographic enumeration into a shuffle of contiguous blocks. Slots in
distinct blocks compare by block order alone; a general interleaving need not satisfy this.

[`Finpartition.card_partitions_with_card_parts_eq_stirlingSecond`](../../LeanCondensedMatter/Math/Combinatorics/SetPartition/Stirling.lean)
counts partitions into `k` blocks via distinguished-block decomposition and
Mathlib's `Nat.stirlingSecond` recurrence ([NIST DLMF §26.8(i)](https://dlmf.nist.gov/26.8.i)).
`card_coarsenings_with_card_parts_eq_stirlingSecond` counts coarsenings of
`π` by applying the same formula to `π.parts`, not to the original support.

## Ordered-simplex shuffle identities

Multiply scalar integrals by summing over all interleavings that preserve
the order within each factor. Both the [binary](../../LeanCondensedMatter/Math/Analysis/OrderedSimplex/BinarySlotShuffle.lean)
and [finite-family](../../LeanCondensedMatter/Math/Analysis/OrderedSimplex/FamilyShuffle.lean)
identities hold for real `β`.

For `β < 0`,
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
`Shuffle/` owns shuffle signs and partition order, `Order/PermutationSign`
fiberwise signs and `FiniteSumModEq` the modular sums for pairing crossings.
`SetPartition/GraphComponents` uses `Finpartition.fibers` on Mathlib's quotient map
`SimpleGraph.connectedComponentMk`, composed with the marking for external partitions.

Keep power series in `Math/RingTheory/PowerSeries`, shared imaginary-time order
and diagram semantics in `SecondQuantization.Common`, and statistics-specific
amplitudes downstream.

[Grouping marked vertices](../../LeanCondensedMatter/Math/Combinatorics/SetPartition/GroupedGraph.lean)
joins their component partition with the grouping fibers. Mathlib's
`Function.factorsThrough_iff` lets the part map descend through both quotients.
Only the criterion for preconnectedness of the entire image graph requires
every group to be represented and every original component to meet a mark.
