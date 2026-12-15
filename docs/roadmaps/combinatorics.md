# Combinatorics (Track B)

Track B contains physics-independent finite combinatorics used by the thermal and diagrammatic layers.

## Partition-lattice Möbius theory

Status: `proved`.

The set-partition infrastructure is split by responsibility:

- `Math/Combinatorics/SetPartition/Refinement.lean` and
  `Math/Combinatorics/SetPartition/Coarsening.lean` provide the order-theoretic decomposition of
  refinement and coarsening intervals;
- `Math/Combinatorics/SetPartition/Mobius.lean` proves Möbius invariance/factorization results for those
  intervals;
- `Math/Combinatorics/SetPartition/MobiusFormula.lean` proves the explicit partition-lattice formula

```text
μ(⊥, ⊤) = (-1)^(n-1) (n-1)!
```

for a nonempty `n`-element set, together with the top-interval and blockwise interval formulas.

General incidence-algebra support such as invariance under order isomorphism, down-set/up-set
compatibility, and finite dependent-product factorization lives in
`Math/Combinatorics/IncidenceAlgebra/Mobius.lean`.

The explicit factorial formula is proved entirely within finite combinatorics. The proof combines
the finite cumulant-inversion API with the distinguished-block decomposition of set partitions, so
the set-partition layer does not depend on `RingTheory.PowerSeries.Cumulant`.

## Moment--cumulant inversion

Status: `proved`.

`Math/Combinatorics/Cumulant/Moment.lean` defines the finite-set moment transform over a commutative
semiring:

```text
momentFromCumulant κ S
  = ∑ π : Finpartition S, ∏ B ∈ π.parts, κ B.
```

`Math/Combinatorics/SetPartition/WeightedSum.lean` defines the common
`Finpartition.weightedPartitionSum` and its triangular inverse. It sums block products with arbitrary
partition coefficients. The ordinary forward transform uses unit coefficients; the Möbius formula for
nonempty cumulants uses Möbius coefficients. The empty cumulant remains zero.

`Math/Combinatorics/Cumulant/Inversion.lean` defines the Möbius-inverse cumulant transform over a
commutative ring:

```text
cumulantFromMoment m S
  = ∑ π : Finpartition S, μ(π, ⊤) ∏ B ∈ π.parts, m B.  (S ≠ ∅)
cumulantFromMoment m ∅ = 0.
```

The two constructions are mutual inverses on nonempty sets. The empty moment is always one,
and the empty cumulant is zero. The bundled equivalence between these two domains in
`Math/Combinatorics/Cumulant/Inversion.lean` removes the pointwise nonemptiness condition;
the zero convention agrees with normalized formal logarithms and the weighted cumulant inverse.
Triangular uniqueness on a nonempty support requires additive cancellation and cancellable top
coefficients on its nonempty subsets. They need not be units (e.g. a constant 2 over the naturals).
The existing recursive inverse over a commutative ring requires top coefficients equal to one on nonempty supports, not merely invertible coefficients; reconstruction at empty support returns its partition coefficient. With all partition
weights equal to one, `weightedCumulantFromMoment_one`
identifies it with the ordinary Möbius formula on every finite support.

The proof uses the refinement-product decomposition to factor partition products and applies Möbius
inversion on the partition lattice.

## Cumulants and independence

Status: `proved`.

`Math/Combinatorics/Cumulant/Independence.lean` contains the reusable finite combinatorial independence
theorems. For a fixed partition σ, moment products are invariant under π ↦ π ⊓ σ exactly
when cumulant products vanish outside the refinements of σ (Zwiernik, *L-cumulants,
L-cumulant embeddings and algebraic statistics*, Theorem 24 (i) ↔ (iii), specialized to
the full partition lattice). The proof uses Mathlib’s `IncidenceAlgebra.moebius_inversion_bot`.
Applying this to the two nonempty intersections of a support with independent regions gives
vanishing of mixed cumulants, including the cumulant of their nontrivial union.

Physics-specific notions of state or operator independence belong downstream.

## Connected decompositions

Status: `proved`.

`Math/Combinatorics/Cumulant/ConnectedDecomposition.lean` and
`Math/Combinatorics/Cumulant/Inversion.lean` package multiplicative
connected-component decompositions and identify their connected contributions with finite-set
cumulants. These are the combinatorial APIs consumed by linked-cluster developments.

## Formal-log bridge

Status: `proved`.

The formal-power-series bridge is owned by `Math/RingTheory/PowerSeries/Cumulant.lean`, not by the finite
combinatorics layer. It connects factorial-normalized coefficients of a formal logarithm with the
finite-set cumulant API and provides the connected-contribution theorem used downstream by the
linked-cluster development.

Generic power-series logarithm algebra remains in `Math/RingTheory/PowerSeries`; finite partitions,
cumulants, and connected decompositions remain in `Combinatorics`.

## Fixed-width blocks and Stirling enumeration

Mathlib supplies `finProdFinEquiv` for the underlying finite-index bijection. The
project's `FiniteIndex/Block.lean` keeps its equality-cast-aware coordinate reconstruction,
lexicographic order characterization `blockEquiv_lt_iff`, and the order-preserving
`blockMap` interface: these are not supplied by the underlying equivalence alone.
The internal arithmetic lemmas stay private; downstream pairing and diagrammatic code
uses the public coordinate/order facts.

Mathlib's `Nat.stirlingSecond` and `Nat.stirlingSecond_succ_succ` supply the
number and its recurrence, but do not directly count the subtype of `Finpartition s`
with exactly `k` blocks. `SetPartition/Stirling.lean` proves
`Finpartition.card_partitions_with_card_parts_eq_stirlingSecond` using distinguished-block decomposition.
The binomial-convolution and reflected-index identities remain private proof lemmas.
The counting interpretation agrees with [NIST DLMF §26.8(i)](https://dlmf.nist.gov/26.8.i).
`Finpartition.card_coarsenings_with_card_parts_eq_stirlingSecond` is a separate transport of
this count through `coarseningsOrderIsoBlockPartitions`; neither public counting theorem
is only a wrapper around Mathlib's recurrence.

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

- finite-set off-diagonal sum congruences modulo `n` belong in
  `Math/Combinatorics/FiniteSumModEq.lean`; pairing-crossing proofs consume that general result without
  owning it;
- set partitions, pairings, cumulants, Möbius inversion, shuffle/reindexing, generic finite product
  identities, and fixed-width finite-index block coordinates/order facts belong in `Combinatorics`;
- `Math/Combinatorics/FiniteSetDecomposition.lean` owns reusable finite-set decompositions:
  owner fibers, a finite subset and its relative complement, or the two images of a sum equivalence.
  These primitives are independent of the partition lattice and are imported directly by
  shuffle, pairing, and diagrammatic consumers;
- `Math/Combinatorics/Order/Finite.lean` owns increasing enumeration and canonical finite-slot
  standardization and finite-sum rank transport independently of shuffles;
- imaginary-time event precedence uses Mathlib's `OrderDual` and `Prod.Lex` in the
  external-insertion imaginary-time module; no separate combinatorics wrapper is needed;
- `Math/Combinatorics/Shuffle/` owns order-preserving binary and finite-family shuffles, their signs,
  inversion counts, recursive decompositions, and finite-partition order adapters;
- Mathlib provides `SimpleGraph.reachableSetoid`, connected components, and
  `Finpartition.ofSetoid` / `Finpartition.ofSetSetoid`, but no graph-component `Finpartition`
  facade was found. The finite and ambient-finset graph component API therefore lives in
  `Math/Combinatorics/SetPartition/GraphComponents.lean`; diagrammatic layers keep only semantic
  component definitions and consume these generic graph lemmas directly;
- Mathlib supplies `finProdFinEquiv : Fin n × Fin k ≃ Fin (n * k)` and finite-product sum
  reindexing; the cast-aware fixed-width coordinate/order facts used by the project live in
  `Math/Combinatorics/FiniteIndex/Block.lean`, while generic counting through an equivalence with a
  finite product lives in `Math/Combinatorics/FintypeProduct.lean`;
- duplicate-free flattened-list block order belongs in
  `Math/Combinatorics/Order/ListFlatMap.lean`, independently of its imaginary-time consumer;
- signs of fiberwise permutations on dependent sums belong in
  `Math/Combinatorics/Permutation/SigmaPermutationSign.lean`, under `Equiv.Perm`, independently of the
  diagrammatic relative-shuffle consumer;
- generic formal power-series algebra and the formal-log/cumulant bridge live in
  `Math/RingTheory/PowerSeries`; pure set-partition theorems should not acquire new power-series
  dependencies;
- statistics-independent constructions that require Fock/thermal/diagram semantics belong in
  `SecondQuantization.Common`;
- fermionic or bosonic sign/amplitude specializations stay downstream.

## Open work

- Add new combinatorial infrastructure only when a downstream theorem exposes a reusable
  statistics-independent statement.
- Higher-point/source-insertion linked-cluster developments should reuse the existing partition,
  cumulant, pairing, shuffle, and finite-index APIs rather than create parallel specialized copies.
