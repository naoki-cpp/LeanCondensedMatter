# Finite combinatorics context

## Slot orderings

**Ambient slot shuffle**:
An interleaving of two finite ordered families of positions that preserves the order within each
family. It is uniquely determined by the set of positions occupied by the left family.
_Avoid_: arbitrary permutation, recursive presentation

**Fiber-local order**:
The elements of one fiber listed in the order of their positions in a global finite order.
Empty fibers retain their unique empty order.
_Avoid_: arbitrary fiber enumeration

## Pairings and crossings

**Half-edge (flag) and edge**:
An incidence map attaches each half-edge to a vertex. A pair of partner half-edges is one
edge, as in [Kaufmann and Ward, §A.1.1](https://arxiv.org/pdf/1312.1269#page=116). A perfect
pairing has no fixed-point tails. Its underlying simple vertex graph forgets loops and
parallel-edge multiplicity; the paired flags keep both. A finite ordering position names
a flag in an enumeration, not the flag itself.
_Avoid_: a single half-edge as a contraction line; adjacency as a count of contractions

**Perfect pairing**:
A fixed-point-free involutive permutation (`PairingOn α`), with no finiteness or order
required by the bundle itself. `Pairing n` is its specialization to `Fin (2 * n)`.
_Avoid_: an inherently ordered or finite matching structure

**Normalized pair**:
On a finite linear order, the representative `(a, b)` with `a < b` of a partner orbit.
The set of normalized pairs enumerates each orbit once.
_Avoid_: an extra independent choice of pair orientation

**Geometric crossing count**:
The number of interleaving pairs of distinct normalized pairs. The oriented test
`OrientedCrosses (a,b) (c,d)` means `a < c < b < d`; counting this test over ordered pairs of
normalized pairs counts each geometric crossing once. The symmetric relation `Crosses p q`
means either orientation holds. See Chen et al., *Crossings and Nestings of Matchings and
Partitions* ([arXiv:math/0501230](https://arxiv.org/abs/math/0501230)). The count depends on the ambient
linear order, whereas the underlying pairing does not.
_Avoid_: a permutation-invariant property under arbitrary endpoint relabeling

Implementation: [`PerfectPairing.Core`](../../../LeanCondensedMatter/Math/Combinatorics/PerfectPairing/Core.lean)
and [`PerfectPairing.Crossing`](../../../LeanCondensedMatter/Math/Combinatorics/PerfectPairing/Crossing.lean).
