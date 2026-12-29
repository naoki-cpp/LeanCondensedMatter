# Finite-family order decomposition

`Combinatorics.Shuffle.FamilyOrderShuffle` owns the decomposition of a global finite order into local
fiber orders and an order-preserving family shuffle. `familyOrderDecompositionEquiv` uses
`FamilyOrders F size` with an explicit block size and a proof of each fiber cardinality.
For canonical sizes pass `fun i => Fintype.card (F i)` and `fun _ => rfl`.

`FamilySlotShuffleTo.owner` reads the block label at an ambient slot. The equivalence
`FamilySlotShuffleTo.equivOwner` identifies shuffles with assignments having the prescribed
fiber cardinalities, including zero for empty blocks. Its inverse enumerates each owner
fiber in the order inherited from the ambient slots using `Fintype.orderIsoFinOfCardEq`.

`inducedFamilyOrders` extracts the fiber-local orders used by the decomposition equivalence.
`strictMono_inducedFamilyOrders` states that those orders increase in ambient slot number.
`familyOrder_eq_of_strictMono` gives uniqueness. Each fiber inherits the ambient slot order
via `LinearOrder.lift'` and is enumerated by `Fintype.orderIsoFinOfCardEq`.

`Shuffle.FinpartitionOrderShuffle` is the semantic adapter for a finite partition. It keeps
`Finset.card` in the partition-facing `PartOrders` and `PartShuffle` types, so downstream
diagrammatic APIs do not acquire cardinality casts. The adapter uses the sized family API with
`F B := ↥(B : Finset α)` and `Fintype.card ↥B = B.card`.
The first projection of `π.orderDecompositionEquiv order` gives the part-local orders.
The second gives their shuffle. The inverse reconstructs the global order.
For increasing orders, `orderEmbOfFin_shuffleOfIncreasingOrder_slotEquiv` identifies
each shuffled slot with the corresponding element in the increasing enumeration of its part.

The generic family index may contain empty fibers; those fibers remain zero-size blocks in the
shuffle. A `Finpartition` instead indexes nonempty parts. The adapter retains that invariant and
the partition-facing order and shuffle types while sharing the family extraction implementation.


## Family-shuffle structure, inversion counts, and signs

`FamilySlotShuffleTo.ofBlockOrder` reindexes a lexicographic sum using the given block order.
`FiniteIndex.Block` supplies the singleton and uniform block coordinates. The diagram-specific
`orderedLegEquiv` belongs to `PerfectPairing.VertexDiagram`.

`FamilySlotShuffle` owns the order-preserving slot equivalence, finite instances, total-size
transport, empty-family construction, and the relative ambient permutation `ambientRelabel`.
It also owns `ownerFiberEquiv`, `card_ownerFiber` and the finite set `blockSlotSet`.
The block embedding maps the local slots injectively into the ambient slots. Thus
`mem_blockSlotSet` tests ownership and `card_blockSlotSet` recovers the prescribed size,
including zero for an empty block. Matching occupied sets imply equal sizes after reindexing.

`Shuffle.FamilySlotShuffleInversions` owns the inter-block inversion counts, their total relative to an
explicit block order, and modular transport. `Shuffle.FamilySlotShuffleSign` derives relative permutation
signs from those counts, including the binary splitting specialization. Pairing component crossings and external-sector parity use the counts
directly without importing the permutation-sign theorem.

`orderedBlockInversionCount_modEq_of_dvd_card` allows deletion of fibers whose
sizes are multiples of the modulus. If every slot of another block lies entirely before
or after a given fiber, its contribution against that fiber is divisible by the modulus.
The retained slots need only preserve their relative order across distinct blocks.

### Literature conventions

The order-preserving slot maps are the usual shuffles: after numbering the blocks, concatenate
their local ordered slots to obtain the source order, and identify the ambient slots with
the target order. The resulting permutation is increasing on each consecutive source block.
Some word-shuffle conventions use its inverse to read the output word. This does not alter the
permutation sign. See the [definition of a (p,q)-shuffle](https://planetmath.org/pqshuffle)
and Chen, [Iterated Integrals and Exponential Homomorphisms](https://doi.org/10.1112/plms/s3-4.1.502)
(1954), for the iterated-integral setting.

For a relative permutation from enumeration e to enumeration f, the usual inversion number
counts pairs x,y with e(x) < e(y) and f(y) < f(x). The sign is (-1) to this number
(see Stanley, [Some remarks on sign-balanced and maj-balanced posets](https://arxiv.org/abs/math/0211113)).
`Combinatorics.relativeBlockInversionCount` (in `Order/PermutationSign.lean`) splits this inversion number by the
ordered pair of source blocks. In particular, the two opposite block orientations must not
each be interpreted as the entire number of disagreements. Diagonal terms are retained for
arbitrary enumerations and vanish for order-preserving shuffles.

For a single shuffle, `orderedBlockInversionCount` counts precisely the inversions relative
to the concatenated source order. For a pair of shuffles of the same blocks, the relative
sign is the product of their ordinary signs, hence the sum of their inversion exponents
modulo two. Changing the order of the reference blocks changes both exponents consistently.
`orderedBlockInversionCount_add_modEq` computes the parity change for a fixed shuffle by
summing the size products of pairs reversed by the new order, counting each pair once.
Only reversals between two odd blocks contribute. An even number of such reversals cancels.
Exchanging two contiguous blocks of sizes p and q contributes (-1)^(pq), the usual
block-permutation sign. This agrees with the graded Koszul rule for blocks of parity p and q,
but the implemented sign is the ordinary permutation sign on individual slots, not a general
graded Koszul sign with arbitrary degrees.

## Binary ambient slots and outer-slot decomposition

`Combinatorics.Shuffle.SlotShuffle` owns order-preserving interleavings of two slot families, their left
and right position sets, complement enumeration, and uniqueness from the left position set.
`SlotShuffle.equivPowersetCard` constructs its inverse by increasing enumeration of the left set
and its complement.
The left-slot subsets use Mathlib's `Set.powersetCard`; the ambient binomial-cardinality theorem
follows from this direct equivalence and `Set.powersetCard.card`.

The construction reuses Mathlib's `Finset.orderIsoOfFin` and the generic
`Combinatorics.FiniteSetDecomposition` equivalence `subsetSumSdiffEquiv`, which is backed
by `Equiv.Finset.union`. The same module owns owner-fiber decompositions and the finite images and
subtype reindexing induced by an equivalence of a binary sum. These primitives do not depend on
the partition lattice or on shuffles; consumers import the module directly.
`Combinatorics.Order.Finite` owns the increasing enumeration and canonical finite-slot
standardization laws used by the shuffle and diagrammatic layers. No dependent recursion that removes the first slot is needed.

`SlotShuffle.consLeft` and `SlotShuffle.consRight` adjoin the outermost slot directly to the
ambient equivalence. Their injectivity and disjoint images, together with the binomial cardinality,
give `SlotShuffle.outerEquiv` and the corresponding finite-sum decomposition. Ordered-simplex
products use this decomposition directly, with no second shuffle type or recursive integral definition.

## Component crossing parity and family shuffles

`PerfectPairing.Crossing` owns the crossing-weighted `pairingSum` and reindexing of the crossing count through any normalized-pair
presentation, crossing-sum transport along strictly monotone endpoint maps, and conversion
from two oriented crossing sums to a single geometric crossing sum. Binary and component
decompositions and ordered-presentation parity use these laws. `PerfectPairing.Core` reindexes
normalized pairs using a partner-compatible equivalence `A × Fin 2 ≃ α`. Its
`PairingOn.normalizedPairEquivOfEndpointEquiv_apply` orders each pair by its ambient endpoints.
The permutation bridge therefore samples the increasing kernel entry even when the side order
is reversed, with a separate exchange factor for that reversal.
For strictly increasing partner-preserving relabellings, `PerfectPairing.Crossing` restricts
`Equiv.prodCongr` to normalized pairs directly. Neither symmetry of the kernel nor an
involutive crossing weight is required.

`PerfectPairing.CrossingParity` owns endpoint-swap invariance and the crossing parity of an
arbitrary ordered normalized-pair presentation. `PerfectPairing.Sign` uses that parity theorem
and owns the consecutive two-slot permutation sign calculation.

`PerfectPairing.CrossingParity` owns the common parity identity for two disjoint families of
normalized pairs, allowing either local endpoint orientation. Binary splitting and component
crossing counts use this same identity to reindex endpoint inversions into position inversions.

`PerfectPairing.CrossingParity` owns the general relation between residual inter-component
crossing parity and ordered position inversions. `PairingOn.interComponentCrossingCount_mod_two_eq_orderedPositionInversions`
accepts arbitrary finite position fibers, endpoint compatibility up to exchange, and an injective
block order. A compatible family shuffle supplies these position maps as a specialization.

The generic `PairingOn.crossingCount_eq_sum_localCrossingCount_add_inter` additionally
identifies the diagonal contributions with the crossing counts of order-preserving component-local
pairings, using their normalized pairs directly as the component fibers and retaining the exact
inter-component remainder.
The even-fiber parity theorem `PairingOn.crossingCount_mod_two_eq_sum_localCrossingCount_of_even_fiber`
uses the same exact local decomposition and the generic off-diagonal modular cancellation theorem.
Even-sized position fibers with uniform relative order make the inter-component remainder even.

The canonical-leg-order and mixed-time-order external-insertion modules supply their own endpoint
data and compatibility proofs. Endpoint inversion reindexing and off-diagonal parity summation
remain in generic combinatorics; time ordering and physical exchange weights remain downstream.

## Binary pairing splits

`PerfectPairing.Restriction` also owns the bipartite side-matching interface for equal finite sides:
all partners cross the side boundary, in contrast to a split pairing's invariant sides.
The permutation-weighted reduction remains in `Combinatorics.Permutation.PairingBridge`.

`PerfectPairing.Restriction` owns restriction along an injective position map with partner-invariant
image, including its partner compatibility and uniqueness. The same module applies these laws to
the two summand injections, assembly and the binary split equivalence.

`PerfectPairing.Restriction` also owns the normalized-pair equivalence for arbitrary binary
position splittings and the endpoint-order law for increasing transported endpoints. It does not
import crossing geometry. Products use `PairingOn.prod_pairs_eq_prod_of_equiv` directly.
`PerfectPairing.CrossingParity` expresses global crossing parity as the sum of local crossing
parities and position-inversion parity for any two-family presentation of the normalized pairs.
The binary split is a downstream specialization via its normalized-pair equivalence.

The within-sector crossing sums use `PairingOn.sum_sum_orientedCrosses_map_eq_crossingCount`, obtained by
reindexing the normalized-pair crossing count and applying `orientedCrosses_map_iff`.
The binary parity laws allow endpoint reversals; the compatible-endpoint hypotheses of family
component crossings do not replace those laws directly.

## Component-pair embeddings

The quartic diagram data module imports only `PerfectPairing.Core`; the two-point diagram data
module imports `PerfectPairing.VertexGraph`. Thermal pairing weights import the split-crossing,
first-pair crossing, and the pairing core for scalar evaluation. The full `PerfectPairing` umbrella remains
an aggregate entry point rather than a dependency of these foundational consumers.

`PerfectPairing.Core` owns normalized pairs of `PairingOn` on finite linear orders, including
membership preservation and reflection under partner-intertwining order embeddings.
`PerfectPairing.Core` owns the induced embeddings of normalized pairs and their image
characterization. `PerfectPairing.Crossing` owns preservation and reflection of crossings under
these embeddings.

The component decomposition uses arbitrary finite linearly ordered position fibers. Binary splitting
and its inverse laws use arbitrary sum equivalences, without finiteness or order assumptions; only
the normalized-pair and crossing-count layers require finite linear orders. The ordered block-shuffle
and permutation-sign statements retain their explicit finite-index coordinates.

## Removing the first pair

`PerfectPairing.Core` owns the pairing bundle, disjoint-sum assembly and transport along
arbitrary position equivalences, as well as the first pair containing position zero.
`PerfectPairing.FirstPair` owns the smaller pairing, its increasing position map, and the residual
pair structure. `eraseZeroPairEmbedding` maps both endpoints back to ambient positions;
`pairs_erase_firstPair_eq_map` identifies all ambient pairs other than the first pair with the
image of the smaller pairing's pairs. Its membership proofs reuse the core order-embedding law
and endpoint separation from `PerfectPairing.Core`. Inverse-coordinate proofs remain
private to that owner.

`FiniteIndex.DeletedPositions` also supplies the sum equivalence separating the two removed
positions from the remaining ordered positions. `PerfectPairing.FirstPair` specializes
`PairingOn.splitRight` and `PairingOn.ofSplit` along that equivalence; the inverse laws reuse
binary splitting and the uniqueness of a perfect pairing on `Bool`.
Its product decomposition of the normalized pair set and its reindexing of pairing sums use
the same deletion. `Pairing.firstPairEquiv` indexes matchings by the tail position of zero’s
partner and the remaining matching. These structural laws
do not depend on crossing geometry, and the product law also applies when the smaller pairing has
no pairs. `FirstPairRecursion` decomposes the exact crossing count using the residual pairing
and converts the removed pair's contribution to interval parity using the pairing's cut. The
first-pair recurrence and bipartite permutation reduction both use the same `pairingSum`;
only these reductions, not the sum itself, require an involutive exchange weight.

## List deletion and indexed sums

`FiniteIndex.DeletedPositions` identifies erasing one entry of `List.ofFn` with restriction
along `Fin.succAbove`. Its `List.sum_eraseIdx_ofFn` reindexes the sum over these deletions,
which the common first-pair recurrence uses without reconstructing the length cast. Common finite Gibbs,
Bosonic free Gibbs, and completed Fermionic Gibbs pairing recursions use that recurrence;
summability, KMS rotation, and trace hypotheses remain with their respective thermal realizations.

## Block sums and repeated-fiber counting

`Combinatorics.FintypeProduct` owns finite-product reindexing and counting.
`Fintype.sum_prod_eq_sum_diagonal_blocks` combines Mathlib's `Equiv.sum_comp`,
`Fintype.sum_prod_type` and `Fintype.sum_eq_single` for a sum supported on pairs
in the same block. The Rashba and clean massive-Dirac grids supply the mode
indexing and prove that transitions between distinct momenta vanish.

`Fintype.dvd_sum_equiv_sigma_of_dvd_card` derives divisibility of a fiber-constant sum from
a common divisor of the dependent fiber cardinalities, including empty fibers.
The equivalence enumerates the summation domain from the dependent sum. Constancy compares
two local indices at a single base point, so callers can use their block coordinates directly.
`PerfectPairing.CrossingParity` combines this counting law with the generic endpoint-inversion
formula: constant comparison order over an even-sized fiber makes cross-component geometric
crossing parity vanish. Quartic and TwoPoint supply their own fiber coordinates and uniform-order
proofs; vertex-slot geometry and mixed-time order geometry remain separate downstream.

## Partition products and moment transforms

`Combinatorics.SetPartition.FinpartitionProduct` owns `Finpartition.partitionProduct` and its top-partition
and `bind` laws over a commutative monoid. It does not depend on the moment transform or
Möbius inversion.

`SetPartition.WeightedSum` owns weighted sums of block products over a commutative semiring,
triangular uniqueness under additive cancellation, and recursive inversion over a commutative ring.
Only nonempty supports require unit top coefficients.
`Cumulant.Moment` specializes the forward sum to unit weights; its distinguished-block product
law is the adapter to the distinguished-block decomposition. `Cumulant.Inversion` adds the closed
Möbius formula and proves its reverse inversion using that same uniqueness theorem. Restriction
and independence-specific product laws remain in `Cumulant.Independence`.
