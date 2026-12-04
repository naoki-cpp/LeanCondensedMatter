import LeanCondensedMatter.Combinatorics.PerfectPairing.Core
import LeanCondensedMatter.Combinatorics.PerfectPairing.PairEndpoints
import LeanCondensedMatter.Combinatorics.PerfectPairing.Sign
import LeanCondensedMatter.Combinatorics.PerfectPairing.ComponentDecomposition
import LeanCondensedMatter.Combinatorics.PerfectPairing.ComponentCrossing
import LeanCondensedMatter.Combinatorics.PerfectPairing.ComponentShuffleParity
import LeanCondensedMatter.Combinatorics.PerfectPairing.Split
import LeanCondensedMatter.Combinatorics.PerfectPairing.SplitNormalizedPairs
import LeanCondensedMatter.Combinatorics.PerfectPairing.SplitCrossing
import LeanCondensedMatter.Combinatorics.PerfectPairing.VertexGraph
import LeanCondensedMatter.Combinatorics.PerfectPairing.VertexDiagram
import LeanCondensedMatter.Combinatorics.PerfectPairing.Restriction
import LeanCondensedMatter.Combinatorics.PerfectPairing.FirstPair
import LeanCondensedMatter.Combinatorics.PerfectPairing.Crossing
import LeanCondensedMatter.Combinatorics.PerfectPairing.CrossingParity
import LeanCondensedMatter.Combinatorics.PerfectPairing.CrossingEraseZero
import LeanCondensedMatter.Combinatorics.PerfectPairing.InvolutionCard

set_option linter.style.header false

/-!
# Perfect pairings

Fixed-point-free involutions on arbitrary types, normalized pairs on finite ordered types,
matching and pairing evaluation, restriction and reindexing, component decompositions,
crossing parity, and first-pair deletion and insertion.
For abstract first-pair recursion, import `Combinatorics.PerfectPairing.FirstPairRecursion`;
for crossing-weighted permutation sums, import `Permutation.PairingBridge`.
-/
