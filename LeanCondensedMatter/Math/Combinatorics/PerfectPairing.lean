import LeanCondensedMatter.Math.Combinatorics.PerfectPairing.Core
import LeanCondensedMatter.Math.Combinatorics.PerfectPairing.PairEndpoints
import LeanCondensedMatter.Math.Combinatorics.PerfectPairing.Sign
import LeanCondensedMatter.Math.Combinatorics.PerfectPairing.ComponentDecomposition
import LeanCondensedMatter.Math.Combinatorics.PerfectPairing.ComponentCrossing
import LeanCondensedMatter.Math.Combinatorics.PerfectPairing.ComponentShuffleParity
import LeanCondensedMatter.Math.Combinatorics.PerfectPairing.Split
import LeanCondensedMatter.Math.Combinatorics.PerfectPairing.SplitNormalizedPairs
import LeanCondensedMatter.Math.Combinatorics.PerfectPairing.SplitCrossing
import LeanCondensedMatter.Math.Combinatorics.PerfectPairing.VertexGraph
import LeanCondensedMatter.Math.Combinatorics.PerfectPairing.VertexDiagram
import LeanCondensedMatter.Math.Combinatorics.PerfectPairing.Restriction
import LeanCondensedMatter.Math.Combinatorics.PerfectPairing.FirstPair
import LeanCondensedMatter.Math.Combinatorics.PerfectPairing.Crossing
import LeanCondensedMatter.Math.Combinatorics.PerfectPairing.CrossingParity
import LeanCondensedMatter.Math.Combinatorics.PerfectPairing.CrossingEraseZero
import LeanCondensedMatter.Math.Combinatorics.PerfectPairing.InvolutionCard

set_option linter.style.header false

/-!
# Perfect pairings

Fixed-point-free involutions on arbitrary types, normalized pairs on finite ordered types,
matching and pairing evaluation, restriction and reindexing, component decompositions,
crossing parity, and first-pair deletion and insertion.
For abstract first-pair recursion, import `Combinatorics.PerfectPairing.FirstPairRecursion`;
for crossing-weighted permutation sums, import `Permutation.PairingBridge`.
-/
