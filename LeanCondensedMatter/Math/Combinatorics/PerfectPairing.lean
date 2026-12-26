import LeanCondensedMatter.Math.Combinatorics.PerfectPairing.Core
import LeanCondensedMatter.Math.Combinatorics.PerfectPairing.Sign
import LeanCondensedMatter.Math.Combinatorics.PerfectPairing.VertexGraph
import LeanCondensedMatter.Math.Combinatorics.PerfectPairing.VertexDiagram
import LeanCondensedMatter.Math.Combinatorics.PerfectPairing.EvenBlocks
import LeanCondensedMatter.Math.Combinatorics.PerfectPairing.EvenBlockComponents
import LeanCondensedMatter.Math.Combinatorics.PerfectPairing.VacuumDecomposition
import LeanCondensedMatter.Math.Combinatorics.PerfectPairing.MixedTimePairing.Components
import LeanCondensedMatter.Math.Combinatorics.PerfectPairing.MixedTimePairing.Vacuum
import LeanCondensedMatter.Math.Combinatorics.PerfectPairing.Restriction
import LeanCondensedMatter.Math.Combinatorics.PerfectPairing.FirstPair
import LeanCondensedMatter.Math.Combinatorics.PerfectPairing.Crossing
import LeanCondensedMatter.Math.Combinatorics.PerfectPairing.CrossingParity
import LeanCondensedMatter.Math.Combinatorics.PerfectPairing.FirstPairRecursion

set_option linter.style.header false

/-!
# Perfect pairings

Fixed-point-free involutions on arbitrary types, normalized pairs on finite ordered types,
matching and pairing evaluation, restriction and reindexing, component decompositions,
external support and vacuum components, mixed-time transport, crossing parity,
and first-pair deletion and insertion.
For crossing-weighted permutation sums, import `Combinatorics.Permutation.PairingBridge`.
-/
