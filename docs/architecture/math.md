# Mathematics layer

[`LeanCondensedMatter.Math`](../../LeanCondensedMatter/Math.lean) collects general mathematical
interfaces without depending on the project's physics or model layers. It is not a promise to
re-export every `Math/` source file. Import the declaration owner directly when a consumer needs
only one result. For example, the cutoff `L²` Fourier argument imports
[Plancherel](../../LeanCondensedMatter/Math/Analysis/Fourier/Plancherel.lean) separately, and
orbital relaxation imports the [angular-kernel moments](../../LeanCondensedMatter/Math/Geometry/AngularKernel.lean)
without importing the geometry umbrella. A source can therefore be reached from the library root
even when it is not reached from the Math umbrella.

## Choosing an owner

| Result | Existing owner or guide |
| --- | --- |
| Pure algebraic identities, finite coordinate actions and formal power series | [Algebra](../../LeanCondensedMatter/Math/Algebra.lean), [LinearAlgebra](../../LeanCondensedMatter/Math/LinearAlgebra.lean), [RingTheory](../../LeanCondensedMatter/Math/RingTheory.lean) |
| Labels, selections, shuffles, partitions and graph decomposition | [Combinatorics and order decomposition](combinatorics-order-decomposition.md) |
| Integrals, differential equations, convergence and analytic power series | [Analysis](../../LeanCondensedMatter/Math/Analysis.lean) and the [pinned Mathlib inventory](../analysis-mathlib-audit.md) |
| Coordinate, spherical and projector geometry | [Geometry](../../LeanCondensedMatter/Math/Geometry.lean) |
| Hilbert basis, positive normalized functionals and antiunitary maps | [FunctionalAnalysis](../../LeanCondensedMatter/Math/FunctionalAnalysis.lean) |
| Spectral measures, generators, functional calculus and abstract measurement operators | [OperatorTheory](../../LeanCondensedMatter/Math/OperatorTheory.lean) |
| Compact and Hilbert–Schmidt ideals, trace class and Fredholm operators | [OperatorAlgebra](../../LeanCondensedMatter/Math/OperatorAlgebra.lean) |

The ownership rows are subject areas, not a linear order. An analytic inequality can
use spectral calculus, while a generator proof can use an analytic integral. The import
graph must be acyclic at the module level; mutually useful subject areas are not a reason
to make their umbrellas import one another. Keep model normalization, physical sign
conventions, and statistical hypotheses at the consumer unless the mathematical statement
actually requires them.

## Focused import review

From the repository root:

```bash
python3 scripts/export_module_import_graph.py --report-overlaps \
  --source-prefix LeanCondensedMatter/Math/ --limit 30
```

This filters **candidate source files**, not the dependency paths used to establish
reachability. Add `--include-umbrellas` to see intentionally grouped imports, and use a narrower
prefix such as `LeanCondensedMatter/Math/OperatorAlgebra/` for a focused audit. A reported overlap
does not establish that an import is unused: compare the actual declaration owner, Lean visibility,
and consumer builds before removing it. See the [architecture audit guide](../../scripts/architecture/README.md).
