import LeanCondensedMatter.SecondQuantization.Common.Diagrammatics.TwoPoint.Core.OneParticleIrreducible
import LeanCondensedMatter.SecondQuantization.Common.Diagrammatics.TwoPoint.Core.CutComponents
import LeanCondensedMatter.SecondQuantization.Common.Diagrammatics.TwoPoint.Core.SeparatingPaths
import LeanCondensedMatter.SecondQuantization.Common.Diagrammatics.TwoPoint.Core.CutIntervals
import LeanCondensedMatter.SecondQuantization.Common.Diagrammatics.TwoPoint.Core.IntervalPairing
import LeanCondensedMatter.SecondQuantization.Common.Diagrammatics.TwoPoint.Core.IntervalConnectivity
import LeanCondensedMatter.SecondQuantization.Common.Diagrammatics.ExternalComponents

set_option linter.style.header false

/-!
# Statistics-independent two-point diagrammatics

The two-external-leg specialization of `ExternalInsertionDiagram`: separating propagators,
cut order, interval pairings, and 1PI criteria. Mixed-order pairing transport is shared.
External connectivity and general external/vacuum factorization are provided by
`Common.Diagrammatics.ExternalInsertion`.
-/
