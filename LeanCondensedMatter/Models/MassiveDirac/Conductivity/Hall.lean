import LeanCondensedMatter.Models.MassiveDirac.Conductivity.FiniteBroadeningBornLadder
import LeanCondensedMatter.Models.MassiveDirac.Conductivity.FiniteBroadeningBornLadderZeroBroadening
import LeanCondensedMatter.Models.MassiveDirac.Conductivity.Hall.FiniteBroadeningBornLadderProjection
import LeanCondensedMatter.Models.MassiveDirac.Conductivity.Hall.GaussianCrossed
import LeanCondensedMatter.Models.MassiveDirac.Conductivity.Hall.GaussianCrossedBenchmark
import LeanCondensedMatter.Models.MassiveDirac.Conductivity.Hall.GaussianCrossedLimit
import LeanCondensedMatter.Models.MassiveDirac.Conductivity.Hall.GaussianWhiteNoise
import LeanCondensedMatter.Models.MassiveDirac.Conductivity.Hall.NonCrossing
import LeanCondensedMatter.Models.MassiveDirac.Conductivity.Hall.NonCrossingMechanismClassification
import LeanCondensedMatter.Models.MassiveDirac.Conductivity.Hall.CleanBastin
import LeanCondensedMatter.Models.MassiveDirac.Conductivity.Hall.Intrinsic

set_option linter.style.header false

/-!
# Massive-Dirac Hall conductivity

Physical Hall tensor projection, intrinsic and clean Bastin responses, and fixed-cutoff
Born-Dyson non-crossing Hall limits with intrinsic, side-jump and non-crossing skew classification.
The regulated Gaussian crossed conductivity carries the momentum measures
inside its Fourier blocks. `GaussianCrossedLimit` evaluates X and Ψ with
external width, disorder, momentum cutoff and radius removed in that order.
`GaussianWhiteNoise` combines them with the non-crossing tensor and proves
the same response with both full ladder vertices in mixed A–R and R–A order.
-/
