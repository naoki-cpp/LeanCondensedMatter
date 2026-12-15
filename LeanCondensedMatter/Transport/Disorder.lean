import LeanCondensedMatter.Transport.Disorder.ConnectedCorrelation
import LeanCondensedMatter.Transport.Disorder.GaussianCrossed
import LeanCondensedMatter.Transport.Disorder.Finite
import LeanCondensedMatter.Transport.Disorder.Resolvent
import LeanCondensedMatter.Transport.Disorder.TwoGreen
import LeanCondensedMatter.Transport.Disorder.LinearizedFluctuation
import LeanCondensedMatter.Transport.Disorder.FirstRungNormBound
import LeanCondensedMatter.Transport.Disorder.LadderNormBound
import LeanCondensedMatter.Transport.Disorder.ConnectedLadderNormBound
import LeanCondensedMatter.Transport.Disorder.TraceBridge
import LeanCondensedMatter.Transport.Disorder.TraceNormBound
import LeanCondensedMatter.Transport.Disorder.DressedTraceNormBound
import LeanCondensedMatter.Transport.Disorder.AveragedSelfEnergy
import LeanCondensedMatter.Transport.Disorder.Moments
import LeanCondensedMatter.Transport.Disorder.QuantumKinetics
import LeanCondensedMatter.Transport.Disorder.Born
import LeanCondensedMatter.Transport.Disorder.TMatrix
import LeanCondensedMatter.Transport.Disorder.BornNormBound
import LeanCondensedMatter.Transport.Disorder.Ladder
import LeanCondensedMatter.Transport.Disorder.InPlaneLadder
import LeanCondensedMatter.Transport.Disorder.PauliRung
import LeanCondensedMatter.Transport.Disorder.SCBA
import LeanCondensedMatter.Transport.Disorder.Ward

set_option linter.style.header false

/-!
# Finite disorder transport

Exact finite-ensemble von Neumann dynamics, Green functions, moments, connected two-Green correlations and trace
identities; Born and ladder approximations with fixed-regulator error bounds; scalar-impurity
T-matrices at a supplied loop, isotropic in-plane ladder algebra, a unique dissipative self-consistent Born solution in the contractive
regime, and conditional charge-vertex Ward consistency. No continuum disorder limit is asserted.
-/
