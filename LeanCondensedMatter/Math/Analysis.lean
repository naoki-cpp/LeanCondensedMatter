import LeanCondensedMatter.Math.Analysis.SimplePoleFinitePart
import LeanCondensedMatter.Math.Analysis.PolarPoint
import LeanCondensedMatter.Math.Analysis.DiskGrid
import LeanCondensedMatter.Math.Analysis.PolarDisk
import LeanCondensedMatter.Math.Analysis.Fourier
import LeanCondensedMatter.Math.Analysis.PowerSeries
import LeanCondensedMatter.Math.Analysis.ODE
import LeanCondensedMatter.Math.Analysis.SpecialFunctions
import LeanCondensedMatter.Math.Analysis.Dyson
import LeanCondensedMatter.Math.Analysis.OrderedSimplex
import LeanCondensedMatter.Math.Analysis.Lorentzian
import LeanCondensedMatter.Math.Analysis.InfiniteSum
import LeanCondensedMatter.Math.Analysis.Calculus
import LeanCondensedMatter.Math.Analysis.ConservationLaw
import LeanCondensedMatter.Math.Analysis.Inequalities

set_option linter.style.header false

/-!
# Analysis

General mathematical infrastructure: Fourier analysis, special functions,
finite parts of simple fractions, power series, differential equations, Dyson expansions,
ordered-simplex integration, infinite sums, calculus,
conservation laws, and inequalities.

For the separate one-dimensional weak conservation API, import
`Analysis.ConservationLaw.WeakConservation1D`.
-/
