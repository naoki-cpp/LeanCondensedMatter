import LeanCondensedMatter.Models.MassiveDirac.Bastin.Bands
import LeanCondensedMatter.Models.MassiveDirac.Bastin.Interband
import LeanCondensedMatter.Models.MassiveDirac.Bastin.CleanLimit
import LeanCondensedMatter.Models.MassiveDirac.Bastin.RadialPairUniformBound
import LeanCondensedMatter.Models.MassiveDirac.Bastin.RadialCleanLimit

set_option linter.style.header false

/-!
# Massive-Dirac Bastin analysis

Finite- and zero-broadening Bastin analysis for the massive-Dirac benchmark, including band and
Berry decompositions, continuous-weight pole extraction, radial bounds for bounded occupations
and dominated convergence for the unit weight.
-/
