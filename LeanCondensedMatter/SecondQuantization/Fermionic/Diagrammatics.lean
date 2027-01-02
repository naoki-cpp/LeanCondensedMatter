import LeanCondensedMatter.SecondQuantization.Fermionic.Diagrammatics.BilinearObservable
import LeanCondensedMatter.SecondQuantization.Fermionic.Diagrammatics.DysonDiagramExpansion
import LeanCondensedMatter.SecondQuantization.Fermionic.Diagrammatics.LinkedCluster
import LeanCondensedMatter.SecondQuantization.Fermionic.Diagrammatics.TwoPoint
import LeanCondensedMatter.SecondQuantization.Fermionic.Diagrammatics.TwoPointTrace
import LeanCondensedMatter.SecondQuantization.Fermionic.Diagrammatics.ImpurityGreen

set_option linter.style.header false

/-!
# Fermionic diagrammatics

Even-width interaction, two-point and arbitrary even-external Wick amplitudes, connected-component
factorization, bilinear-observable Dyson expansions, and the connected two-point coefficients
of the Matsubara resolvent for a static potential.
Statistics-independent diagram structures are provided by `SecondQuantization.Common`.
-/
