import LeanCondensedMatter.Models.MassiveDirac.Model.Basic
import LeanCondensedMatter.Models.MassiveDirac.Model.Operator
import LeanCondensedMatter.Models.MassiveDirac.Model.Kinematics
import LeanCondensedMatter.Models.MassiveDirac.Model.FermiSurface
import LeanCondensedMatter.Models.MassiveDirac.Model.Occupation
import LeanCondensedMatter.Models.MassiveDirac.Model.Spectral
import LeanCondensedMatter.Models.MassiveDirac.Model.OperatorSpectral
import LeanCondensedMatter.Models.MassiveDirac.Model.Berry
import LeanCondensedMatter.Models.MassiveDirac.Model.Onoda

set_option linter.style.header false

/-!
# Massive-Dirac model

Pure-cone Hamiltonians and currents, radial and Fermi-surface geometry, spectral occupation and
projectors, interband matrix elements and Berry geometry. The fixed-longitudinal-momentum Onoda
slice adds scalar quadratic dispersion, with different Fermi contours and band edges.
-/
