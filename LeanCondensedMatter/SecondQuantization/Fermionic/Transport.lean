import LeanCondensedMatter.SecondQuantization.Fermionic.Transport.PeierlsChannel
import LeanCondensedMatter.SecondQuantization.Fermionic.Transport.OneParticleResponse
import LeanCondensedMatter.SecondQuantization.Fermionic.Transport.TwoModeResponse
import LeanCondensedMatter.SecondQuantization.Fermionic.Transport.QuadraticResponse
import LeanCondensedMatter.SecondQuantization.Fermionic.Transport.FermiSurface
import LeanCondensedMatter.SecondQuantization.Fermionic.Transport.ImpurityVertex
import LeanCondensedMatter.SecondQuantization.Fermionic.Transport.DiagrammaticLiouville
import LeanCondensedMatter.SecondQuantization.Fermionic.Transport.ConductivityNormalization
import LeanCondensedMatter.SecondQuantization.Fermionic.Transport.GrandCanonicalResponse
import LeanCondensedMatter.SecondQuantization.Fermionic.Transport.DiagrammaticResponse
import LeanCondensedMatter.SecondQuantization.Fermionic.Transport.DiagrammaticMatsubaraBoundary

set_option linter.style.header false

/-!
# Fermionic transport

Charge and proper-current response, finite quadratic Fock reduction, finite-volume
normalization and geometric conductivity symmetry for fermionic lattice operators.
Spectral response representations are supplied by the statistics-independent Transport layer.
The low-temperature Fermi-surface result combines its RA trace with free-fermion thermal localization.
At fermionic Matsubara frequencies the mixed first-order insertions give the first Born rung.
-/
