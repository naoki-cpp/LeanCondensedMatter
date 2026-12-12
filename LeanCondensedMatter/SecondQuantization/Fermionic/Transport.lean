import LeanCondensedMatter.SecondQuantization.Fermionic.Transport.OneParticleResponse
import LeanCondensedMatter.SecondQuantization.Fermionic.Transport.FermiSurface
import LeanCondensedMatter.SecondQuantization.Fermionic.Transport.SpinPumping
import LeanCondensedMatter.SecondQuantization.Fermionic.Transport.ConductivityNormalization

set_option linter.style.header false

/-!
# Fermionic transport

Charge and proper-current response, one-particle reduction, finite-volume
normalization and geometric conductivity symmetry for fermionic lattice operators.
Spectral response representations are supplied by the statistics-independent Transport layer.
The low-temperature Fermi-surface result combines its RA trace with free-fermion thermal localization.
The spin-pumping channel uses site-resolved exchange fields and a conventional spin-current
vertex on the full finite Fock space.
-/
