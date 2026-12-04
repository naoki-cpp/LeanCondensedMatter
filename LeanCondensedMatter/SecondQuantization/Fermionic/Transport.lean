import LeanCondensedMatter.SecondQuantization.Fermionic.Transport.OneParticleResponse
import LeanCondensedMatter.SecondQuantization.Fermionic.Transport.ConductivityNormalization
import LeanCondensedMatter.SecondQuantization.Fermionic.Transport.ChargeCurrentChannel
import LeanCondensedMatter.SecondQuantization.Fermionic.Transport.KuboBastinSpectral
import LeanCondensedMatter.SecondQuantization.Fermionic.Transport.KuboGreenwood
import LeanCondensedMatter.SecondQuantization.Fermionic.Transport.KuboBastinOccupation
import LeanCondensedMatter.SecondQuantization.Fermionic.Transport.KuboBastinCommonEnergy

set_option linter.style.header false

/-!
# Fermionic transport

Charge and proper-current response, conductivity normalization,
finite-table Kubo–Greenwood evaluation, and spectral Kubo–Bastin and Středa adapters
for fermionic lattice operators.
-/
