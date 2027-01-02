import LeanCondensedMatter.SecondQuantization.Fermionic.Lattice.Bounded
import LeanCondensedMatter.SecondQuantization.Fermionic.Lattice.PeierlsContact
import LeanCondensedMatter.SecondQuantization.Fermionic.Lattice.GeometricCurrent

set_option linter.style.header false

/-!
# Fermionic lattice operators

Bounded fermionic bond currents and contacts lift the one-particle Peierls operators
of `QuantumTheory.Dynamics.Peierls` to occupation Fock space. Directional currents
weight each oriented bond by its projected displacement. Mixed contacts use the
product of the measured and source projections.
-/
