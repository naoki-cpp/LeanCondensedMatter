import LeanCondensedMatter.SecondQuantization.Fermionic.ImaginaryTime.ImaginaryTimeEvolution
import LeanCondensedMatter.SecondQuantization.Fermionic.ImaginaryTime.ExternalField
import LeanCondensedMatter.SecondQuantization.Fermionic.ImaginaryTime.MixedTimeOrdering
import LeanCondensedMatter.SecondQuantization.Fermionic.ImaginaryTime.BilinearObservable

set_option linter.style.header false

/-!
# Fermionic imaginary-time theory

Free evolution of creation and annihilation operators, timed fields and bilinear observables.
`Combinatorics.stableEventOrder` sorts events and `Common.timeOrderedLegEquiv` expands their
legs. This namespace supplies the fermionic sign and interaction-picture operators.
-/
