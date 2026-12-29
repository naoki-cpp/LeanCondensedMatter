import LeanCondensedMatter.SecondQuantization.Fermionic.ImaginaryTime.ImaginaryTimeEvolution
import LeanCondensedMatter.SecondQuantization.Fermionic.ImaginaryTime.OperatorInsertion
import LeanCondensedMatter.SecondQuantization.Fermionic.ImaginaryTime.MixedTimeOrdering

set_option linter.style.header false

/-!
# Fermionic imaginary-time theory

Free evolution of creation and annihilation operators, timed operators and bilinear observables.
`Combinatorics.stableEventOrder` sorts events and `Combinatorics.timeOrderedLegEquiv` expands their
legs. This namespace supplies the fermionic sign and interaction-picture operators.
-/
