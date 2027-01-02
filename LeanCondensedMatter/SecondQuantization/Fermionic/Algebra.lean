import LeanCondensedMatter.SecondQuantization.Fermionic.Algebra.AlgebraicFock
import LeanCondensedMatter.SecondQuantization.Fermionic.Algebra.Occupation
import LeanCondensedMatter.SecondQuantization.Common.Algebra.LadderLabel
import LeanCondensedMatter.SecondQuantization.Fermionic.Algebra.CreationAnnihilation
import LeanCondensedMatter.SecondQuantization.Fermionic.Algebra.CanonicalAnticommutationRelations
import LeanCondensedMatter.SecondQuantization.Fermionic.Algebra.Hamiltonian
import LeanCondensedMatter.SecondQuantization.Fermionic.Algebra.OneBodyDensity
import LeanCondensedMatter.SecondQuantization.Fermionic.Algebra.OneBodyVertex

set_option linter.style.header false

/-!
# Fermionic algebra

Occupation states, shared ladder operator labels, the algebraic fermionic Fock space, creation and
annihilation operators, particle-number charge and parity, CAR, the Common exchange-algebra instance,
number operators, free/interacting Hamiltonians, and finite one-body density matrices.
-/
