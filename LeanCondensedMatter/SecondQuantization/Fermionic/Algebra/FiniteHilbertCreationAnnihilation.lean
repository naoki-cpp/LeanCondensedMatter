import LeanCondensedMatter.SecondQuantization.Common.Algebra.FiniteHilbertOperator
import LeanCondensedMatter.SecondQuantization.Fermionic.Algebra.CanonicalAnticommutationRelations

set_option linter.style.header false
set_option linter.unusedFintypeInType false

/-!
# Adjointness of finite fermionic creation and annihilation operators

On a finite mode set, the occupation-subset Fock space has its canonical Euclidean Hilbert
realization. The explicit signed basis actions of `create i` and `annihilate i` are conjugate
transposes of one another. Their bounded finite-Hilbert transports are therefore genuine adjoints
(compare Dereziński, arXiv:math-ph/0511030, §5.7, before Theorem 17).

This is finite-Hilbert representation infrastructure for fermionic ladder operators. It is kept
below the thermal layer so lattice and other non-thermal models can use the bounded transports and
adjoint identities directly.
-/

namespace SecondQuantization
namespace Fermionic

noncomputable section

variable {Mode : Type*} [LinearOrder Mode]

section Finite

variable [Fintype Mode]

/-- Bounded creation on the canonical finite-Hilbert fermionic Fock space. -/
noncomputable def finiteHilbertCreate (i : Mode) :
    Common.FiniteHilbertFock (Occupation Mode) →L[ℂ]
      Common.FiniteHilbertFock (Occupation Mode) :=
  Common.finiteHilbertOperatorAlgEquiv (create i)

/-- Bounded annihilation on the canonical finite-Hilbert fermionic Fock space. -/
noncomputable def finiteHilbertAnnihilate (i : Mode) :
    Common.FiniteHilbertFock (Occupation Mode) →L[ℂ]
      Common.FiniteHilbertFock (Occupation Mode) :=
  Common.finiteHilbertOperatorAlgEquiv (annihilate i)

/-- Bounded creation and annihilation are mutual Hilbert-space adjoints. -/
@[simp]
theorem star_finiteHilbertCreate (i : Mode) :
    star (finiteHilbertCreate i) = finiteHilbertAnnihilate i := by
  rw [finiteHilbertCreate, finiteHilbertAnnihilate,
    Common.star_finiteHilbertOperator_eq_iff_matrixCoeff]
  exact star_matrixCoeff_create_eq_matrixCoeff_annihilate i

/-- The reverse adjoint identity. -/
@[simp]
theorem star_finiteHilbertAnnihilate (i : Mode) :
    star (finiteHilbertAnnihilate i) = finiteHilbertCreate i := by
  rw [← star_finiteHilbertCreate, star_star]

end Finite

end
end Fermionic
end SecondQuantization
