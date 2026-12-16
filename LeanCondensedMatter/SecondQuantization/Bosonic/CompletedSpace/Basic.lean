import LeanCondensedMatter.SecondQuantization.Bosonic.Algebra.Occupation
import LeanCondensedMatter.SecondQuantization.Common.CompletedSpace.Basic

set_option linter.style.header false

/-!
# Completed bosonic Fock space

The completed bosonic occupation representation is the generic completed Fock space specialized to
bosonic occupation configurations:

`ℓ²(Bosonic.Occupation Mode, ℂ)`.

The canonical basis and dense inclusion come from `Common.CompletedSpace.Basic`.
The unbounded bosonic ladders use their own maximal domains.
-/

namespace SecondQuantization.Bosonic

/-- The completed bosonic Fock space. -/
noncomputable abbrev CompletedFockSpace (Mode : Type*) :=
  Common.CompletedFock (Occupation Mode)

end SecondQuantization.Bosonic
