import LeanCondensedMatter.Math.Combinatorics.PerfectPairing.Crossing

set_option linter.style.header false

/-!
# The three perfect pairings of four positions

The adjacent, crossing, and nested pairings of `Fin 4`.
-/

namespace Combinatorics

/-- The adjacent four-position pairing `(0,1)(2,3)`. -/
def pairingAdjacent : Pairing 2 :=
  ⟨Equiv.swap 0 1 * Equiv.swap 2 3, by decide⟩

/-- The crossing four-position pairing `(0,2)(1,3)`. -/
def pairingCrossing : Pairing 2 :=
  ⟨Equiv.swap 0 2 * Equiv.swap 1 3, by decide⟩

/-- The nested four-position pairing `(0,3)(1,2)`. -/
def pairingNested : Pairing 2 :=
  ⟨Equiv.swap 0 3 * Equiv.swap 1 2, by decide⟩

end Combinatorics
