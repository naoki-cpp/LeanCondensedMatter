import LeanCondensedMatter.SecondQuantization.Common.Algebra.Statistics
import Mathlib.GroupTheory.OrderOfElement
import LeanCondensedMatter.Math.Combinatorics.PerfectPairing.Crossing
import Mathlib.Basic.Complex.Basic

set_option linter.style.header false

/-!
# The exchange-statistics weight of a Bloch–de Dominicis pairing

`Combinatorics.PerfectPairing` supplies the pairing structure, crossing count, and
finite reindexing laws independently of statistics. The exchange-statistics weight is
`ζ ^ crossingCount`, where `ζ = +1` for bosons and `ζ = -1` for fermions
(`Statistics.zetaInt`). The general crossing-weighted evaluation laws live in the mathematical pairing modules;
this file specializes the weight to quantum statistics.

At four positions the adjacent, crossing, and nested pairings have weights `1`, `ζ`, and `1`,
respectively (`four_position_pairings_and_weights`) — the sign pattern the four-point Bloch–de
Dominicis formula uses.
-/

namespace Combinatorics

/-- The exchange-statistics weight `ζ ^ crossings` of a Bloch--de Dominicis pairing. -/
noncomputable def PairingOn.weight (s : SecondQuantization.Common.Statistics)
    {α : Type*} [Fintype α] [LinearOrder α] (pairing : PairingOn α) : ℂ :=
  (s.zetaInt : ℂ) ^ pairing.crossingCount

end Combinatorics

namespace SecondQuantization
namespace Common
namespace BlochDeDominicis

open Combinatorics

@[simp]
theorem PairingOn.weight_boson {α : Type*} [Fintype α] [LinearOrder α] (pairing : PairingOn α) :
    pairing.weight Statistics.boson = 1 := by
  simp [PairingOn.weight]

@[simp]
theorem PairingOn.weight_fermion {α : Type*} [Fintype α] [LinearOrder α] (pairing : PairingOn α) :
    pairing.weight Statistics.fermion = (-1 : ℂ) ^ pairing.crossingCount := by
  simp [PairingOn.weight]

/-- The exchange sign `ζ` squares to `1`, so a power of `ζ` only depends on the exponent's
parity. -/
theorem zetaInt_pow_eq_of_mod_two_eq (s : Statistics) {a b : ℕ} (h : a % 2 = b % 2) :
    (s.zetaInt : ℂ) ^ a = (s.zetaInt : ℂ) ^ b := by
  apply pow_eq_pow_of_modEq (n := 2) h
  rw [pow_two]
  exact_mod_cast s.zeta_sq

/-- Four-position sanity check: the three structural pairings have weights `1`, `ζ`, and `1`.
This is the combinatorial sign pattern used by the four-point Bloch--de Dominicis formula. -/
theorem four_position_pairings_and_weights (s : Statistics) :
    let adjacent : Pairing 2 := ⟨Equiv.swap 0 1 * Equiv.swap 2 3, by decide⟩
    let crossing : Pairing 2 := ⟨Equiv.swap 0 2 * Equiv.swap 1 3, by decide⟩
    let nested : Pairing 2 := ⟨Equiv.swap 0 3 * Equiv.swap 1 2, by decide⟩
    (Finset.univ : Finset (Pairing 2)) = {adjacent, crossing, nested} ∧
      adjacent.weight s = 1 ∧ crossing.weight s = (s.zetaInt : ℂ) ∧ nested.weight s = 1 := by
  intro adjacent crossing nested
  constructor
  · unfold adjacent crossing nested
    decide
  · simp only [PairingOn.weight]
    rw [show adjacent.crossingCount = 0 by unfold adjacent; decide,
      show crossing.crossingCount = 1 by unfold crossing; decide,
      show nested.crossingCount = 0 by unfold nested; decide]
    simp

end BlochDeDominicis
end Common
end SecondQuantization
