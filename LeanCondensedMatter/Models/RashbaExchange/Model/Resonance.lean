import LeanCondensedMatter.Models.RashbaExchange.Model
import LeanCondensedMatter.Models.RashbaExchange.Model.Dispersion
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

set_option linter.style.header false

/-!
# Rashba-exchange band edges relative to the lower-band minimum

For positive effective mass on the full momentum plane, the upper band starts at
the resonance energy of [Onoda et al., Fig. 1](https://arxiv.org/pdf/cond-mat/0605580#page=2).
A finite disk may exclude the minimizing circle of the lower band.
-/

namespace QuantumTheory.Models.RashbaExchange

noncomputable section

variable (p : HamiltonianParameters)

/-- The upper edge at zero momentum measured from the lower-band bottom. -/
def resonanceEnergy : ℝ :=
  |p.exchangeSplitting| - lowerBandMinimum p

/-- Measuring energy from the lower-band minimum sends the open exchange gap
to the resonance interval. The endpoints correspond to states at zero momentum. -/
theorem mem_resonance_iff (μ : ℝ) :
    μ - lowerBandMinimum p ∈
      Set.Ioo (resonanceEnergy p - 2 * |p.exchangeSplitting|) (resonanceEnergy p) ↔
    |μ| < |p.exchangeSplitting| := by
  rw [Set.mem_Ioo, resonanceEnergy, abs_lt]
  constructor <;> rintro ⟨h₁, h₂⟩ <;> constructor <;> linarith

/-- The lower minimum lies at the origin or on a circle, with the equality
case in the first branch. -/
theorem resonanceEnergy_eq :
    resonanceEnergy p =
      let L := p.effectiveMass * p.rashbaVelocity ^ 2
      let Δ := |p.exchangeSplitting|
      if L ≤ Δ then 2 * Δ else (L + Δ) ^ 2 / (2 * L) := by
  let L := p.effectiveMass * p.rashbaVelocity ^ 2
  let Δ := |p.exchangeSplitting|
  change Δ - (if L ≤ Δ then -Δ else -(L ^ 2 + Δ ^ 2) / (2 * L)) =
    (if L ≤ Δ then 2 * Δ else (L + Δ) ^ 2 / (2 * L))
  by_cases hL : L ≤ Δ
  · rw [ite_eq_left hL, ite_eq_left hL]
    ring
  · have hpos : 0 < L := (abs_nonneg _).trans_lt (lt_of_not_ge hL)
    rw [ite_eq_right hL, ite_eq_right hL]
    field_simp [hpos.ne']
    ring

/-- The upper band has a state strictly below the Fermi level exactly above
the resonance energy, with energies measured from the lower-band bottom. -/
theorem exists_upperBandEnergy_lt_iff (hm : 0 < p.effectiveMass) (fermiEnergy : ℝ) :
    (∃ px py, bandEnergy p .upper px py - lowerBandMinimum p < fermiEnergy) ↔
      resonanceEnergy p < fermiEnergy := by
  have hEdge := isLeast_upperBandEnergy p hm
  constructor
  · rintro ⟨px, py, h⟩
    have hle := hEdge.2 ⟨(px, py), rfl⟩
    exact (sub_le_sub_right hle _).trans_lt h
  · intro h
    obtain ⟨⟨px, py⟩, hE⟩ := hEdge.1
    change bandEnergy p .upper px py = |p.exchangeSplitting| at hE
    exact ⟨px, py, by rw [hE]; exact h⟩

/-- The lower endpoint of the resonance window is two half-gaps below its upper edge. -/
theorem lowerBandEnergy_zero_sub_minimum :
    bandEnergy p .lower 0 0 - lowerBandMinimum p =
      resonanceEnergy p - 2 * |p.exchangeSplitting| := by
  simp [resonanceEnergy, bandEnergy, kineticEnergy, spinOrbitEnergy_zero_zero]
  ring

end
end QuantumTheory.Models.RashbaExchange
