import LeanCondensedMatter.SecondQuantization.Common.Algebra.OccupationBasis
import LeanCondensedMatter.QuantumTheory.Gibbs.Boltzmann

set_option linter.style.header false

/-!
# Fixed-number partition sums

The scalar Boltzmann sum in the sharp-number sector supplies the normalization
of its Gibbs state without requiring an operator realization.
-/

namespace SecondQuantization.Common

open QuantumTheory

variable {Mode Config : Type*} [OccupationBasis Mode Config]

/-- The free canonical partition function over configurations with exactly `N` particles.
Finiteness of this sum is a separate hypothesis when constructing a state. -/
noncomputable def canonicalPartitionFunction
    (ε : Mode → ℝ) (β : ℝ) (N : ℕ) : ℝ :=
  eigenbasisPartitionFunction
    (fun n : ParticleNumberSector Mode Config N => occupationEnergy ε n.val) β

/-- The zero-particle canonical partition function is one, even for an empty mode set. -/
@[simp]
theorem canonicalPartitionFunction_zero (ε : Mode → ℝ) (β : ℝ) :
    canonicalPartitionFunction (Config := Config) ε β 0 = 1 := by
  classical
  let vacuum : ParticleNumberSector Mode Config 0 :=
    ⟨OccupationBasis.vacuum (Mode := Mode) (Config := Config), particleNumber_vacuum⟩
  unfold canonicalPartitionFunction eigenbasisPartitionFunction
  rw [tsum_eq_single vacuum]
  · simp [vacuum, eigenbasisBoltzmannWeight]
  · intro n hn
    exfalso
    apply hn
    apply Subtype.ext
    apply OccupationBasis.ext (Mode := Mode)
    intro i
    rw [OccupationBasis.occupation_vacuum]
    by_contra hi
    have h := Finset.single_le_sum (fun j _ =>
      Nat.zero_le (OccupationBasis.occupation n.val j))
      ((OccupationBasis.mem_support_iff n.val i).mpr hi)
    exact hi (Nat.eq_zero_of_le_zero (h.trans_eq n.property))

/-- Summable canonical Boltzmann weights give a strictly positive partition function
whenever the fixed-number sector is nonempty. -/
theorem canonicalPartitionFunction_pos
    (ε : Mode → ℝ) (β : ℝ) (N : ℕ)
    [Nonempty (ParticleNumberSector Mode Config N)]
    (hsum : EigenbasisGibbsSummable
      (fun n : ParticleNumberSector Mode Config N => occupationEnergy ε n.val) β) :
    0 < canonicalPartitionFunction (Config := Config) ε β N := by
  exact eigenbasisPartitionFunction_pos
    (fun n : ParticleNumberSector Mode Config N => occupationEnergy ε n.val) β hsum

end SecondQuantization.Common
