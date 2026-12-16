import LeanCondensedMatter.SecondQuantization.Common.Algebra.OccupationBasis
import LeanCondensedMatter.QuantumTheory.Gibbs.Boltzmann

set_option linter.style.header false

/-!
# Canonical and grand-canonical partition functions

The canonical sum is restricted to a fixed particle number. The grand partition sum
uses all configurations with energy `E(n) - μ N(n)`. Neither needs a Hilbert space.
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

/-- Free grand-canonical energy for chemical potential `μ`: `E(n) - μ N(n)`. -/
noncomputable def grandCanonicalEnergy
    (ε : Mode → ℝ) (μ : ℝ) (n : Config) : ℝ :=
  occupationEnergy ε n - μ * (particleNumber (Mode := Mode) n : ℝ)

/-- Shifting each one-particle energy by `-μ` is exactly the
grand-canonical energy correction. -/
theorem grandCanonicalEnergy_eq_shifted
    (ε : Mode → ℝ) (μ : ℝ) (n : Config) :
    grandCanonicalEnergy ε μ n =
      occupationEnergy (fun i => ε i - μ) n := by
  exact (occupationEnergy_sub_const ε μ n).symm

/-- The grand-canonical energy of the occupation vacuum is zero. -/
@[simp]
theorem grandCanonicalEnergy_vacuum (ε : Mode → ℝ) (μ : ℝ) :
    grandCanonicalEnergy ε μ
      (OccupationBasis.vacuum (Mode := Mode) (Config := Config)) = 0 := by
  simp [grandCanonicalEnergy]

/-- The grand partition function sums over all occupation configurations. -/
noncomputable def grandCanonicalPartitionFunction
    (ε : Mode → ℝ) (β μ : ℝ) : ℝ :=
  eigenbasisPartitionFunction (grandCanonicalEnergy (Config := Config) ε μ) β

/-- The grand partition sum equals the generic occupation partition sum
evaluated at shifted one-particle energies. -/
theorem grandCanonicalPartitionFunction_eq_shifted
    (ε : Mode → ℝ) (β μ : ℝ) :
    grandCanonicalPartitionFunction (Config := Config) ε β μ =
      eigenbasisPartitionFunction
        (occupationEnergy (Config := Config) (fun i => ε i - μ)) β := by
  unfold grandCanonicalPartitionFunction
  rw [funext (grandCanonicalEnergy_eq_shifted (Config := Config) ε μ)]

/-- Grand-canonical Boltzmann summability is equivalent to summability
for shifted one-particle energies. -/
theorem grandCanonicalGibbsSummable_iff_shifted
    (ε : Mode → ℝ) (β μ : ℝ) :
    EigenbasisGibbsSummable (grandCanonicalEnergy (Config := Config) ε μ) β ↔
      EigenbasisGibbsSummable
        (occupationEnergy (Config := Config) (fun i => ε i - μ)) β := by
  rw [funext (grandCanonicalEnergy_eq_shifted (Config := Config) ε μ)]

/-- Summable grand-canonical Boltzmann weights have a strictly positive
partition function. The vacuum ensures the occupation type is nonempty. -/
theorem grandCanonicalPartitionFunction_pos
    (ε : Mode → ℝ) (β μ : ℝ)
    (hsum : EigenbasisGibbsSummable (grandCanonicalEnergy (Config := Config) ε μ) β) :
    0 < grandCanonicalPartitionFunction (Config := Config) ε β μ := by
  let : Nonempty Config :=
    ⟨OccupationBasis.vacuum (Mode := Mode) (Config := Config)⟩
  exact eigenbasisPartitionFunction_pos
    (grandCanonicalEnergy (Config := Config) ε μ) β hsum

/-- Simultaneous energy-reference and chemical-potential shifts leave the
grand-canonical generator unchanged as a function on all occupations. -/
theorem grandCanonicalEnergy_shift_eq
    (ε : Mode → ℝ) (μ C : ℝ) :
    grandCanonicalEnergy (Config := Config) (fun i => ε i + C) (μ + C) =
      grandCanonicalEnergy (Config := Config) ε μ := by
  funext n
  rw [grandCanonicalEnergy_eq_shifted, grandCanonicalEnergy_eq_shifted]
  congr 1
  funext i
  ring

/-- Shifting one-particle energies and chemical potential by the same
constant leaves the grand partition function invariant. -/
theorem grandCanonicalPartitionFunction_shift_invariant
    (ε : Mode → ℝ) (β μ C : ℝ) :
    grandCanonicalPartitionFunction (Config := Config) (fun i => ε i + C) β (μ + C) =
      grandCanonicalPartitionFunction (Config := Config) ε β μ := by
  unfold grandCanonicalPartitionFunction
  rw [grandCanonicalEnergy_shift_eq]

/-- Existence of the full-Fock grand-canonical Gibbs state is independent of
the common energy origin for the spectrum and chemical potential. -/
theorem grandCanonicalGibbsSummable_shift_iff
    (ε : Mode → ℝ) (β μ C : ℝ) :
    EigenbasisGibbsSummable
        (grandCanonicalEnergy (Config := Config) (fun i => ε i + C) (μ + C)) β ↔
      EigenbasisGibbsSummable (grandCanonicalEnergy (Config := Config) ε μ) β := by
  rw [grandCanonicalEnergy_shift_eq]

end SecondQuantization.Common
