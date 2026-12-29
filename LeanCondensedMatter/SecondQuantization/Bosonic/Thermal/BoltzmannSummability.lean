import LeanCondensedMatter.SecondQuantization.Bosonic.Thermal.PartitionFunction
import LeanCondensedMatter.QuantumTheory.Gibbs.Boltzmann
import LeanCondensedMatter.SecondQuantization.Common.Thermal.PartitionFunction

set_option linter.style.header false

/-!
# Grand-canonical summability for free bosons

The free Gibbs sum converges exactly when the one-particle weights are summable and
every mode has strictly positive scaled energy. The grand-canonical criterion uses
energies shifted by the chemical potential.
-/

namespace SecondQuantization
namespace Bosonic

open QuantumTheory

noncomputable section

variable {Mode : Type*}

/-- Grand-canonical convergence includes the one-particle summability condition;
positive gaps alone do not suffice for an infinite mode set. -/
theorem eigenbasisGibbsSummable_grandCanonicalEnergy_iff
    (ε : Mode → ℝ) (β μ : ℝ) :
    EigenbasisGibbsSummable
      (Common.grandCanonicalEnergy (Config := Occupation Mode) ε μ) β ↔
      (∀ i, 0 < β * (ε i - μ)) ∧ EigenbasisGibbsSummable (fun i => ε i - μ) β := by
  rw [Common.grandCanonicalGibbsSummable_iff_shifted]
  exact eigenbasisGibbsSummable_freeEigenvalue_iff (fun i => ε i - μ) β

variable [Finite Mode]

/-- For finite modes and positive inverse temperature, the chemical potential must
lie strictly below every energy, including degenerate levels. -/
theorem eigenbasisGibbsSummable_grandCanonicalEnergy_iff_of_finite
    (ε : Mode → ℝ) (β μ : ℝ) (hβ : 0 < β) :
    EigenbasisGibbsSummable
      (Common.grandCanonicalEnergy (Config := Occupation Mode) ε μ) β ↔ ∀ i, μ < ε i := by
  simp only [eigenbasisGibbsSummable_grandCanonicalEnergy_iff, eigenbasisGibbsSummable_of_finite,
    and_true, mul_pos_iff_of_pos_left hβ, sub_pos]

end
end Bosonic
end SecondQuantization
