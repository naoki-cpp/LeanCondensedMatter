import LeanCondensedMatter.QuantumTheory.Entropy
import LeanCondensedMatter.QuantumTheory.Gibbs.Eigenbasis

/-!
# Entropy in an energy eigenbasis

For a countable pure-point Gibbs state, absolute integrability of the energy series is enough to
make the entropy series absolutely summable. The resulting von Neumann entropy therefore satisfies
the Gibbs entropy identity without representing the potentially unbounded energy data by a
bounded observable.
-/

noncomputable section

namespace QuantumTheory

open ContinuousLinearMap

variable {ι H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- A countable pure-point Gibbs state with absolutely integrable energy has finite von Neumann
entropy and satisfies `S = β ⟨E⟩ + log Z`. -/
theorem vonNeumannEntropy_eigenbasisGibbsDensityOperator [Nonempty ι]
    (b : HilbertBasis ι ℂ H) (E : ι → ℝ) (β : ℝ)
    (hsum : EigenbasisGibbsSummable E β)
    (hint : EigenbasisGibbsEnergyIntegrable E β hsum) :
    have _hne : vonNeumannEntropy (eigenbasisGibbsDensityOperator b E β hsum) ≠ ⊤ :=
      (eigenbasisGibbsDensityOperator b E β hsum).vonNeumannEntropy_ne_top_of_hasSum_diagonal
      b _ (eigenbasisGibbsDensityOperator_apply_basis b E β hsum)
      (hasSum_negMulLog_eigenbasisGibbsProbability E β hsum hint)
    vonNeumannEntropy (eigenbasisGibbsDensityOperator b E β hsum) ≠ ⊤ ∧
      (vonNeumannEntropy (eigenbasisGibbsDensityOperator b E β hsum)).toReal =
        β * eigenbasisGibbsEnergyExpectation E β hsum hint +
          Real.log (eigenbasisPartitionFunction E β) := by
  intro hne
  exact (eigenbasisGibbsDensityOperator b E β hsum).vonNeumannEntropy_ne_top_and_toReal_eq_of_hasSum_diagonal
    b _ (eigenbasisGibbsDensityOperator_apply_basis b E β hsum)
    (hasSum_negMulLog_eigenbasisGibbsProbability E β hsum hint)

end QuantumTheory
