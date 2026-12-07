import LeanCondensedMatter.QuantumTheory.Entropy.Diagonal
import LeanCondensedMatter.QuantumTheory.Gibbs.EigenbasisExpectation

/-!
# Entropy and free energy in an energy eigenbasis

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
    (hint : EigenbasisGibbsEnergyIntegrable E β) :
    vonNeumannEntropy (eigenbasisGibbsDensityOperator b E β hsum) ≠ ⊤ ∧
      (vonNeumannEntropy (eigenbasisGibbsDensityOperator b E β hsum)).toReal =
        β * eigenbasisGibbsEnergyExpectation E β +
          Real.log (eigenbasisPartitionFunction E β) := by
  let ρ := eigenbasisGibbsDensityOperator b E β hsum
  let p := eigenbasisGibbsProbability E β
  let Z := eigenbasisPartitionFunction E β
  have hρ : ∀ i, ρ.op (b i) = (p i : ℂ) • b i := by
    intro i
    simpa [ρ, p] using eigenbasisGibbsDensityOperator_apply_basis b E β hsum i
  change vonNeumannEntropy ρ ≠ ⊤ ∧
    (vonNeumannEntropy ρ).toReal =
      β * eigenbasisGibbsEnergyExpectation E β + Real.log Z
  exact ρ.vonNeumannEntropy_ne_top_and_toReal_eq_of_hasSum_diagonal
    b p hρ (hasSum_negMulLog_eigenbasisGibbsProbability E β hsum hint)

/-- For nonzero inverse temperature, the countable pure-point Gibbs state satisfies the exact
Helmholtz free-energy identity. -/
theorem eigenbasisGibbs_helmholtzFreeEnergy_eq [Nonempty ι]
    (b : HilbertBasis ι ℂ H) (E : ι → ℝ) (β : ℝ) (hβ : β ≠ 0)
    (hsum : EigenbasisGibbsSummable E β)
    (hint : EigenbasisGibbsEnergyIntegrable E β) :
    eigenbasisGibbsEnergyExpectation E β -
        (1 / β) * (vonNeumannEntropy
          (eigenbasisGibbsDensityOperator b E β hsum)).toReal =
      -(1 / β) * Real.log (eigenbasisPartitionFunction E β) := by
  rw [(vonNeumannEntropy_eigenbasisGibbsDensityOperator b E β hsum hint).2]
  field_simp [hβ]
  ring

end QuantumTheory
