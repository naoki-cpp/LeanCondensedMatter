import LeanCondensedMatter.QuantumTheory.Gibbs.Boltzmann
import LeanCondensedMatter.Math.Analysis.Inequalities.Gibbs

/-!
# Gibbs variational principle and uniqueness for energy-level distributions

This file proves the diagonal/classical variational principle directly from countable probability
weights. A competing distribution carries normalization and absolute energy integrability; finite
entropy is derived from the countable Gibbs bound rather than assumed separately. No bounded
observable is introduced for potentially unbounded energy data. The normalized Gibbs probabilities
are admissible under the explicit energy-integrability hypothesis, and equality holds exactly
for this equilibrium distribution.
-/

noncomputable section

namespace QuantumTheory

variable {ι : Type*}

/-- A normalized countable probability family with absolutely integrable energy against the
supplied energy-level family. Finite Shannon entropy follows from the Gibbs bound. -/
structure GibbsVariationalDistribution (E : ι → ℝ) where
  /-- Probability assigned to each energy level. -/
  probability : ι → ℝ
  /-- Each probability is nonnegative. -/
  nonneg : ∀ i, 0 ≤ probability i
  /-- The probabilities are normalized to total mass one. -/
  hasSum_one : HasSum probability 1
  /-- The mean-energy series is absolutely summable. -/
  energyIntegrable : Summable fun i => ‖probability i * E i‖

namespace GibbsVariationalDistribution

/-- Shannon entropy of a countable energy-level competitor. -/
noncomputable def entropy (p : GibbsVariationalDistribution E) : ℝ :=
  ∑' i, Real.negMulLog (p.probability i)

/-- Mean energy of a countable energy-level competitor. -/
noncomputable def energy (p : GibbsVariationalDistribution E) : ℝ :=
  ∑' i, p.probability i * E i

/-- Helmholtz free energy of a countable energy-level competitor. -/
noncomputable def helmholtzFreeEnergy (p : GibbsVariationalDistribution E) (β : ℝ) : ℝ :=
  p.energy - (1 / β) * p.entropy

end GibbsVariationalDistribution

/-- Every normalized countable competitor with absolutely integrable energy has Helmholtz free
energy at least the energy-level Gibbs value; finite entropy is derived from Gibbs summability. -/
theorem gibbsVariational_helmholtzFreeEnergy_le
    [Nonempty ι] (E : ι → ℝ) (β : ℝ) (hβ : 0 < β)
    (hsum : EigenbasisGibbsSummable E β) (p : GibbsVariationalDistribution E) :
    -(1 / β) * Real.log (eigenbasisPartitionFunction E β) ≤
      p.helmholtzFreeEnergy β := by
  let Z := eigenbasisPartitionFunction E β
  let q := eigenbasisBoltzmannWeight E β
  have hZpos : 0 < Z := by
    simpa [Z] using eigenbasisPartitionFunction_pos E β hsum
  have hqsum : Summable q := by
    simpa [q] using eigenbasisBoltzmannWeight_summable E β hsum
  have hqsum_le : ∑' i, q i ≤ Z := by
    rfl
  have hEnergy : Summable fun i => p.probability i * E i :=
    Summable.of_norm p.energyIntegrable
  have hlog : ∀ i, -Real.log (q i) ≤ β * E i := by
    intro i
    exact le_of_eq (by simp [q, eigenbasisBoltzmannWeight])
  obtain ⟨-, hmain'⟩ :=
    Real.summable_negMulLog_and_tsum_le_gibbs
      p.probability q E β Z p.nonneg p.hasSum_one hEnergy
      hqsum hqsum_le (fun i => eigenbasisBoltzmannWeight_pos E β i) hZpos hlog
  have hmain : p.entropy ≤ β * p.energy + Real.log Z := by
    simpa [GibbsVariationalDistribution.entropy, GibbsVariationalDistribution.energy] using hmain'
  have hβinv : 0 < 1 / β := by positivity
  have hmul := mul_le_mul_of_nonneg_left hmain hβinv.le
  have hcancel : (1 / β) * (β * p.energy) = p.energy := by
    field_simp
  rw [mul_add, hcancel] at hmul
  change -(1 / β) * Real.log Z ≤
    p.energy - (1 / β) * p.entropy
  linarith

/-- The normalized energy-level Gibbs probabilities, bundled as an admissible variational competitor.
The explicit energy-integrability hypothesis is retained because state existence alone does not imply
finite mean energy. -/
noncomputable def gibbsEquilibriumDistribution [Nonempty ι]
    (E : ι → ℝ) (β : ℝ) (hsum : EigenbasisGibbsSummable E β)
    (hint : EigenbasisGibbsEnergyIntegrable E β) :
    GibbsVariationalDistribution E where
  probability := eigenbasisGibbsProbability E β
  nonneg := eigenbasisGibbsProbability_nonneg E β
  hasSum_one := hasSum_eigenbasisGibbsProbability E β hsum
  energyIntegrable := hint

/-- The normalized Gibbs equilibrium competitor carries the energy-level Gibbs probability. -/
@[simp]
theorem gibbsEquilibriumDistribution_probability [Nonempty ι]
    (E : ι → ℝ) (β : ℝ) (hsum : EigenbasisGibbsSummable E β)
    (hint : EigenbasisGibbsEnergyIntegrable E β) (i : ι) :
    (gibbsEquilibriumDistribution E β hsum hint).probability i =
      eigenbasisGibbsProbability E β i := rfl

private theorem gibbsVariational_entropy_eq_iff
    [Nonempty ι] (E : ι → ℝ) (β : ℝ)
    (hsum : EigenbasisGibbsSummable E β) (p : GibbsVariationalDistribution E) :
    p.entropy = β * p.energy + Real.log (eigenbasisPartitionFunction E β) ↔
      ∀ i, p.probability i = eigenbasisGibbsProbability E β i := by
  let Z := eigenbasisPartitionFunction E β
  let q := eigenbasisBoltzmannWeight E β
  have hZpos : 0 < Z := by
    simpa [Z] using eigenbasisPartitionFunction_pos E β hsum
  have hqsum : Summable q := by
    simpa [q] using eigenbasisBoltzmannWeight_summable E β hsum
  have hEnergy : Summable fun i => p.probability i * E i :=
    Summable.of_norm p.energyIntegrable
  have hlog : ∀ i, -Real.log (q i) ≤ β * E i := by
    intro i
    exact le_of_eq (by simp [q, eigenbasisBoltzmannWeight])
  have hcore := Real.tsum_negMulLog_eq_gibbs_iff
    p.probability q E β Z p.nonneg p.hasSum_one hEnergy hqsum (by rfl)
    (fun i => eigenbasisBoltzmannWeight_pos E β i) hZpos hlog
  change (∑' i, Real.negMulLog (p.probability i)) =
      β * (∑' i, p.probability i * E i) + Real.log Z ↔ _
  rw [hcore]
  constructor
  · rintro ⟨_, hterm⟩ i
    simpa [q, Z, eigenbasisGibbsProbability, div_eq_mul_inv, mul_comm] using (hterm i).1
  · intro hp
    refine ⟨rfl, fun i => ⟨?_, ?_⟩⟩
    · simpa [q, Z, eigenbasisGibbsProbability, div_eq_mul_inv, mul_comm] using hp i
    · simp [q, eigenbasisBoltzmannWeight]

/-- Equality in the countable energy-level Helmholtz lower bound holds exactly when the competitor
probabilities are the normalized Gibbs probabilities. -/
theorem gibbsVariational_helmholtzFreeEnergy_eq_iff_probability_eq
    [Nonempty ι] (E : ι → ℝ) (β : ℝ) (hβ : 0 < β)
    (hsum : EigenbasisGibbsSummable E β) (p : GibbsVariationalDistribution E) :
    p.helmholtzFreeEnergy β =
        -(1 / β) * Real.log (eigenbasisPartitionFunction E β) ↔
      ∀ i, p.probability i = eigenbasisGibbsProbability E β i := by
  have hβne : β ≠ 0 := ne_of_gt hβ
  have hcore := gibbsVariational_entropy_eq_iff E β hsum p
  constructor
  · intro hfree
    apply hcore.mp
    have hfree' := hfree
    change p.energy - (1 / β) * p.entropy =
      -(1 / β) * Real.log (eigenbasisPartitionFunction E β) at hfree'
    field_simp [hβne] at hfree'
    linarith
  · intro hp
    have hentropy := hcore.mpr hp
    change p.energy - (1 / β) * p.entropy =
      -(1 / β) * Real.log (eigenbasisPartitionFunction E β)
    field_simp [hβne]
    linarith

/-- The Gibbs competitor attains the countable energy-level Helmholtz lower bound. -/
theorem gibbsEquilibriumDistribution_helmholtzFreeEnergy_eq
    [Nonempty ι] (E : ι → ℝ) (β : ℝ) (hβ : 0 < β)
    (hsum : EigenbasisGibbsSummable E β)
    (hint : EigenbasisGibbsEnergyIntegrable E β) :
    (gibbsEquilibriumDistribution E β hsum hint).helmholtzFreeEnergy β =
      -(1 / β) * Real.log (eigenbasisPartitionFunction E β) := by
  apply (gibbsVariational_helmholtzFreeEnergy_eq_iff_probability_eq
    E β hβ hsum (gibbsEquilibriumDistribution E β hsum hint)).2
  intro i
  rfl

/-- The equilibrium Gibbs distribution is the unique equality case of the countable
Helmholtz variational principle. -/
theorem gibbsVariational_helmholtzFreeEnergy_eq_iff_eq_equilibrium
    [Nonempty ι] (E : ι → ℝ) (β : ℝ) (hβ : 0 < β)
    (hsum : EigenbasisGibbsSummable E β)
    (hint : EigenbasisGibbsEnergyIntegrable E β)
    (p : GibbsVariationalDistribution E) :
    p.helmholtzFreeEnergy β =
        -(1 / β) * Real.log (eigenbasisPartitionFunction E β) ↔
      p = gibbsEquilibriumDistribution E β hsum hint := by
  constructor
  · intro hfree
    have hprob : p.probability =
        (gibbsEquilibriumDistribution E β hsum hint).probability := by
      funext i
      exact (gibbsVariational_helmholtzFreeEnergy_eq_iff_probability_eq
        E β hβ hsum p).mp hfree i
    cases p
    cases hprob
    rfl
  · rintro rfl
    exact gibbsEquilibriumDistribution_helmholtzFreeEnergy_eq E β hβ hsum hint

end QuantumTheory
