import LeanCondensedMatter.QuantumTheory.Gibbs.Boltzmann
import LeanCondensedMatter.Math.Analysis.Inequalities.Gibbs

/-!
# Gibbs variational principle and uniqueness for energy-level distributions

For diagonal competitors with finite absolute mean energy and finite entropy, the
real Helmholtz free energy at β > 0 is bounded below exactly when the partition sum
converges. In that case finite absolute mean energy implies finite entropy.
The Gibbs law is the unique minimizer if admissible. Otherwise the infimum is not attained.
-/

noncomputable section

namespace QuantumTheory

variable {ι : Type*}

/-- A normalized probability family on the domain of the real Helmholtz functional.
Entropy must be finite even when no Gibbs distribution exists. -/
structure GibbsVariationalDistribution (E : ι → ℝ) where
  /-- Probability assigned to each energy level. -/
  probability : ι → ℝ
  /-- Each probability is nonnegative. -/
  nonneg : ∀ i, 0 ≤ probability i
  /-- The probabilities are normalized to total mass one. -/
  hasSum_one : HasSum probability 1
  /-- The mean-energy series is absolutely summable. -/
  energyIntegrable : Summable fun i => ‖probability i * E i‖
  /-- The Shannon entropy series converges in ℝ. -/
  entropySummable : Summable fun i => Real.negMulLog (probability i)

namespace GibbsVariationalDistribution

/-- Shannon entropy when the entropy series converges. -/
noncomputable def entropy (p : GibbsVariationalDistribution E) : ℝ :=
  have _hs := p.entropySummable
  ∑' i, Real.negMulLog (p.probability i)

/-- Mean energy of a countable energy-level competitor. -/
noncomputable def energy (p : GibbsVariationalDistribution E) : ℝ :=
  have _hs := Summable.of_norm p.energyIntegrable
  ∑' i, p.probability i * E i

/-- Helmholtz free energy of a countable energy-level competitor at nonzero inverse temperature. -/
noncomputable def helmholtzFreeEnergy (p : GibbsVariationalDistribution E) (β : ℝ)
    (_hβ : β ≠ 0) : ℝ :=
  p.energy - (1 / β) * p.entropy

end GibbsVariationalDistribution

/-- Every normalized countable competitor with absolutely integrable energy has Helmholtz free
energy at least the energy-level Gibbs value. -/
theorem gibbsVariational_helmholtzFreeEnergy_le
    [Nonempty ι] (E : ι → ℝ) (β : ℝ) (hβ : 0 < β)
    (hsum : EigenbasisGibbsSummable E β) (p : GibbsVariationalDistribution E) :
    -(1 / β) * Real.log (eigenbasisPartitionFunction E β) ≤
      p.helmholtzFreeEnergy β hβ.ne' := by
  have hmain : p.entropy ≤ β * p.energy + Real.log (eigenbasisPartitionFunction E β) :=
    (Real.summable_negMulLog_and_tsum_le_gibbs p.probability
      (eigenbasisBoltzmannWeight E β) E β (eigenbasisPartitionFunction E β)
      p.nonneg p.hasSum_one (Summable.of_norm p.energyIntegrable)
      (eigenbasisBoltzmannWeight_summable E β hsum) le_rfl
      (eigenbasisBoltzmannWeight_pos E β) (eigenbasisPartitionFunction_pos E β hsum)
      (fun i => by simp [eigenbasisBoltzmannWeight])).2
  unfold GibbsVariationalDistribution.helmholtzFreeEnergy
  field_simp
  linarith

/-- The normalized energy-level Gibbs probabilities, bundled as an admissible variational competitor.
The explicit energy-integrability hypothesis is retained because state existence alone does not imply
finite mean energy. -/
noncomputable def gibbsEquilibriumDistribution [Nonempty ι]
    (E : ι → ℝ) (β : ℝ) (hsum : EigenbasisGibbsSummable E β)
    (hint : EigenbasisGibbsEnergyIntegrable E β hsum) :
    GibbsVariationalDistribution E where
  probability := eigenbasisGibbsProbability E β
  nonneg := eigenbasisGibbsProbability_nonneg E β
  hasSum_one := hasSum_eigenbasisGibbsProbability E β hsum
  energyIntegrable := hint
  entropySummable := (hasSum_negMulLog_eigenbasisGibbsProbability E β hsum hint).summable

/-- The normalized Gibbs equilibrium competitor carries the energy-level Gibbs probability. -/
@[simp]
theorem gibbsEquilibriumDistribution_probability [Nonempty ι]
    (E : ι → ℝ) (β : ℝ) (hsum : EigenbasisGibbsSummable E β)
    (hint : EigenbasisGibbsEnergyIntegrable E β hsum) (i : ι) :
    (gibbsEquilibriumDistribution E β hsum hint).probability i =
      eigenbasisGibbsProbability E β i := rfl

/-- Equality in the countable energy-level Helmholtz lower bound holds exactly when the competitor
probabilities are the normalized Gibbs probabilities. -/
theorem gibbsVariational_helmholtzFreeEnergy_eq_iff_probability_eq
    [Nonempty ι] (E : ι → ℝ) (β : ℝ) (hβ : 0 < β)
    (hsum : EigenbasisGibbsSummable E β) (p : GibbsVariationalDistribution E) :
    p.helmholtzFreeEnergy β hβ.ne' =
        -(1 / β) * Real.log (eigenbasisPartitionFunction E β) ↔
      ∀ i, p.probability i = eigenbasisGibbsProbability E β i := by
  have hZ := eigenbasisPartitionFunction_pos E β hsum
  have hcore := Real.tsum_negMulLog_eq_gibbs_iff p.probability
    (eigenbasisBoltzmannWeight E β) E β (eigenbasisPartitionFunction E β)
    p.nonneg p.hasSum_one (Summable.of_norm p.energyIntegrable)
    (eigenbasisBoltzmannWeight_summable E β hsum) le_rfl
    (eigenbasisBoltzmannWeight_pos E β) hZ
    (fun i => by simp [eigenbasisBoltzmannWeight])
  calc
    _ ↔ p.entropy = β * p.energy + Real.log (eigenbasisPartitionFunction E β) :=
      helmholtzFreeEnergy_eq_iff_entropy_eq hβ.ne' hZ
    _ ↔ _ := by
      refine hcore.trans ?_
      have hprob (i : ι) : eigenbasisGibbsProbability E β i =
          eigenbasisBoltzmannWeight E β i / eigenbasisPartitionFunction E β := by
        rw [eigenbasisGibbsProbability_eq E β hsum, div_eq_inv_mul]
      constructor
      · intro h i
        rw [hprob]
        exact (h.2 i).1
      · intro h
        refine ⟨rfl, fun i => ⟨(h i).trans (hprob i), ?_⟩⟩
        simp [eigenbasisBoltzmannWeight]

/-- The Gibbs competitor attains the countable energy-level Helmholtz lower bound. -/
theorem gibbsEquilibriumDistribution_helmholtzFreeEnergy_eq
    [Nonempty ι] (E : ι → ℝ) (β : ℝ) (hβ : 0 < β)
    (hsum : EigenbasisGibbsSummable E β)
    (hint : EigenbasisGibbsEnergyIntegrable E β hsum) :
    (gibbsEquilibriumDistribution E β hsum hint).helmholtzFreeEnergy β hβ.ne' =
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
    (hint : EigenbasisGibbsEnergyIntegrable E β hsum)
    (p : GibbsVariationalDistribution E) :
    p.helmholtzFreeEnergy β hβ.ne' =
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

/-! ## Sharpness and attainment

The finite-support construction parallels Shirokov, arXiv:quant-ph/0510073,
Proposition 1a, (8)–(10). Here β stays fixed: we minimize free energy rather
than maximize entropy at a prescribed energy. -/

private theorem sum_boltzmannWeight_le_of_lowerBound (E : ι → ℝ) (β : ℝ) (hβ : 0 < β)
    {c : ℝ} (hc : c ∈ lowerBounds (Set.range fun p : GibbsVariationalDistribution E =>
      p.helmholtzFreeEnergy β hβ.ne')) (s : Finset ι) :
    ∑ i ∈ s, eigenbasisBoltzmannWeight E β i ≤ Real.exp (-β * c) := by
  classical
  by_cases hs : s.Nonempty
  · letI := hs.to_subtype
    let e : s → ℝ := fun i => E i
    have hZ := eigenbasisPartitionFunction_pos e β (eigenbasisGibbsSummable_of_finite e β)
    let g := gibbsEquilibriumDistribution e β (eigenbasisGibbsSummable_of_finite e β)
      (by exact Summable.of_finite)
    let p : ι → ℝ := fun i => if h : i ∈ s then g.probability ⟨i, h⟩ else 0
    have pin (i : s) : p i = g.probability i := dite_eq_left i.property
    have pout (i : ι) (hi : i ∉ s) : p i = 0 := dite_eq_right hi
    let q : GibbsVariationalDistribution E := {
      probability := p
      nonneg := fun i => by
        unfold p
        split
        · exact g.nonneg _
        · exact le_rfl
      hasSum_one := (hasSum_subtype_iff_of_support_subset (s := (s : Set ι))
        (f := p) (fun i hi => by_contra fun h => hi (pout i h))).mp
          (g.hasSum_one.congr_fun pin)
      energyIntegrable := summable_of_ne_finset_zero (s := s) fun i hi => by simp [pout i hi]
      entropySummable := summable_of_ne_finset_zero (s := s) fun i hi => by simp [pout i hi] }
    have _he : Summable fun i => p i * E i := Summable.of_norm q.energyIntegrable
    have _hs : Summable fun i => Real.negMulLog (p i) := q.entropySummable
    have _hge : Summable fun i : s => g.probability i * E i := Summable.of_norm g.energyIntegrable
    have _hgs := g.entropySummable
    have heq : q.helmholtzFreeEnergy β hβ.ne' = g.helmholtzFreeEnergy β hβ.ne' := by
      unfold GibbsVariationalDistribution.helmholtzFreeEnergy
        GibbsVariationalDistribution.energy GibbsVariationalDistribution.entropy
      simp only [q, e]
      rw [tsum_eq_sum (s := s) (fun i hi => by simp [pout i hi]),
        tsum_eq_sum (s := s) (fun i hi => by simp [pout i hi]),
        ← s.tsum_subtype (fun i => p i * E i), ← s.tsum_subtype (fun i => Real.negMulLog (p i))]
      simp only [pin]
    have h : c ≤ g.helmholtzFreeEnergy β hβ.ne' := hc ⟨q, heq⟩
    rw [show g.helmholtzFreeEnergy β hβ.ne' = -(1 / β) * Real.log
      (eigenbasisPartitionFunction e β) from
      gibbsEquilibriumDistribution_helmholtzFreeEnergy_eq e β hβ _ _] at h
    rw [← s.tsum_subtype (eigenbasisBoltzmannWeight E β)]
    change eigenbasisPartitionFunction e β ≤ _
    apply (Real.log_le_iff_le_exp hZ).mp
    field_simp at h
    linarith
  · rw [Finset.not_nonempty_iff_eq_empty.mp hs, Finset.sum_empty]
    exact (Real.exp_pos _).le

/-- The Gibbs value is the sharp lower bound even when its Gibbs distribution
has infinite mean energy and so is not an admissible competitor. -/
theorem isGLB_range_helmholtzFreeEnergy [Nonempty ι] (E : ι → ℝ) (β : ℝ) (hβ : 0 < β)
    (hsum : EigenbasisGibbsSummable E β) :
    IsGLB (Set.range fun p : GibbsVariationalDistribution E => p.helmholtzFreeEnergy β hβ.ne')
      (-(1 / β) * Real.log (eigenbasisPartitionFunction E β)) := by
  constructor
  · rintro _ ⟨p, rfl⟩
    exact gibbsVariational_helmholtzFreeEnergy_le E β hβ hsum p
  · intro c hc
    have h := (Real.log_le_iff_le_exp (eigenbasisPartitionFunction_pos E β hsum)).mpr
      ((eigenbasisBoltzmannWeight_summable E β hsum).tsum_le_of_sum_le
        (sum_boltzmannWeight_le_of_lowerBound E β hβ hc))
    field_simp
    linarith

/-- A divergent partition sum precludes a lower bound already on finite supports,
where no convention for an infinite entropy enters the comparison. -/
theorem bddBelow_range_helmholtzFreeEnergy_iff [Nonempty ι] (E : ι → ℝ) (β : ℝ) (hβ : 0 < β) :
    BddBelow (Set.range fun p : GibbsVariationalDistribution E => p.helmholtzFreeEnergy β hβ.ne') ↔
      EigenbasisGibbsSummable E β := by
  constructor
  · rintro ⟨c, hc⟩
    exact (summable_of_sum_le (eigenbasisBoltzmannWeight_nonneg E β)
      (sum_boltzmannWeight_le_of_lowerBound E β hβ hc)).norm
  · exact fun h => (isGLB_range_helmholtzFreeEnergy E β hβ h).bddBelow

/-- There is a minimum exactly when the Gibbs law exists and has finite absolute
mean energy. The first condition alone guarantees only a finite infimum. -/
theorem exists_isLeast_range_helmholtzFreeEnergy_iff [Nonempty ι]
    (E : ι → ℝ) (β : ℝ) (hβ : 0 < β) :
    (∃ m, IsLeast (Set.range fun p : GibbsVariationalDistribution E =>
      p.helmholtzFreeEnergy β hβ.ne') m) ↔
      ∃ hs : EigenbasisGibbsSummable E β, EigenbasisGibbsEnergyIntegrable E β hs := by
  constructor
  · rintro ⟨m, hm⟩
    have hs := (bddBelow_range_helmholtzFreeEnergy_iff E β hβ).mp hm.bddBelow
    obtain ⟨p, hp⟩ := hm.1
    have heq := hp.trans (hm.isGLB.unique (isGLB_range_helmholtzFreeEnergy E β hβ hs))
    have hw := (gibbsVariational_helmholtzFreeEnergy_eq_iff_probability_eq E β hβ hs p).mp heq
    exact ⟨hs, p.energyIntegrable.congr fun i => by rw [hw]⟩
  · rintro ⟨hs, hi⟩
    exact ⟨_, (isGLB_range_helmholtzFreeEnergy E β hβ hs).isLeast
      ⟨_, gibbsEquilibriumDistribution_helmholtzFreeEnergy_eq E β hβ hs hi⟩⟩

end QuantumTheory
