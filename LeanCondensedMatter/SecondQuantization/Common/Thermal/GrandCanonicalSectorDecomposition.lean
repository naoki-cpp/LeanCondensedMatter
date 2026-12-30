import LeanCondensedMatter.SecondQuantization.Common.Thermal.PartitionFunction

set_option linter.style.header false

/-!
# Grand-canonical scalar data on sharp-number sectors

For fugacity `z = exp (β μ)`, the grand partition function is `Ξ = ∑' N, z^N Z_N`.
The probability of particle number `N` is `z^N Z_N / Ξ`; conditional on a nonempty
sector the distribution is canonical. See Princeton PHY 511, Week 5, Lecture 10,
Eqs. (2), (9)–(12), and the first sum in (35). Summability justifies grouping
by particle number; empty sectors contribute zero. No finite-mode or CCR/CAR
hypothesis or fugacity differentiation is needed.
-/

namespace SecondQuantization
namespace Common

open QuantumTheory

noncomputable section

variable {Mode Config : Type*} [OccupationBasis Mode Config]

/-- Each canonical Boltzmann weight in the `N`-particle sector acquires the
`N`th power of the fugacity in the grand-canonical ensemble. -/
theorem grandCanonicalBoltzmannWeight_of_sector
    (ε : Mode → ℝ) (β μ : ℝ) (N : ℕ)
    (n : ParticleNumberSector Mode Config N) :
    eigenbasisBoltzmannWeight (grandCanonicalEnergy ε μ) β n.val =
      Real.exp (β * μ) ^ N *
        eigenbasisBoltzmannWeight
          (fun m : ParticleNumberSector Mode Config N => occupationEnergy ε m.val) β n := by
  simp only [eigenbasisBoltzmannWeight, grandCanonicalEnergy, n.property]
  rw [← Real.exp_nat_mul, ← Real.exp_add]
  congr 1
  ring

/-- Restricting a summable grand-canonical family to a sector and cancelling
`z^N ≠ 0` gives canonical summability even for infinite or empty sectors. -/
theorem canonicalGibbsSummable_of_grandCanonical
    (ε : Mode → ℝ) (β μ : ℝ) (N : ℕ)
    (hsum : EigenbasisGibbsSummable
      (grandCanonicalEnergy (Config := Config) ε μ) β) :
    EigenbasisGibbsSummable
      (fun n : ParticleNumberSector Mode Config N => occupationEnergy ε n.val) β := by
  have h : Summable (fun n : ParticleNumberSector Mode Config N =>
      eigenbasisBoltzmannWeight (grandCanonicalEnergy ε μ) β n.val) :=
    (eigenbasisBoltzmannWeight_summable _ _ hsum).comp_injective Subtype.val_injective
  simp_rw [grandCanonicalBoltzmannWeight_of_sector] at h
  exact ((summable_mul_left_iff (pow_ne_zero N (Real.exp_pos _).ne')).mp h).norm

/-- Probability assigned by the grand-canonical distribution to the
fixed-particle-number sector. It can be zero when the sector is empty. -/
noncomputable def grandCanonicalSectorProbability
    (ε : Mode → ℝ) (β μ : ℝ) (hsum : EigenbasisGibbsSummable
      (grandCanonicalEnergy (Config := Config) ε μ) β) (N : ℕ) : ℝ :=
  have _hZ := (grandCanonicalPartitionFunction_pos ε β μ hsum).ne'
  Real.exp (β * μ) ^ N *
    canonicalPartitionFunction (Config := Config) ε β N
        (canonicalGibbsSummable_of_grandCanonical ε β μ N hsum) /
      grandCanonicalPartitionFunction (Config := Config) ε β μ

/-- Every nonempty fixed-number sector has strictly positive probability under a
summable grand-canonical Gibbs distribution. Empty sectors are handled separately. -/
theorem grandCanonicalSectorProbability_pos
    (ε : Mode → ℝ) (β μ : ℝ) (N : ℕ)
    [Nonempty (ParticleNumberSector Mode Config N)]
    (hsum : EigenbasisGibbsSummable
      (grandCanonicalEnergy (Config := Config) ε μ) β) :
    0 < grandCanonicalSectorProbability (Config := Config) ε β μ hsum N := by
  have _hZ := (grandCanonicalPartitionFunction_pos ε β μ hsum).ne'
  unfold grandCanonicalSectorProbability
  exact div_pos
    (mul_pos (pow_pos (Real.exp_pos _) N)
      (canonicalPartitionFunction_pos ε β N
        (canonicalGibbsSummable_of_grandCanonical ε β μ N hsum)))
    (grandCanonicalPartitionFunction_pos ε β μ hsum)

/-- Conditioning the grand-canonical occupation probability on a nonempty
sharp-number sector gives its canonical Gibbs occupation probability. -/
theorem grandCanonicalGibbsProbability_of_sector
    (ε : Mode → ℝ) (β μ : ℝ) (N : ℕ)
    (hsum : EigenbasisGibbsSummable
      (grandCanonicalEnergy (Config := Config) ε μ) β)
    (n : ParticleNumberSector Mode Config N) :
    eigenbasisGibbsProbability (grandCanonicalEnergy ε μ) β n.val =
      grandCanonicalSectorProbability (Config := Config) ε β μ hsum N *
        eigenbasisGibbsProbability
          (fun m : ParticleNumberSector Mode Config N => occupationEnergy ε m.val) β n
          (canonicalGibbsSummable_of_grandCanonical ε β μ N hsum) := by
  let : Nonempty (ParticleNumberSector Mode Config N) := ⟨n⟩
  have hZN := (canonicalPartitionFunction_pos ε β N
    (canonicalGibbsSummable_of_grandCanonical ε β μ N hsum)).ne'
  have _hZ := (grandCanonicalPartitionFunction_pos ε β μ hsum).ne'
  letI : Nonempty Config := ⟨n.val⟩
  have _hΞ := (eigenbasisPartitionFunction_pos _ _ hsum).ne'
  unfold canonicalPartitionFunction at hZN
  simp only [eigenbasisGibbsProbability_eq _ _ hsum,
    eigenbasisGibbsProbability_eq _ _ (canonicalGibbsSummable_of_grandCanonical ε β μ N hsum),
    grandCanonicalBoltzmannWeight_of_sector,
    grandCanonicalSectorProbability, canonicalPartitionFunction, grandCanonicalPartitionFunction,
    div_eq_inv_mul, mul_assoc, mul_inv_cancel_left₀ hZN]

/-- Summing the grand-canonical weights in a single sector gives `z^N Z_N`,
including when the sector is empty. -/
private theorem grandCanonicalBoltzmannWeight_tsum_sector
    (ε : Mode → ℝ) (β μ : ℝ) (N : ℕ)
    (hsum : EigenbasisGibbsSummable (grandCanonicalEnergy (Config := Config) ε μ) β) :
    have _hs : Summable fun n : ParticleNumberSector Mode Config N =>
        eigenbasisBoltzmannWeight (grandCanonicalEnergy ε μ) β n.val :=
      (eigenbasisBoltzmannWeight_summable _ _ hsum).comp_injective Subtype.val_injective
    (∑' n : ParticleNumberSector Mode Config N,
      eigenbasisBoltzmannWeight (grandCanonicalEnergy ε μ) β n.val) =
      Real.exp (β * μ) ^ N *
        canonicalPartitionFunction (Config := Config) ε β N
        (canonicalGibbsSummable_of_grandCanonical ε β μ N hsum) := by
  intro hs
  have _hcan := eigenbasisBoltzmannWeight_summable _ _
    (canonicalGibbsSummable_of_grandCanonical ε β μ N hsum)
  simp_rw [grandCanonicalBoltzmannWeight_of_sector ε β μ N]
  rw [tsum_mul_left]
  rfl

/-- The fugacity-weighted canonical partition functions sum to the grand
partition function, including empty sectors. -/
theorem hasSum_grandCanonicalPartitionFunction_sector
    (ε : Mode → ℝ) (β μ : ℝ) (hsum : EigenbasisGibbsSummable
      (grandCanonicalEnergy (Config := Config) ε μ) β) :
    HasSum (fun N : ℕ => Real.exp (β * μ) ^ N *
      canonicalPartitionFunction (Config := Config) ε β N
        (canonicalGibbsSummable_of_grandCanonical ε β μ N hsum))
      (grandCanonicalPartitionFunction (Config := Config) ε β μ) :=
  have hw := eigenbasisBoltzmannWeight_summable _ _ hsum
  (hw.hasSum.tsum_fiberwise
    (particleNumber (Mode := Mode) (Config := Config))).congr_fun
      fun N => (grandCanonicalBoltzmannWeight_tsum_sector ε β μ N hsum).symm

/-- Regroup the normalized Gibbs weights by particle number. -/
private theorem grandCanonicalSectorProbability_eq_tsum
    (ε : Mode → ℝ) (β μ : ℝ) (hsum : EigenbasisGibbsSummable
      (grandCanonicalEnergy (Config := Config) ε μ) β) (N : ℕ) :
    have _hs : Summable fun n : ParticleNumberSector Mode Config N =>
        eigenbasisGibbsProbability (grandCanonicalEnergy ε μ) β n.val := by
      letI : Nonempty Config := ⟨OccupationBasis.vacuum Mode⟩
      exact (hasSum_eigenbasisGibbsProbability _ _ hsum).summable.comp_injective Subtype.val_injective
    grandCanonicalSectorProbability (Config := Config) ε β μ hsum N =
      ∑' n : ParticleNumberSector Mode Config N,
        eigenbasisGibbsProbability (grandCanonicalEnergy ε μ) β n.val := by
  intro hs
  letI : Nonempty Config := ⟨OccupationBasis.vacuum Mode⟩
  have _hΞ := (eigenbasisPartitionFunction_pos _ _ hsum).ne'
  have _hZ := (grandCanonicalPartitionFunction_pos ε β μ hsum).ne'
  have _hw : Summable fun n : ParticleNumberSector Mode Config N =>
      eigenbasisBoltzmannWeight (grandCanonicalEnergy ε μ) β n.val :=
    (eigenbasisBoltzmannWeight_summable _ _ hsum).comp_injective Subtype.val_injective
  rw [grandCanonicalSectorProbability, ← grandCanonicalBoltzmannWeight_tsum_sector ε β μ N hsum,
    div_eq_inv_mul, ← tsum_mul_left]
  exact tsum_congr fun n => (eigenbasisGibbsProbability_eq _ _ hsum n.val).symm

/-- Finiteness of the first number moment of a normalized Gibbs law. -/
abbrev GrandCanonicalParticleNumberIntegrable
    (ε : Mode → ℝ) (β μ : ℝ)
    (hsum : EigenbasisGibbsSummable (grandCanonicalEnergy (Config := Config) ε μ) β) : Prop :=
  Summable fun c : Config =>
      eigenbasisGibbsProbability (grandCanonicalEnergy ε μ) β c *
        (particleNumber (Mode := Mode) c : ℝ)

/-- Mean particle number as an occupation-basis spectral sum; valid for bosonic and
fermionic configurations alike when the explicit first-moment condition holds. -/
noncomputable def grandCanonicalParticleNumberExpectation
    (ε : Mode → ℝ) (β μ : ℝ)
    (hsum : EigenbasisGibbsSummable (grandCanonicalEnergy (Config := Config) ε μ) β)
    (_hint : GrandCanonicalParticleNumberIntegrable (Config := Config) ε β μ hsum) : ℝ :=
  ∑' c : Config,
    eigenbasisGibbsProbability (grandCanonicalEnergy ε μ) β c *
      (particleNumber (Mode := Mode) c : ℝ)

/-- The particle-number mean is the sum of its spectral terms when integrable. -/
theorem hasSum_grandCanonicalParticleNumberExpectation
    (ε : Mode → ℝ) (β μ : ℝ)
    (hsum : EigenbasisGibbsSummable (grandCanonicalEnergy (Config := Config) ε μ) β)
    (hint : GrandCanonicalParticleNumberIntegrable (Config := Config) ε β μ hsum) :
    HasSum
      (fun c : Config =>
        eigenbasisGibbsProbability (grandCanonicalEnergy ε μ) β c *
          (particleNumber (Mode := Mode) c : ℝ))
      (grandCanonicalParticleNumberExpectation (Config := Config) ε β μ hsum hint) :=
  hint.hasSum

/-- A finite grand-canonical mean particle number is nonnegative. -/
theorem grandCanonicalParticleNumberExpectation_nonneg
    (ε : Mode → ℝ) (β μ : ℝ)
    (hsum : EigenbasisGibbsSummable (grandCanonicalEnergy (Config := Config) ε μ) β)
    (hint : GrandCanonicalParticleNumberIntegrable (Config := Config) ε β μ hsum) :
    0 ≤ grandCanonicalParticleNumberExpectation (Config := Config) ε β μ hsum hint := by
  unfold grandCanonicalParticleNumberExpectation
  exact tsum_nonneg fun c =>
    mul_nonneg (eigenbasisGibbsProbability_nonneg (grandCanonicalEnergy ε μ) β c)
      (Nat.cast_nonneg (particleNumber (Mode := Mode) c))

/-- Push a convergent occupation sum for a function of particle number onto
the number sectors. For a normalized state this computes ⟨g(N)⟩, including
centered squares when the corresponding second moment exists. The common
occupation basis makes energy and particle number simultaneously diagonal.
See UCSD Physics 140A/B, *Lecture Notes on Thermodynamics and Statistical
Mechanics*, §4.5, Eqs. (4.118), (4.120), (4.128)–(4.129) (trace sums only). -/
theorem hasSum_grandCanonicalObservable_mul_sectorProbability
    (ε : Mode → ℝ) (β μ : ℝ) (hsum : EigenbasisGibbsSummable
      (grandCanonicalEnergy (Config := Config) ε μ) β)
    (g : ℕ → ℝ) {s : ℝ}
    (h : HasSum (fun c : Config =>
      eigenbasisGibbsProbability (grandCanonicalEnergy ε μ) β c *
        g (particleNumber (Mode := Mode) c)) s) :
    HasSum (fun N : ℕ =>
      g N * grandCanonicalSectorProbability (Config := Config) ε β μ hsum N) s := by
  have _hs := h.summable
  refine (h.tsum_fiberwise (particleNumber (Mode := Mode) (Config := Config))).congr_fun ?_
  intro N
  letI : Nonempty Config := ⟨OccupationBasis.vacuum Mode⟩
  have _hp : Summable fun n : ParticleNumberSector Mode Config N =>
      eigenbasisGibbsProbability (grandCanonicalEnergy ε μ) β n.val :=
    (hasSum_eigenbasisGibbsProbability _ _ hsum).summable.comp_injective Subtype.val_injective
  have _hgp := _hp.mul_left (g N)
  rw [grandCanonicalSectorProbability_eq_tsum, ← tsum_mul_left]
  apply tsum_congr
  intro n
  simp only [n.property, mul_comm]

/-- Summing the number-weighted sector probabilities gives the mean particle number.
The unbounded count requires integrability as well as normalization. -/
theorem hasSum_grandCanonicalParticleNumber_sector
    (ε : Mode → ℝ) (β μ : ℝ)
    (hsum : EigenbasisGibbsSummable (grandCanonicalEnergy (Config := Config) ε μ) β)
    (hint : GrandCanonicalParticleNumberIntegrable (Config := Config) ε β μ hsum) :
    HasSum (fun N : ℕ => (N : ℝ) * grandCanonicalSectorProbability (Config := Config) ε β μ hsum N)
      (grandCanonicalParticleNumberExpectation (Config := Config) ε β μ hsum hint) :=
  hasSum_grandCanonicalObservable_mul_sectorProbability ε β μ hsum (fun N => (N : ℝ))
    (hasSum_grandCanonicalParticleNumberExpectation ε β μ hsum hint)

/-- The grand-canonical sector probabilities sum to one, including empty sectors. -/
theorem hasSum_grandCanonicalSectorProbability
    (ε : Mode → ℝ) (β μ : ℝ) (hsum : EigenbasisGibbsSummable
      (grandCanonicalEnergy (Config := Config) ε μ) β) :
    HasSum (grandCanonicalSectorProbability (Config := Config) ε β μ hsum) 1 := by
  simpa only [grandCanonicalSectorProbability,
    div_self (grandCanonicalPartitionFunction_pos ε β μ hsum).ne'] using!
      (hasSum_grandCanonicalPartitionFunction_sector ε β μ hsum).div_const
        (grandCanonicalPartitionFunction (Config := Config) ε β μ)

end

end Common
end SecondQuantization
