import LeanCondensedMatter.SecondQuantization.Common.Thermal.CanonicalPartition
import LeanCondensedMatter.SecondQuantization.Common.Thermal.GrandCanonical

set_option linter.style.header false

/-!
# Grand-canonical scalar data on sharp-number sectors

For fugacity `z = exp (β μ)`, the grand partition function is `Ξ = ∑' N, z^N Z_N`.
The probability of particle number `N` is `z^N Z_N / Ξ`; conditional on a nonempty
sector the distribution is canonical. See Princeton PHY 511, Week 5, Lecture 10,
Eqs. (2), (9)–(12). Here summability justifies grouping the occupation basis by
particle number. Empty sectors contribute zero; no finite-mode or CCR/CAR
hypothesis is required.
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
    (ε : Mode → ℝ) (β μ : ℝ) (N : ℕ) : ℝ :=
  Real.exp (β * μ) ^ N *
    canonicalPartitionFunction (Config := Config) ε β N /
      grandCanonicalPartitionFunction (Config := Config) ε β μ

/-- Every nonempty fixed-number sector has strictly positive probability under a
summable grand-canonical Gibbs distribution. Empty sectors are handled separately. -/
theorem grandCanonicalSectorProbability_pos
    (ε : Mode → ℝ) (β μ : ℝ) (N : ℕ)
    [Nonempty (ParticleNumberSector Mode Config N)]
    (hsum : EigenbasisGibbsSummable
      (grandCanonicalEnergy (Config := Config) ε μ) β) :
    0 < grandCanonicalSectorProbability (Config := Config) ε β μ N := by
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
      grandCanonicalSectorProbability (Config := Config) ε β μ N *
        eigenbasisGibbsProbability
          (fun m : ParticleNumberSector Mode Config N => occupationEnergy ε m.val) β n := by
  let : Nonempty (ParticleNumberSector Mode Config N) := ⟨n⟩
  have hZN := (canonicalPartitionFunction_pos ε β N
    (canonicalGibbsSummable_of_grandCanonical ε β μ N hsum)).ne'
  unfold canonicalPartitionFunction at hZN
  simp only [eigenbasisGibbsProbability, grandCanonicalBoltzmannWeight_of_sector,
    grandCanonicalSectorProbability, canonicalPartitionFunction, grandCanonicalPartitionFunction,
    div_eq_inv_mul, mul_assoc, mul_inv_cancel_left₀ hZN]

/-- Summing the grand-canonical weights in a single sector gives `z^N Z_N`,
including when the sector is empty. -/
private theorem grandCanonicalBoltzmannWeight_tsum_sector
    (ε : Mode → ℝ) (β μ : ℝ) (N : ℕ) :
    (∑' n : ParticleNumberSector Mode Config N,
      eigenbasisBoltzmannWeight (grandCanonicalEnergy ε μ) β n.val) =
      Real.exp (β * μ) ^ N *
        canonicalPartitionFunction (Config := Config) ε β N := by
  simp_rw [grandCanonicalBoltzmannWeight_of_sector ε β μ N]
  rw [tsum_mul_left]
  rfl

/-- The grand-canonical partition function is the sum of canonical sector
partition functions weighted by powers of the fugacity, including empty sectors. -/
theorem grandCanonicalPartitionFunction_eq_tsum_sector
    (ε : Mode → ℝ) (β μ : ℝ)
    (hsum : EigenbasisGibbsSummable
      (grandCanonicalEnergy (Config := Config) ε μ) β) :
    grandCanonicalPartitionFunction (Config := Config) ε β μ =
      ∑' N : ℕ, Real.exp (β * μ) ^ N *
        canonicalPartitionFunction (Config := Config) ε β N := by
  exact ((eigenbasisBoltzmannWeight_summable _ _ hsum).hasSum.tsum_fiberwise
    (particleNumber (Mode := Mode) (Config := Config))).tsum_eq.symm.trans
      (tsum_congr (grandCanonicalBoltzmannWeight_tsum_sector (Config := Config) ε β μ))

/-- The probability of a sharp-number sector is the sum of grand-canonical
occupation probabilities in that sector, including when it is empty.
This identifies the scalar sector distribution without constructing a
normalized canonical density operator. -/
theorem grandCanonicalSectorProbability_eq_tsum
    (ε : Mode → ℝ) (β μ : ℝ) (N : ℕ) :
    grandCanonicalSectorProbability (Config := Config) ε β μ N =
      ∑' n : ParticleNumberSector Mode Config N,
        eigenbasisGibbsProbability (grandCanonicalEnergy ε μ) β n.val := by
  rw [grandCanonicalSectorProbability, ← grandCanonicalBoltzmannWeight_tsum_sector,
    div_eq_inv_mul, ← tsum_mul_left]
  rfl

/-- Absolute integrability of the grand-canonical particle-number spectral series.
Normalizability of the Gibbs state alone does not guarantee a finite first moment. -/
def GrandCanonicalParticleNumberIntegrable
    (ε : Mode → ℝ) (β μ : ℝ) : Prop :=
  Summable fun c : Config =>
    ‖eigenbasisGibbsProbability (grandCanonicalEnergy ε μ) β c *
      (particleNumber (Mode := Mode) c : ℝ)‖

/-- Mean particle number as an occupation-basis spectral sum; valid for bosonic and
fermionic configurations alike when the explicit first-moment condition holds. -/
noncomputable def grandCanonicalParticleNumberExpectation
    (ε : Mode → ℝ) (β μ : ℝ) : ℝ :=
  ∑' c : Config,
    eigenbasisGibbsProbability (grandCanonicalEnergy ε μ) β c *
      (particleNumber (Mode := Mode) c : ℝ)

/-- The particle-number mean is the sum of its spectral terms when integrable. -/
theorem hasSum_grandCanonicalParticleNumberExpectation
    (ε : Mode → ℝ) (β μ : ℝ)
    (hint : GrandCanonicalParticleNumberIntegrable (Config := Config) ε β μ) :
    HasSum
      (fun c : Config =>
        eigenbasisGibbsProbability (grandCanonicalEnergy ε μ) β c *
          (particleNumber (Mode := Mode) c : ℝ))
      (grandCanonicalParticleNumberExpectation (Config := Config) ε β μ) :=
  (Summable.of_norm hint).hasSum

/-- The grand-canonical mean particle number is nonnegative, including when its
spectral `tsum` is interpreted by Lean outside the integrable domain. -/
theorem grandCanonicalParticleNumberExpectation_nonneg
    (ε : Mode → ℝ) (β μ : ℝ) :
    0 ≤ grandCanonicalParticleNumberExpectation (Config := Config) ε β μ := by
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
    (ε : Mode → ℝ) (β μ : ℝ) (g : ℕ → ℝ) {s : ℝ}
    (h : HasSum (fun c : Config =>
      eigenbasisGibbsProbability (grandCanonicalEnergy ε μ) β c *
        g (particleNumber (Mode := Mode) c)) s) :
    HasSum (fun N : ℕ =>
      g N * grandCanonicalSectorProbability (Config := Config) ε β μ N) s := by
  refine (h.tsum_fiberwise (particleNumber (Mode := Mode) (Config := Config))).congr_fun ?_
  intro N
  rw [grandCanonicalSectorProbability_eq_tsum, ← tsum_mul_left]
  apply tsum_congr
  intro n
  simp only [n.property, mul_comm]

/-- The first moment of a grand-canonical particle-number distribution is
the particle-number-weighted occupation-basis sum. The nonnegative count is
unbounded; absolute integrability is therefore required independently of
the existence of a normalized Gibbs state. This is statistics-independent. -/
theorem grandCanonicalParticleNumber_tsum_eq_sector_moment
    (ε : Mode → ℝ) (β μ : ℝ)
    (hint : GrandCanonicalParticleNumberIntegrable (Config := Config) ε β μ) :
    grandCanonicalParticleNumberExpectation (Config := Config) ε β μ =
      ∑' N : ℕ, (N : ℝ) *
        grandCanonicalSectorProbability (Config := Config) ε β μ N := by
  exact (hasSum_grandCanonicalObservable_mul_sectorProbability ε β μ (fun N => (N : ℝ))
    (hasSum_grandCanonicalParticleNumberExpectation ε β μ hint)).tsum_eq.symm

/-- The grand-canonical sector probabilities form a normalized distribution
over all natural particle numbers, with empty sectors assigned probability zero. -/
theorem grandCanonicalSectorProbability_tsum_eq_one
    (ε : Mode → ℝ) (β μ : ℝ)
    (hsum : EigenbasisGibbsSummable
      (grandCanonicalEnergy (Config := Config) ε μ) β) :
    (∑' N : ℕ, grandCanonicalSectorProbability (Config := Config) ε β μ N) = 1 := by
  let : Nonempty Config := ⟨OccupationBasis.vacuum (Mode := Mode) (Config := Config)⟩
  have h := hasSum_eigenbasisGibbsProbability _ _ hsum
  simpa only [one_mul] using
    (hasSum_grandCanonicalObservable_mul_sectorProbability (Config := Config)
      ε β μ (fun _ => 1) (s := 1) (by simpa only [mul_one] using h)).tsum_eq

end

end Common
end SecondQuantization
