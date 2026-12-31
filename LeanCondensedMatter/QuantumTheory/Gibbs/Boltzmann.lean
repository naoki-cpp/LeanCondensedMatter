import LeanCondensedMatter.Math.Analysis.InfiniteSum.Normalization
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.Complex.Exponential

/-!
# Gibbs–Boltzmann weights and partition function

The Boltzmann weight, its partition sum, the normalized Gibbs probabilities, and their
summability requirements depend only on a family of real energies and inverse temperature.
No Hilbert basis, bounded Hamiltonian, or density operator is required.

The explicit summability hypothesis supports countable energy families; integrability of
energy-weighted probabilities is a separate condition for finite mean energy.
Under that condition, the Shannon entropy sum is also finite and obeys the scalar Gibbs identity.
-/

noncomputable section

namespace Complex

/-- A complex exponential of a real number has positive real value, so its
sum with one never vanishes. No condition on the sign of the exponent is needed. -/
theorem one_add_exp_ofReal_ne_zero (x : ℝ) :
    (1 : ℂ) + Complex.exp (x : ℂ) ≠ 0 := by
  have hr : (1 : ℝ) + Real.exp x ≠ 0 :=
    ne_of_gt (add_pos (by norm_num) (Real.exp_pos x))
  have hc : (((1 : ℝ) + Real.exp x : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast hr
  simpa only [Complex.ofReal_add, Complex.ofReal_one, Complex.ofReal_exp] using hc

end Complex

namespace QuantumTheory

variable {ι : Type*}

/-- The positive real Boltzmann weight `exp (-β Eᵢ)` of an energy level. -/
noncomputable def eigenbasisBoltzmannWeight (E : ι → ℝ) (β : ℝ) (i : ι) : ℝ :=
  Real.exp (-β * E i)

theorem eigenbasisBoltzmannWeight_pos (E : ι → ℝ) (β : ℝ) (i : ι) :
    0 < eigenbasisBoltzmannWeight E β i := by
  simpa [eigenbasisBoltzmannWeight] using Real.exp_pos (-β * E i)

theorem eigenbasisBoltzmannWeight_nonneg (E : ι → ℝ) (β : ℝ) (i : ι) :
    0 ≤ eigenbasisBoltzmannWeight E β i :=
  (eigenbasisBoltzmannWeight_pos E β i).le


/-- Adding a common energy offset multiplies each Boltzmann weight by the
same positive factor. -/
theorem eigenbasisBoltzmannWeight_add_const (E : ι → ℝ) (β c : ℝ) (i : ι) :
    eigenbasisBoltzmannWeight (fun j => E j + c) β i =
      Real.exp (-β * c) * eigenbasisBoltzmannWeight E β i := by
  simp only [eigenbasisBoltzmannWeight]
  rw [show -β * (E i + c) = -β * c + -β * E i by ring, Real.exp_add]

/-- Absolute Boltzmann summability. This guarantees a finite partition function and, when
combined with a Hilbert basis, a trace-class Gibbs density operator. -/
def EigenbasisGibbsSummable (E : ι → ℝ) (β : ℝ) : Prop :=
  Summable fun i => ‖eigenbasisBoltzmannWeight E β i‖


/-- A sufficient spectral growth bound at a fixed inverse temperature. Enumerate basis
vectors, not distinct energies, so multiplicities are counted. Only the tail matters:
the weights there are bounded by a convergent p-series. This proves summability at
the supplied β, not the all-temperature Gibbs hypothesis (Winter, arXiv:1507.07775,
p. 7, before Proposition 11). -/
theorem eigenbasisGibbsSummable_of_eventually_log_le
    (E : ℕ → ℝ) (β : ℝ) {p : ℝ} (hp : 1 < p)
    (h : ∀ᶠ n : ℕ in Filter.atTop, p * Real.log (n : ℝ) ≤ β * E n) :
    EigenbasisGibbsSummable E β := by
  have hsum : Summable (fun n : ℕ => (n : ℝ) ^ (-p)) :=
    Real.summable_nat_rpow.mpr (by linarith)
  refine Summable.of_norm_bounded_eventually_nat hsum ?_
  filter_upwards [Filter.eventually_gt_atTop 0, h] with n hn₀ hn
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn₀
  rw [norm_norm, Real.norm_of_nonneg (eigenbasisBoltzmannWeight_nonneg E β n),
    eigenbasisBoltzmannWeight, neg_mul, Real.rpow_neg hn'.le, Real.rpow_def_of_pos hn',
    ← Real.exp_neg, Real.exp_le_exp, neg_le_neg_iff, mul_comm (Real.log _)]
  exact hn

/-- A common energy offset preserves absolute Boltzmann summability. -/
theorem eigenbasisGibbsSummable_add_const (E : ι → ℝ) (β c : ℝ)
    (hsum : EigenbasisGibbsSummable E β) :
    EigenbasisGibbsSummable (fun i => E i + c) β := by
  change Summable (fun i =>
    ‖eigenbasisBoltzmannWeight (fun j => E j + c) β i‖)
  have h : Summable (fun i =>
      Real.exp (-β * c) * ‖eigenbasisBoltzmannWeight E β i‖) :=
    hsum.mul_left (Real.exp (-β * c))
  apply h.congr
  intro i
  rw [eigenbasisBoltzmannWeight_add_const, norm_mul]
  simp only [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]

/-- The partition function `Z(β) = ∑ᵢ exp (-β Eᵢ)`. -/
noncomputable def eigenbasisPartitionFunction (E : ι → ℝ) (β : ℝ)
    (hs : EigenbasisGibbsSummable E β := by first | assumption | exact Summable.of_finite) : ℝ :=
  have _hs := Summable.of_norm hs
  ∑' i, eigenbasisBoltzmannWeight E β i

/-- Absolute Boltzmann summability implies ordinary summability of the positive weights. -/
theorem eigenbasisBoltzmannWeight_summable (E : ι → ℝ) (β : ℝ)
    (hsum : EigenbasisGibbsSummable E β) :
    Summable (eigenbasisBoltzmannWeight E β) :=
  Summable.of_norm hsum

/-- For a nonempty energy index, a summable family of strictly positive Boltzmann weights
has a strictly positive partition function. -/
theorem eigenbasisPartitionFunction_pos [Nonempty ι] (E : ι → ℝ) (β : ℝ)
    (hsum : EigenbasisGibbsSummable E β) :
    0 < eigenbasisPartitionFunction E β := by
  classical
  let i : ι := Classical.choice (inferInstance : Nonempty ι)
  rw [eigenbasisPartitionFunction]
  exact (eigenbasisBoltzmannWeight_summable E β hsum).tsum_pos
    (fun j => eigenbasisBoltzmannWeight_nonneg E β j) i
    (eigenbasisBoltzmannWeight_pos E β i)

/-- Normalized Gibbs probabilities for a summable spectrum. Each index witnesses
nonemptiness. Finite spectra supply the summability proof automatically. -/
noncomputable def eigenbasisGibbsProbability (E : ι → ℝ) (β : ℝ) (i : ι)
    (hs : EigenbasisGibbsSummable E β := by first | assumption | exact Summable.of_finite) : ℝ :=
  let _ : Nonempty ι := ⟨i⟩
  Real.normalizedWeight _ (eigenbasisBoltzmannWeight_summable E β hs)
    (eigenbasisPartitionFunction_pos E β hs).ne' i

/-- The Boltzmann ratio for a normalized spectrum. -/
theorem eigenbasisGibbsProbability_eq (E : ι → ℝ) (β : ℝ)
    (hs : EigenbasisGibbsSummable E β) (i : ι) :
    have _hZ := (@eigenbasisPartitionFunction_pos ι ⟨i⟩ E β hs).ne'
    eigenbasisGibbsProbability E β i hs =
      (eigenbasisPartitionFunction E β hs)⁻¹ * eigenbasisBoltzmannWeight E β i := by
  intro hZ
  rfl

/-- A common energy offset preserves normalized probabilities. -/
theorem eigenbasisGibbsProbability_add_const (E : ι → ℝ) (β c : ℝ)
    (hs : EigenbasisGibbsSummable E β) (i : ι) :
    eigenbasisGibbsProbability (fun j => E j + c) β i (eigenbasisGibbsSummable_add_const E β c hs) =
      eigenbasisGibbsProbability E β i := by
  let _ : Nonempty ι := ⟨i⟩
  have hweights :
      eigenbasisBoltzmannWeight (fun j => E j + c) β =
        (fun j => Real.exp (-β * c) * eigenbasisBoltzmannWeight E β j) := by
    funext j
    exact eigenbasisBoltzmannWeight_add_const E β c j
  simp only [eigenbasisGibbsProbability, hweights]
  exact Real.normalizedWeight_mul_left _ (eigenbasisBoltzmannWeight_summable E β hs)
    (eigenbasisPartitionFunction_pos E β hs).ne' _ (Real.exp_pos _).ne' i

/-- Ratio-free detailed balance of normalized Gibbs probabilities. -/
theorem eigenbasisGibbsProbability_eq_exp_gap_mul
    (E : ι → ℝ) (β : ℝ) (m n : ι)
    (hs : EigenbasisGibbsSummable E β := by first | assumption | exact Summable.of_finite) :
    eigenbasisGibbsProbability E β n =
      Real.exp ((E m - E n) * β) * eigenbasisGibbsProbability E β m := by
  let _ : Nonempty ι := ⟨m⟩
  have _hZ := (eigenbasisPartitionFunction_pos E β hs).ne'
  simp only [eigenbasisGibbsProbability_eq E β hs, eigenbasisBoltzmannWeight]
  rw [mul_left_comm, ← Real.exp_add]
  congr 2
  ring

theorem eigenbasisGibbsProbability_nonneg (E : ι → ℝ) (β : ℝ) (i : ι)
    (hs : EigenbasisGibbsSummable E β := by first | assumption | exact Summable.of_finite) :
    0 ≤ eigenbasisGibbsProbability E β i :=
  let _ : Nonempty ι := ⟨i⟩
  Real.normalizedWeight_nonneg _ (eigenbasisBoltzmannWeight_nonneg E β)
    (eigenbasisBoltzmannWeight_summable E β hs) (eigenbasisPartitionFunction_pos E β hs).ne' i

/-- The normalized Gibbs probabilities sum to one. -/
theorem hasSum_eigenbasisGibbsProbability [Nonempty ι] (E : ι → ℝ) (β : ℝ)
    (hsum : EigenbasisGibbsSummable E β) :
    HasSum (eigenbasisGibbsProbability E β) 1 :=
  Real.hasSum_normalizedWeight (eigenbasisBoltzmannWeight E β)
    (eigenbasisBoltzmannWeight_summable E β hsum)
    (eigenbasisPartitionFunction_pos E β hsum).ne'

/-- Absolute integrability of energy with respect to the Gibbs probabilities. Existence of the
normalized probabilities alone does not imply finite mean energy. -/
def EigenbasisGibbsEnergyIntegrable (E : ι → ℝ) (β : ℝ)
    (_hsum : EigenbasisGibbsSummable E β) : Prop :=
  Summable fun i => ‖eigenbasisGibbsProbability E β i * E i‖

/-- Thermal expectation of potentially unbounded pure-point energy data. -/
noncomputable def eigenbasisGibbsEnergyExpectation [Nonempty ι] (E : ι → ℝ) (β : ℝ)
    (hsum : EigenbasisGibbsSummable E β) (hint : EigenbasisGibbsEnergyIntegrable E β hsum) : ℝ :=
  have _hnormalized := hasSum_eigenbasisGibbsProbability E β hsum
  have _hs := Summable.of_norm hint
  ∑' i, eigenbasisGibbsProbability E β i * E i

/-- The pointwise Shannon-entropy identity for normalized pure-point Gibbs weights. -/
private theorem negMulLog_eigenbasisGibbsProbability [Nonempty ι]
    (E : ι → ℝ) (β : ℝ) (hsum : EigenbasisGibbsSummable E β) (i : ι) :
    Real.negMulLog (eigenbasisGibbsProbability E β i) =
      β * (eigenbasisGibbsProbability E β i * E i) +
        Real.log (eigenbasisPartitionFunction E β) *
          eigenbasisGibbsProbability E β i := by
  have hZpos := eigenbasisPartitionFunction_pos E β hsum
  have hprod := mul_pos (inv_pos.mpr hZpos) (eigenbasisBoltzmannWeight_pos E β i)
  have _hp : 0 < eigenbasisGibbsProbability E β i := hprod
  have hlog :
      Real.log (eigenbasisGibbsProbability E β i) =
        -β * E i - Real.log (eigenbasisPartitionFunction E β) := by
    rw [eigenbasisGibbsProbability_eq E β hsum, eigenbasisBoltzmannWeight,
      Real.log_mul (inv_ne_zero hZpos.ne') (Real.exp_ne_zero _),
      Real.log_inv, Real.log_exp]
    ring
  rw [Real.negMulLog, hlog]
  ring

/-- Absolute energy integrability gives the Shannon entropy sum of the Gibbs probabilities. -/
theorem hasSum_negMulLog_eigenbasisGibbsProbability [Nonempty ι]
    (E : ι → ℝ) (β : ℝ) (hsum : EigenbasisGibbsSummable E β)
    (hint : EigenbasisGibbsEnergyIntegrable E β hsum) :
    HasSum (fun i => Real.negMulLog (eigenbasisGibbsProbability E β i))
      (β * eigenbasisGibbsEnergyExpectation E β hsum hint +
        Real.log (eigenbasisPartitionFunction E β)) := by
  have hs := Summable.of_norm hint
  simpa only [mul_one, eigenbasisGibbsEnergyExpectation] using HasSum.congr_fun
    ((hs.hasSum.mul_left β).add
      ((hasSum_eigenbasisGibbsProbability E β hsum).mul_left
        (Real.log (eigenbasisPartitionFunction E β))))
    (fun i => negMulLog_eigenbasisGibbsProbability E β hsum i)

/-- On a finite energy index, the Boltzmann summability hypothesis is automatic. -/
theorem eigenbasisGibbsSummable_of_finite [Finite ι] (E : ι → ℝ) (β : ℝ) :
    EigenbasisGibbsSummable E β := by
  exact Summable.of_finite

/-- At nonzero inverse temperature, the Helmholtz identity is the entropy identity
in another form; no inequality is transferred across a negative inverse temperature.
See the convention in [Tong, Eq. (1.36)](https://www.damtp.cam.ac.uk/user/tong/statphys/one.pdf#page=32). -/
theorem helmholtzFreeEnergy_eq_iff_entropy_eq {β U S Z : ℝ} (hβ : β ≠ 0) (_hZ : 0 < Z) :
    U - (1 / β) * S = -(1 / β) * Real.log Z ↔ S = β * U + Real.log Z := by
  field_simp [hβ]
  constructor <;> intro h <;> linarith

end QuantumTheory
