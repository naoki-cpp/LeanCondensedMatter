import LeanCondensedMatter.SecondQuantization.Common.CompletedSpace.Basic
import LeanCondensedMatter.SecondQuantization.Fermionic.CompletedSpace.Basic
import LeanCondensedMatter.SecondQuantization.Common.Thermal.PartitionFunction
import LeanCondensedMatter.SecondQuantization.Common.Thermal.GrandCanonical
import LeanCondensedMatter.QuantumTheory.DensityOperator.Diagonal
import LeanCondensedMatter.QuantumTheory.DensityOperator.Expectation
import LeanCondensedMatter.QuantumTheory.Gibbs.Boltzmann
import LeanCondensedMatter.Math.Analysis.InfiniteSum.Normalization
import Mathlib.Order.Filter.AtTopBot.Finset

set_option linter.style.header false

/-!
# Finite-mode truncation of the completed grand-canonical free-fermion Gibbs state

Occupations outside the cutoff have zero weight. Normalize on the retained modes,
not by the full partition function. The vacuum survives even an empty cutoff;
only convergence to the full state requires Gibbs summability (Dereziński, §11, (95)–(96)).
-/

namespace SecondQuantization
namespace Fermionic

open Filter Topology QuantumTheory

noncomputable section

variable {Mode : Type*}

/-- Classical decidable equality used consistently by finite-mode Gibbs truncations. -/
local instance completedGibbsModeTruncationDecidableEq : DecidableEq Mode := Classical.decEq Mode

/-- Free Boltzmann weight restricted to occupations using only modes from `S`. -/
noncomputable def completedFreeModeTruncatedWeight (ε : Mode → ℝ) (β μ : ℝ)
    (S : Finset Mode) (n : Occupation Mode) : ℝ :=
  if n ⊆ S then eigenbasisBoltzmannWeight (Common.grandCanonicalEnergy (Config := Occupation Mode) ε μ) β n else 0

private theorem completedFreeModeTruncatedWeight_nonneg (ε : Mode → ℝ) (β μ : ℝ)
    (S : Finset Mode) (n : Occupation Mode) :
    0 ≤ completedFreeModeTruncatedWeight ε β μ S n := by
  unfold completedFreeModeTruncatedWeight
  split
  · exact eigenbasisBoltzmannWeight_nonneg _ _ _
  · exact le_rfl

private theorem completedFreeModeTruncatedWeight_norm_summable (ε : Mode → ℝ) (β μ : ℝ)
    (S : Finset Mode) :
    Summable fun n : Occupation Mode => ‖completedFreeModeTruncatedWeight ε β μ S n‖ := by
  apply summable_of_ne_finset_zero (s := S.powerset)
  intro n hn
  rw [completedFreeModeTruncatedWeight, ite_eq_right (mt Finset.mem_powerset.mpr hn), norm_zero]

/-- Partition function of the Gibbs state restricted to the finite mode set `S`. -/
noncomputable def completedFreeModeTruncatedPartitionFunction (ε : Mode → ℝ) (β μ : ℝ)
    (S : Finset Mode) : ℝ :=
  have _hs := Summable.of_norm (completedFreeModeTruncatedWeight_norm_summable ε β μ S)
  ∑' n : Occupation Mode, completedFreeModeTruncatedWeight ε β μ S n

/-- Every finite-mode truncated partition function is strictly positive because the vacuum survives
all truncations. -/
theorem completedFreeModeTruncatedPartitionFunction_pos (ε : Mode → ℝ) (β μ : ℝ)
    (S : Finset Mode) :
    0 < completedFreeModeTruncatedPartitionFunction ε β μ S := by
  refine (Summable.of_norm (completedFreeModeTruncatedWeight_norm_summable ε β μ S)).tsum_pos
    (completedFreeModeTruncatedWeight_nonneg ε β μ S) vacuum ?_
  rw [completedFreeModeTruncatedWeight, vacuum, ite_eq_left (Finset.empty_subset S)]
  exact eigenbasisBoltzmannWeight_pos _ _ _

/-- For each fixed occupation configuration, the finite-mode truncated Boltzmann weight is
eventually exactly the full pure-point Boltzmann weight. -/
theorem tendsto_completedFreeModeTruncatedWeight (ε : Mode → ℝ) (β μ : ℝ)
    (n : Occupation Mode) :
    Tendsto (fun S : Finset Mode => completedFreeModeTruncatedWeight ε β μ S n) atTop
      (𝓝 (eigenbasisBoltzmannWeight (Common.grandCanonicalEnergy (Config := Occupation Mode) ε μ) β n)) := by
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_ge_atTop n] with S hS
  have hsub : n ⊆ S := hS
  simp [completedFreeModeTruncatedWeight, hsub]

/-- Finite occupation powersets are cofinal: any finite family of configurations fits in
the union of its modes. This also applies to absolutely summable families of functionals. -/
private theorem tendsto_modeRestriction {E : Type*} [NormedAddCommGroup E]
    (v : Occupation Mode → E) (hv : Summable v) :
    Tendsto (fun S : Finset Mode => ∑ n ∈ S.powerset, v n) atTop (𝓝 (∑' n, v n)) :=
  hv.hasSum.comp tendsto_finset_powerset_atTop_atTop

/-- Finite-mode partition functions converge to the full pure-point partition function. -/
theorem tendsto_completedFreeModeTruncatedPartitionFunction
    (ε : Mode → ℝ) (β μ : ℝ) (hsum : EigenbasisGibbsSummable
      (Common.grandCanonicalEnergy (Config := Occupation Mode) ε μ) β) :
    Tendsto (fun S : Finset Mode => completedFreeModeTruncatedPartitionFunction ε β μ S)
      atTop (𝓝 (eigenbasisPartitionFunction (Common.grandCanonicalEnergy (Config := Occupation Mode) ε μ) β)) := by
  let E := Common.grandCanonicalEnergy (Config := Occupation Mode) ε μ
  have hv := eigenbasisBoltzmannWeight_summable E β hsum
  refine (tendsto_modeRestriction (eigenbasisBoltzmannWeight E β) hv).congr' ?_
  filter_upwards [] with S
  have _hs := Summable.of_norm (completedFreeModeTruncatedWeight_norm_summable ε β μ S)
  rw [completedFreeModeTruncatedPartitionFunction, tsum_eq_sum (s := S.powerset) (fun n hn => by
    rw [completedFreeModeTruncatedWeight, ite_eq_right (mt Finset.mem_powerset.mpr hn)])]
  apply Finset.sum_congr rfl
  intro n hn
  rw [completedFreeModeTruncatedWeight, ite_eq_left (Finset.mem_powerset.mp hn)]

/-- Normalized Gibbs probability in the finite-mode truncated state. -/
noncomputable def completedFreeModeTruncatedGibbsProbability (ε : Mode → ℝ) (β μ : ℝ)
    (S : Finset Mode) (n : Occupation Mode) : ℝ :=
  Real.normalizedWeight (completedFreeModeTruncatedWeight ε β μ S)
    (Summable.of_norm (completedFreeModeTruncatedWeight_norm_summable ε β μ S))
    (completedFreeModeTruncatedPartitionFunction_pos ε β μ S).ne' n

/-- Finite-mode truncated free Gibbs density operator, embedded in the full completed Fock space.
Its existence is unconditional: the truncated weight is supported on the finite powerset of `S`. -/
noncomputable def completedFreeModeTruncatedGibbsDensityOperator
    (ε : Mode → ℝ) (β μ : ℝ) (S : Finset Mode) :
    DensityOperator (CompletedFockSpace Mode) :=
  diagonalDensityOperator Common.completedHilbertBasis
    (completedFreeModeTruncatedWeight ε β μ S)
    (completedFreeModeTruncatedWeight_nonneg ε β μ S)
    (Summable.of_norm (completedFreeModeTruncatedWeight_norm_summable ε β μ S))
    (completedFreeModeTruncatedPartitionFunction_pos ε β μ S)

/-- The truncated density operator is diagonal with the normalized truncated Gibbs probability. -/
theorem completedFreeModeTruncatedGibbsDensityOperator_apply_basis
    (ε : Mode → ℝ) (β μ : ℝ) (S : Finset Mode) (n : Occupation Mode) :
    (completedFreeModeTruncatedGibbsDensityOperator ε β μ S).op (Common.completedBasisState n) =
      (completedFreeModeTruncatedGibbsProbability ε β μ S n : ℂ) • Common.completedBasisState n := by
  rw [← Common.completedHilbertBasis_apply]
  exact diagonalDensityOperator_apply_basis Common.completedHilbertBasis
    (completedFreeModeTruncatedWeight ε β μ S)
    (completedFreeModeTruncatedWeight_nonneg ε β μ S)
    (Summable.of_norm (completedFreeModeTruncatedWeight_norm_summable ε β μ S))
    (completedFreeModeTruncatedPartitionFunction_pos ε β μ S) n

/-- For every fixed occupation configuration, the normalized truncated Gibbs probability converges
to the full pure-point Gibbs probability. -/
theorem tendsto_completedFreeModeTruncatedGibbsProbability
    (ε : Mode → ℝ) (β μ : ℝ) (hsum : EigenbasisGibbsSummable
      (Common.grandCanonicalEnergy (Config := Occupation Mode) ε μ) β)
    (n : Occupation Mode) :
    Tendsto (fun S : Finset Mode => completedFreeModeTruncatedGibbsProbability ε β μ S n)
      atTop (𝓝 (eigenbasisGibbsProbability (Common.grandCanonicalEnergy (Config := Occupation Mode) ε μ) β n)) := by
  have hZ := tendsto_completedFreeModeTruncatedPartitionFunction ε β μ hsum
  have _hS (S : Finset Mode) := (completedFreeModeTruncatedPartitionFunction_pos ε β μ S).ne'
  rw [eigenbasisGibbsProbability_eq _ _ hsum]
  exact (hZ.inv₀ (eigenbasisPartitionFunction_pos _ _ hsum).ne').mul
    (tendsto_completedFreeModeTruncatedWeight ε β μ n)

/-- Finite-mode Gibbs expectations converge in dual norm, uniformly over the entire operator
unit ball. The ambient Fock space stays fixed; this is not a thermodynamic limit. -/
theorem tendsto_completedFreeModeTruncatedGibbsDensityOperator_expectation
    (ε : Mode → ℝ) (β μ : ℝ) (hsum : EigenbasisGibbsSummable
      (Common.grandCanonicalEnergy (Config := Occupation Mode) ε μ) β) :
    Tendsto (fun S : Finset Mode =>
      (completedFreeModeTruncatedGibbsDensityOperator ε β μ S).expectation) atTop
      (𝓝 (Common.grandCanonicalGibbsDensityOperator (Config := Occupation Mode) ε β μ hsum).expectation) := by
  let b := Common.completedHilbertBasis (Config := Occupation Mode)
  let v (n : Occupation Mode) := (QuantumTheory.pure (H := CompletedFockSpace Mode)
    ⟨b n, by rw [Metric.mem_sphere, dist_zero_right]; exact b.orthonormal.1 n⟩).expectation
  have hs (w : Occupation Mode → ℝ) (hw : Summable fun n => ‖w n‖) :
      Summable (fun n => w n • v n) := by
    refine hw.of_norm_bounded fun n => ?_
    rw [norm_smul]
    refine mul_le_of_le_one_right (norm_nonneg _) ?_
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro A
    rw [one_mul]
    exact DensityOperator.norm_expectation_le _ _
  have repr (ρ : DensityOperator (CompletedFockSpace Mode)) (w : Occupation Mode → ℝ)
      (hw : Summable fun n => ‖w n‖)
      (hwv : Summable fun n => w n • v n)
      (hZ : (∑' n, w n) ≠ 0)
      (hd : ∀ n, ρ.op (b n) = (Real.normalizedWeight w (Summable.of_norm hw) hZ n : ℂ) • b n) :
      ρ.expectation = (∑' n, w n)⁻¹ • (∑' n, w n • v n) := by
    ext A
    have h := (hwv.hasSum.const_smul (∑' n, w n)⁻¹).mapL
      (ContinuousLinearMap.apply ℂ ℂ A)
    apply (ρ.hasSum_expectation_diagonal A b _ hd).unique
    simpa only [ContinuousLinearMap.apply_apply, smul_apply,
      v, DensityOperator.expectation_pure, Complex.real_smul, Real.normalizedWeight,
      Complex.ofReal_mul, mul_assoc] using h
  let E := Common.grandCanonicalEnergy (Config := Occupation Mode) ε μ
  let w := eigenbasisBoltzmannWeight E β
  have hv := hs w hsum
  have hw : (∑' n, w n) ≠ 0 := (eigenbasisPartitionFunction_pos E β hsum).ne'
  have hS (S : Finset Mode) : (∑' n, completedFreeModeTruncatedWeight ε β μ S n) ≠ 0 :=
    (completedFreeModeTruncatedPartitionFunction_pos ε β μ S).ne'
  rw [repr _ w hsum hv hw
    (Common.grandCanonicalGibbsDensityOperator_apply_basis (Config := Occupation Mode) ε β μ hsum)]
  have hZ := tendsto_completedFreeModeTruncatedPartitionFunction ε β μ hsum
  refine ((hZ.inv₀ (eigenbasisPartitionFunction_pos E β hsum).ne').smul
    (tendsto_modeRestriction _ hv)).congr' ?_
  filter_upwards [] with S
  have ht := completedFreeModeTruncatedWeight_norm_summable ε β μ S
  have htv := hs _ ht
  rw [repr _ _ ht htv (hS S)
    (completedFreeModeTruncatedGibbsDensityOperator_apply_basis ε β μ S)]
  have hrestrict : (∑' n, completedFreeModeTruncatedWeight ε β μ S n • v n) =
      ∑ n ∈ S.powerset, w n • v n := by
    rw [tsum_eq_sum (s := S.powerset) (fun n hn => by
      rw [completedFreeModeTruncatedWeight, ite_eq_right (mt Finset.mem_powerset.mpr hn), zero_smul])]
    apply Finset.sum_congr rfl
    intro n hn
    rw [completedFreeModeTruncatedWeight, ite_eq_left (Finset.mem_powerset.mp hn)]
  rw [hrestrict]
  rfl

end
end Fermionic
end SecondQuantization
