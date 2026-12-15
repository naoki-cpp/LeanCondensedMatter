import LeanCondensedMatter.SecondQuantization.Fermionic.CompletedSpace.Basic
import LeanCondensedMatter.SecondQuantization.Common.Thermal.GrandCanonical
import LeanCondensedMatter.QuantumTheory.DensityOperator.Expectation
import Mathlib.Order.Filter.AtTopBot.Finset

set_option linter.style.header false

/-!
# Finite-mode truncation of the completed grand-canonical free-fermion Gibbs state

This module owns finite-mode truncations of the completed free-Gibbs state together with their
partition-function, probability, and expectation-functional norm convergence to the full
`Common.grandCanonicalGibbsDensityOperator` at explicit chemical potential `μ`.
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
  by_cases h : n ⊆ S
  · simp [completedFreeModeTruncatedWeight, h,
      eigenbasisBoltzmannWeight_nonneg]
  · simp [completedFreeModeTruncatedWeight, h]

private theorem completedFreeModeTruncatedWeight_norm_summable (ε : Mode → ℝ) (β μ : ℝ)
    (S : Finset Mode) :
    Summable fun n : Occupation Mode => ‖completedFreeModeTruncatedWeight ε β μ S n‖ := by
  apply summable_of_ne_finset_zero (s := S.powerset)
  intro n hn
  have hnot : ¬ n ⊆ S := by
    simpa using hn
  simp [completedFreeModeTruncatedWeight, hnot]

private theorem completedFreeModeTruncatedWeight_summable (ε : Mode → ℝ) (β μ : ℝ)
    (S : Finset Mode) :
    Summable (completedFreeModeTruncatedWeight ε β μ S) :=
  Summable.of_norm (completedFreeModeTruncatedWeight_norm_summable ε β μ S)

/-- Partition function of the Gibbs state restricted to the finite mode set `S`. -/
noncomputable def completedFreeModeTruncatedPartitionFunction (ε : Mode → ℝ) (β μ : ℝ)
    (S : Finset Mode) : ℝ :=
  ∑' n : Occupation Mode, completedFreeModeTruncatedWeight ε β μ S n

/-- Every finite-mode truncated partition function is strictly positive because the vacuum survives
all truncations. -/
theorem completedFreeModeTruncatedPartitionFunction_pos (ε : Mode → ℝ) (β μ : ℝ)
    (S : Finset Mode) :
    0 < completedFreeModeTruncatedPartitionFunction ε β μ S := by
  rw [completedFreeModeTruncatedPartitionFunction]
  exact (completedFreeModeTruncatedWeight_summable ε β μ S).tsum_pos
    (completedFreeModeTruncatedWeight_nonneg ε β μ S) vacuum
    (by
      have hvac : (vacuum : Occupation Mode) ⊆ S := by
        simpa [vacuum] using (Finset.empty_subset S)
      simpa [completedFreeModeTruncatedWeight, hvac] using
        eigenbasisBoltzmannWeight_pos (Common.grandCanonicalEnergy (Config := Occupation Mode) ε μ) β (vacuum : Occupation Mode))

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
    Tendsto (fun S : Finset Mode => ∑' n, if n ⊆ S then v n else 0) atTop (𝓝 (∑' n, v n)) := by
  refine (hv.hasSum.comp tendsto_finset_powerset_atTop_atTop).congr' ?_
  filter_upwards [] with S
  rw [tsum_eq_sum (s := S.powerset) (fun n hn => ite_eq_right (mt Finset.mem_powerset.mpr hn))]
  exact Finset.sum_congr rfl fun n hn => (ite_eq_left (Finset.mem_powerset.mp hn)).symm

/-- Finite-mode partition functions converge to the full pure-point partition function. -/
theorem tendsto_completedFreeModeTruncatedPartitionFunction
    (ε : Mode → ℝ) (β μ : ℝ) (hsum : EigenbasisGibbsSummable
      (Common.grandCanonicalEnergy (Config := Occupation Mode) ε μ) β) :
    Tendsto (fun S : Finset Mode => completedFreeModeTruncatedPartitionFunction ε β μ S)
      atTop (𝓝 (eigenbasisPartitionFunction (Common.grandCanonicalEnergy (Config := Occupation Mode) ε μ) β)) := by
  exact tendsto_modeRestriction _ (Summable.of_norm hsum)

/-- Normalized Gibbs probability in the finite-mode truncated state. -/
noncomputable def completedFreeModeTruncatedGibbsProbability (ε : Mode → ℝ) (β μ : ℝ)
    (S : Finset Mode) (n : Occupation Mode) : ℝ :=
  (completedFreeModeTruncatedPartitionFunction ε β μ S)⁻¹ *
    completedFreeModeTruncatedWeight ε β μ S n

/-- Finite-mode truncated free Gibbs density operator, embedded in the full completed Fock space.
Its existence is unconditional: the truncated weight is supported on the finite powerset of `S`. -/
noncomputable def completedFreeModeTruncatedGibbsDensityOperator
    (ε : Mode → ℝ) (β μ : ℝ) (S : Finset Mode) :
    DensityOperator (CompletedFockSpace Mode) :=
  diagonalDensityOperator completedOccupationHilbertBasis
    (completedFreeModeTruncatedWeight ε β μ S)
    (completedFreeModeTruncatedWeight_norm_summable ε β μ S)
    (completedFreeModeTruncatedWeight_nonneg ε β μ S)
    (by simpa [completedFreeModeTruncatedPartitionFunction] using
      completedFreeModeTruncatedPartitionFunction_pos ε β μ S)

/-- The truncated density operator is diagonal with the normalized truncated Gibbs probability. -/
theorem completedFreeModeTruncatedGibbsDensityOperator_apply_basis
    (ε : Mode → ℝ) (β μ : ℝ) (S : Finset Mode) (n : Occupation Mode) :
    (completedFreeModeTruncatedGibbsDensityOperator ε β μ S).op (completedBasisState n) =
      (completedFreeModeTruncatedGibbsProbability ε β μ S n : ℂ) • completedBasisState n := by
  have hZ : 0 < ∑' m : Occupation Mode, completedFreeModeTruncatedWeight ε β μ S m := by
    simpa [completedFreeModeTruncatedPartitionFunction] using
      completedFreeModeTruncatedPartitionFunction_pos ε β μ S
  simpa [completedFreeModeTruncatedGibbsDensityOperator,
    completedFreeModeTruncatedGibbsProbability, completedFreeModeTruncatedPartitionFunction,
    Real.normalizedWeight] using
    diagonalDensityOperator_apply_basis completedOccupationHilbertBasis
      (completedFreeModeTruncatedWeight ε β μ S)
      (completedFreeModeTruncatedWeight_norm_summable ε β μ S)
      (completedFreeModeTruncatedWeight_nonneg ε β μ S) hZ n

/-- For every fixed occupation configuration, the normalized truncated Gibbs probability converges
to the full pure-point Gibbs probability. -/
theorem tendsto_completedFreeModeTruncatedGibbsProbability
    (ε : Mode → ℝ) (β μ : ℝ) (hsum : EigenbasisGibbsSummable
      (Common.grandCanonicalEnergy (Config := Occupation Mode) ε μ) β)
    (n : Occupation Mode) :
    Tendsto (fun S : Finset Mode => completedFreeModeTruncatedGibbsProbability ε β μ S n)
      atTop (𝓝 (eigenbasisGibbsProbability (Common.grandCanonicalEnergy (Config := Occupation Mode) ε μ) β n)) := by
  have hZ := tendsto_completedFreeModeTruncatedPartitionFunction ε β μ hsum
  have hZne : eigenbasisPartitionFunction (Common.grandCanonicalEnergy (Config := Occupation Mode) ε μ) β ≠ 0 :=
    ne_of_gt (eigenbasisPartitionFunction_pos (Common.grandCanonicalEnergy (Config := Occupation Mode) ε μ) β hsum)
  have hw := tendsto_completedFreeModeTruncatedWeight ε β μ n
  simpa [completedFreeModeTruncatedGibbsProbability, eigenbasisGibbsProbability] using
    (hZ.inv₀ hZne).mul hw

/-- Finite-mode Gibbs expectations converge in dual norm, uniformly over the entire operator
unit ball. The ambient Fock space stays fixed; this is not a thermodynamic limit. -/
theorem tendsto_completedFreeModeTruncatedGibbsDensityOperator_expectation
    (ε : Mode → ℝ) (β μ : ℝ) (hsum : EigenbasisGibbsSummable
      (Common.grandCanonicalEnergy (Config := Occupation Mode) ε μ) β) :
    Tendsto (fun S : Finset Mode =>
      (completedFreeModeTruncatedGibbsDensityOperator ε β μ S).expectation) atTop
      (𝓝 (Common.grandCanonicalGibbsDensityOperator (Config := Occupation Mode) ε β μ hsum).expectation) := by
  let b := completedOccupationHilbertBasis (Mode := Mode)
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
      (hd : ∀ n, ρ.op (b n) = (Real.normalizedWeight w n : ℂ) • b n) :
      ρ.expectation = (∑' n, w n)⁻¹ • (∑' n, w n • v n) := by
    ext A
    have h := ((hs w hw).hasSum.const_smul (∑' n, w n)⁻¹).mapL
      (ContinuousLinearMap.apply ℂ ℂ A)
    apply (ρ.hasSum_expectation_diagonal A b _ hd).unique
    simpa only [ContinuousLinearMap.apply_apply, smul_apply,
      v, DensityOperator.expectation_pure, Complex.real_smul, Real.normalizedWeight,
      Complex.ofReal_mul, mul_assoc] using h
  let E := Common.grandCanonicalEnergy (Config := Occupation Mode) ε μ
  let w := eigenbasisBoltzmannWeight E β
  rw [repr _ w hsum (Common.grandCanonicalGibbsDensityOperator_apply_basis
    (Config := Occupation Mode) ε β μ hsum)]
  have hZ := tendsto_completedFreeModeTruncatedPartitionFunction ε β μ hsum
  refine ((hZ.inv₀ (eigenbasisPartitionFunction_pos E β hsum).ne').smul
    (tendsto_modeRestriction _ (hs w hsum))).congr' ?_
  filter_upwards [] with S
  rw [repr _ _ (completedFreeModeTruncatedWeight_norm_summable ε β μ S)
    (completedFreeModeTruncatedGibbsDensityOperator_apply_basis ε β μ S)]
  simp only [completedFreeModeTruncatedPartitionFunction,
    completedFreeModeTruncatedWeight, ite_smul, zero_smul, w, E]

end
end Fermionic
end SecondQuantization
