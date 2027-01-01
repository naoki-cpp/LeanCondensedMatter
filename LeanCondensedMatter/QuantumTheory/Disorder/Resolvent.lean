import Mathlib.Analysis.Normed.Operator.Mul
import LeanCondensedMatter.Math.LinearAlgebra.FiniteAverage
import LeanCondensedMatter.Math.Analysis.Inequalities.FiniteAverage
import LeanCondensedMatter.Math.OperatorTheory.Spectral.Resolvent
import LeanCondensedMatter.QuantumTheory.Disorder.Finite
import LeanCondensedMatter.QuantumTheory.GreenFunction.Resolvent
import LeanCondensedMatter.QuantumTheory.GreenFunction.SelfEnergy

import Mathlib.Analysis.Normed.Ring.Basic
import Mathlib.Data.Fintype.Order
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

set_option linter.style.header false

/-!
# Exact finite-disorder resolvents, Dyson self-energy and covariance

At the signed regulator `z = E + iγ`, each configuration resolvent satisfies
Dyson with the impurity potential. Retarded/advanced consumers specialize
`γ = side.regulator η`. With `γ ≠ 0`, the common half-plane sign bounds the
averaged resolvent below, and the opposite-side adjoint gives dense range.
Thus its inverse exists even in infinite dimension, with the exact self-energy
`Σ = G₀⁻¹ - Ḡ⁻¹` (Piraud et al., arXiv:1211.5872, Eqs. (5)–(6)).

On the range of `Ḡ`, the imaginary part of this self-energy is `−γ` times the
weighted variance of the configuration resolvent vectors, which fixes the
dissipative sign. Compare the reciprocal Cauchy transform convention of
Belinschi, Mai and Speicher, arXiv:1303.3196, Eqs. (2)–(4).
Averaging an ordered insertion `Gᴸ J Gᴿ` differs from multiplying the
exact means by its samplewise covariance. The two signed regulators are
independent, and the fixed-width quadratic bound controls the vector
variance rather than a pointwise centered operator norm. The covariance
is not a resummed ladder. No centering, Born closure, finite trace or
continuum limit is used here.
-/

namespace QuantumTheory

open scoped BigOperators

noncomputable section

variable {H Ω : Type*}
variable [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable [Fintype Ω]

namespace FiniteDisorderEnsemble

variable (ensemble : FiniteDisorderEnsemble (H := H) (Ω := Ω))

/-- Exact clean Green operator at an arbitrary signed imaginary regulator. -/
noncomputable def freeGreenOfRegulator
    (energy regulator : ℝ) : H →L[ℂ] H :=
  resolvent ensemble.baseHamiltonian.1 (spectralParameterOfRegulator energy regulator)

/-- Uniform clean Green bound at any nonzero signed regulator. -/
theorem norm_freeGreenOfRegulator_le (energy regulator : ℝ) (hregulator : regulator ≠ 0) :
    ‖ensemble.freeGreenOfRegulator energy regulator‖ ≤ |regulator|⁻¹ :=
  norm_resolvent_spectralParameterOfRegulator_le
    ensemble.baseHamiltonian.1 ensemble.baseHamiltonian.2 energy regulator hregulator

/-- Exact Green operator of one disordered configuration at an arbitrary signed regulator. -/
noncomputable def configurationGreenOfRegulator
    (energy regulator : ℝ) (ω : Ω) : H →L[ℂ] H :=
  resolvent (ensemble.configurationHamiltonian ω).1
    (spectralParameterOfRegulator energy regulator)

/-- Exact finite disorder average of the complete configuration Green operator at an arbitrary
signed regulator. No Born or self-consistent closure is imposed. -/
noncomputable def averagedGreenOfRegulator
    (energy regulator : ℝ) : H →L[ℂ] H :=
  ensemble.average (fun ω => ensemble.configurationGreenOfRegulator energy regulator ω)

/-- Adjointing the exact finite disorder-averaged Green operator reverses the signed regulator. -/
theorem star_averagedGreenOfRegulator
    (energy regulator : ℝ) :
    star (ensemble.averagedGreenOfRegulator energy regulator) =
      ensemble.averagedGreenOfRegulator energy (-regulator) := by
  unfold averagedGreenOfRegulator
  simp only [average, ← LinearMap.finiteWeightedAverage_star]
  apply congrArg ensemble.average
  funext ω
  unfold configurationGreenOfRegulator
  exact star_resolvent_spectralParameterOfRegulator
    (ensemble.configurationHamiltonian ω).1
    (ensemble.configurationHamiltonian ω).2 energy regulator

/-- The exact Green operator of each disorder configuration satisfies the canonical two-sided
Dyson self-energy relation, with the configuration potential as the self-energy insertion. -/
theorem configurationGreenOfRegulator_isSelfEnergy
    (energy regulator : ℝ) (hregulator : regulator ≠ 0) (ω : Ω) :
    IsSelfEnergy
      (ensemble.freeGreenOfRegulator energy regulator)
      (ensemble.configurationGreenOfRegulator energy regulator ω)
      (ensemble.impurityPotential ω).1 := by
  let shift₀ : H →L[ℂ] H :=
    algebraMap ℂ (H →L[ℂ] H) (spectralParameterOfRegulator energy regulator) -
      ensemble.baseHamiltonian.1
  let shiftω : H →L[ℂ] H :=
    algebraMap ℂ (H →L[ℂ] H) (spectralParameterOfRegulator energy regulator) -
      (ensemble.configurationHamiltonian ω).1
  refine IsSelfEnergy.of_shift (freeShift := shift₀) (dressedShift := shiftω)
    ?_ ?_ ?_ ?_ ?_
  · exact resolvent_spectralParameterOfRegulator_mul_spectralShift
      ensemble.baseHamiltonian.1 ensemble.baseHamiltonian.2 energy regulator hregulator
  · exact spectralShift_mul_resolvent_spectralParameterOfRegulator
      ensemble.baseHamiltonian.1 ensemble.baseHamiltonian.2 energy regulator hregulator
  · exact spectralShift_mul_resolvent_spectralParameterOfRegulator
      (ensemble.configurationHamiltonian ω).1
      (ensemble.configurationHamiltonian ω).2 energy regulator hregulator
  · exact resolvent_spectralParameterOfRegulator_mul_spectralShift
      (ensemble.configurationHamiltonian ω).1
      (ensemble.configurationHamiltonian ω).2 energy regulator hregulator
  · change _ - ensemble.baseHamiltonian.1 =
      _ - (ensemble.baseHamiltonian.1 + (ensemble.impurityPotential ω).1) +
        (ensemble.impurityPotential ω).1
    rw [sub_add_eq_sub_sub, sub_add_cancel]

/-- A single exact resolvent differs from the clean resolvent by at most a first-order
impurity contribution, uniformly at a fixed nonzero signed regulator. -/
theorem norm_configurationGreen_sub_free_le
    (energy regulator : ℝ) (hregulator : regulator ≠ 0) (ω : Ω)
    (potentialBound : ℝ)
    (hpotential : ‖(ensemble.impurityPotential ω).1‖ ≤ potentialBound) :
    ‖ensemble.configurationGreenOfRegulator energy regulator ω -
        ensemble.freeGreenOfRegulator energy regulator‖ ≤
      (|regulator|⁻¹) ^ 2 * potentialBound := by
  exact (ensemble.configurationGreenOfRegulator_isSelfEnergy energy regulator hregulator ω).norm_sub_le
    (ensemble.norm_freeGreenOfRegulator_le energy regulator hregulator)
    (norm_resolvent_spectralParameterOfRegulator_le
      (ensemble.configurationHamiltonian ω).1
      (ensemble.configurationHamiltonian ω).2 energy regulator hregulator) hpotential

/-- Exact finite-ensemble third-order remainder of the centered resolvent expansion.

For any nonzero signed regulator, the averaged resolvent equals the clean Green operator
plus the quadratic contribution `G₀ C₂(G₀) G₀` and a *specified* remainder
containing three impurity potentials and one exact configuration Green operator.

This is an identity, not an asymptotic expansion or an error estimate. A norm bound
requires additional quantitative control of the impurity potentials and resolvents. -/
theorem averagedGreenOfRegulator_eq_secondOrder_add_remainder_of_centered
    (energy regulator : ℝ) (hregulator : regulator ≠ 0)
    (hcentered : ensemble.IsCentered) :
    ensemble.averagedGreenOfRegulator energy regulator =
      ensemble.freeGreenOfRegulator energy regulator +
        ensemble.freeGreenOfRegulator energy regulator *
          ensemble.secondMoment (ensemble.freeGreenOfRegulator energy regulator) *
            ensemble.freeGreenOfRegulator energy regulator +
        ensemble.average (fun ω =>
          ensemble.freeGreenOfRegulator energy regulator *
            (ensemble.impurityPotential ω).1 *
            ensemble.freeGreenOfRegulator energy regulator *
            (ensemble.impurityPotential ω).1 *
            ensemble.configurationGreenOfRegulator energy regulator ω *
            (ensemble.impurityPotential ω).1 *
            ensemble.freeGreenOfRegulator energy regulator) := by
  let G₀ := ensemble.freeGreenOfRegulator energy regulator
  let V : Ω → H →L[ℂ] H := fun ω => (ensemble.impurityPotential ω).1
  let G : Ω → H →L[ℂ] H :=
    fun ω => ensemble.configurationGreenOfRegulator energy regulator ω
  let remainder : Ω → H →L[ℂ] H :=
    fun ω => G₀ * V ω * G₀ * V ω * G ω * V ω * G₀
  let sandwich := ((ContinuousLinearMap.mulLeftRight ℂ (H →L[ℂ] H)) G₀ G₀).toLinearMap
  have hpoint : G = (fun _ => G₀) + (fun ω => sandwich (V ω)) +
      (fun ω => sandwich (V ω * G₀ * V ω)) + remainder := by
    funext ω
    have h := ensemble.configurationGreenOfRegulator_isSelfEnergy energy regulator hregulator ω
    simpa only [Pi.add_apply, G, G₀, V, remainder, sandwich, ContinuousLinearMap.coe_coe,
      ContinuousLinearMap.mulLeftRight_apply, mul_add, mul_assoc, add_assoc] using
        h.leftDyson_secondOrder.trans
          (congrArg (fun x => G₀ + G₀ * V ω * G₀ + G₀ * V ω * G₀ * V ω * x) h.rightDyson)
  have hmean : ensemble.average V = 0 := hcentered
  change ensemble.average G = G₀ +
    sandwich (ensemble.secondMoment G₀) + ensemble.average remainder
  rw [hpoint, map_add, map_add, map_add, ensemble.average_const, ← ensemble.map_average sandwich V,
    ← ensemble.map_average sandwich (fun ω => V ω * G₀ * V ω), hmean, map_zero, add_zero,
    ensemble.secondMoment_eq_average]

/-- The linear Dyson insertion uses the clean propagator on both sides. -/
noncomputable def firstDysonInsertionOfRegulator (energy regulator : ℝ) (ω : Ω) : H →L[ℂ] H :=
  let G₀ := ensemble.freeGreenOfRegulator energy regulator
  G₀ * (ensemble.impurityPotential ω).1 * G₀

/-- Only the mean of the linear term vanishes under centering. -/
theorem average_firstDysonInsertion_eq_zero (energy regulator : ℝ) (hcentered : ensemble.IsCentered) :
    ensemble.average (ensemble.firstDysonInsertionOfRegulator energy regulator) = 0 := by
  let G₀ := ensemble.freeGreenOfRegulator energy regulator
  let sandwich := ((ContinuousLinearMap.mulLeftRight ℂ (H →L[ℂ] H)) G₀ G₀).toLinearMap
  change ensemble.average (fun ω => sandwich (ensemble.impurityPotential ω).1) = 0
  rw [← ensemble.map_average, hcentered, map_zero]

/-- Configuration-wise Dyson remainder about the clean propagator, before centering. -/
theorem norm_configurationGreen_sub_firstDyson_sub_free_le
    (energy regulator : ℝ) (hregulator : regulator ≠ 0) (ω : Ω) (potentialBound : ℝ)
    (hpotential : ‖(ensemble.impurityPotential ω).1‖ ≤ potentialBound) :
    ‖ensemble.configurationGreenOfRegulator energy regulator ω -
      ensemble.firstDysonInsertionOfRegulator energy regulator ω -
      ensemble.freeGreenOfRegulator energy regulator‖ ≤ |regulator|⁻¹ ^ 3 * potentialBound ^ 2 := by
  have hfree := ensemble.norm_freeGreenOfRegulator_le energy regulator hregulator
  have hdyson := sub_eq_iff_eq_add'.mpr
    (ensemble.configurationGreenOfRegulator_isSelfEnergy energy regulator hregulator ω).leftDyson
  have hdiff := ensemble.norm_configurationGreen_sub_free_le
    energy regulator hregulator ω potentialBound hpotential
  rw [sub_right_comm, hdyson, firstDysonInsertionOfRegulator, ← mul_sub]
  exact (norm_mul_le_of_le (norm_mul_le_of_le hfree hpotential) hdiff).trans_eq (by ring)

/-- The exact centered configuration-wise resolvent fluctuation differs from the
first Dyson insertion `G₀ Vω G₀` by at most `2 |γ|⁻³ M²`. In particular,
this controls a centered random operator, not an averaged Born–Dyson closure. -/
theorem norm_configurationGreen_fluctuation_sub_firstDyson_le
    (energy regulator : ℝ) (hregulator : regulator ≠ 0)
    (hcentered : ensemble.IsCentered) (ω : Ω)
    (potentialBound : ℝ)
    (hpotential : ∀ ξ, ‖(ensemble.impurityPotential ξ).1‖ ≤ potentialBound) :
    ‖(ensemble.configurationGreenOfRegulator energy regulator ω -
        ensemble.averagedGreenOfRegulator energy regulator) -
      ensemble.firstDysonInsertionOfRegulator energy regulator ω‖ ≤
      2 * (|regulator|⁻¹) ^ 3 * potentialBound ^ 2 := by
  let G := ensemble.configurationGreenOfRegulator energy regulator
  let A := ensemble.firstDysonInsertionOfRegulator energy regulator
  have h := ensemble.law.norm_sub_finiteWeightedAverage_le_of_forall (G - A)
    (ensemble.freeGreenOfRegulator energy regulator) _ (fun ξ =>
      ensemble.norm_configurationGreen_sub_firstDyson_sub_free_le energy regulator
        hregulator ξ potentialBound (hpotential ξ)) ω
  change ‖G ω - A ω - ensemble.average (G - A)‖ ≤ _ at h
  rw [map_sub, ensemble.average_firstDysonInsertion_eq_zero energy regulator hcentered,
    sub_zero, sub_right_comm] at h
  rw [mul_assoc (2 : ℝ)]
  exact h

/-- Fixed-regulator norm bound on the exact finite-ensemble cubic remainder appearing
in the centered resolvent expansion, independent of a separate centering hypothesis. -/
theorem norm_thirdOrderRemainder_le_thirdNormMoment
    (energy regulator : ℝ) (hregulator : regulator ≠ 0) :
    ‖ensemble.average (fun ω =>
      ensemble.freeGreenOfRegulator energy regulator *
        (ensemble.impurityPotential ω).1 *
        ensemble.freeGreenOfRegulator energy regulator *
        (ensemble.impurityPotential ω).1 *
        ensemble.configurationGreenOfRegulator energy regulator ω *
        (ensemble.impurityPotential ω).1 *
        ensemble.freeGreenOfRegulator energy regulator)‖ ≤
      |regulator|⁻¹ ^ 4 * ensemble.impurityThirdNormMoment := by
  let B : ℝ := |regulator|⁻¹
  let G₀ := ensemble.freeGreenOfRegulator energy regulator
  let V : Ω → H →L[ℂ] H := fun ω => (ensemble.impurityPotential ω).1
  let G : Ω → H →L[ℂ] H :=
    fun ω => ensemble.configurationGreenOfRegulator energy regulator ω
  let remainder : Ω → H →L[ℂ] H :=
    fun ω => G₀ * V ω * G₀ * V ω * G ω * V ω * G₀
  have hfree : ‖G₀‖ ≤ B :=
    ensemble.norm_freeGreenOfRegulator_le energy regulator hregulator
  have hpoint (ω : Ω) : ‖remainder ω‖ ≤ B ^ 4 * ‖V ω‖ ^ 3 := by
    have hconfig : ‖G ω‖ ≤ B :=
      norm_resolvent_spectralParameterOfRegulator_le
        (ensemble.configurationHamiltonian ω).1
        (ensemble.configurationHamiltonian ω).2 energy regulator hregulator
    have hleft : ‖G₀ * V ω‖ ≤ B * ‖V ω‖ := norm_mul_le_of_le hfree le_rfl
    have hright : ‖V ω * G₀‖ ≤ ‖V ω‖ * B := norm_mul_le_of_le le_rfl hfree
    calc
      ‖remainder ω‖ = ‖(G₀ * V ω) * (G₀ * V ω) * G ω * (V ω * G₀)‖ := by
        simp only [remainder, mul_assoc]
      _ ≤ (B * ‖V ω‖) * (B * ‖V ω‖) * B * (‖V ω‖ * B) :=
        norm_mul_le_of_le (norm_mul_le_of_le (norm_mul_le_of_le hleft hleft) hconfig) hright
      _ = B ^ 4 * ‖V ω‖ ^ 3 := by ring
  refine (LinearMap.norm_finiteWeightedAverage_le_sum_of_forall ensemble.law.weights
    ensemble.law.nonneg remainder _ hpoint).trans_eq ?_
  unfold impurityThirdNormMoment
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun ω _ => mul_left_comm _ _ _

/-- The exact quenched Green operator is within the third norm moment of its centered
second-order polynomial at every nonzero signed regulator. -/
theorem norm_averagedGreen_sub_secondOrder_le
    (energy regulator : ℝ) (hregulator : regulator ≠ 0)
    (hcentered : ensemble.IsCentered) :
    ‖ensemble.averagedGreenOfRegulator energy regulator -
      (ensemble.freeGreenOfRegulator energy regulator +
        ensemble.freeGreenOfRegulator energy regulator *
          ensemble.secondMoment (ensemble.freeGreenOfRegulator energy regulator) *
            ensemble.freeGreenOfRegulator energy regulator)‖ ≤
      |regulator|⁻¹ ^ 4 * ensemble.impurityThirdNormMoment := by
  rw [ensemble.averagedGreenOfRegulator_eq_secondOrder_add_remainder_of_centered
    energy regulator hregulator hcentered]
  simpa only [add_sub_cancel_left] using
    ensemble.norm_thirdOrderRemainder_le_thirdNormMoment energy regulator hregulator

/-- The imaginary part of the averaged resolvent quadratic form is the weighted sum of the
configuration identities in the convention `G(z) = (z - H)⁻¹`. -/
theorem im_inner_self_averagedGreenOfRegulator_apply
    (energy regulator : ℝ) (hregulator : regulator ≠ 0) (v : H) :
    (inner ℂ v (ensemble.averagedGreenOfRegulator energy regulator v)).im =
      -regulator *
        ∑ ω, ensemble.law.weights ω *
          ‖ensemble.configurationGreenOfRegulator energy regulator ω v‖ ^ 2 := by
  have him (ω : Ω) :
      (inner ℂ v (ensemble.configurationGreenOfRegulator energy regulator ω v)).im =
        -regulator * ‖ensemble.configurationGreenOfRegulator energy regulator ω v‖ ^ 2 := by
    simpa only [FiniteDisorderEnsemble.configurationGreenOfRegulator,
      spectralParameterOfRegulator_im] using
      QuantumTheory.im_inner_self_resolvent_apply
        (ensemble.configurationHamiltonian ω).1 (ensemble.configurationHamiltonian ω).2
        (spectralParameterOfRegulator energy regulator)
        (by simpa only [spectralParameterOfRegulator_im] using hregulator) v
  change (inner ℂ v ((∑ ω, (ensemble.law.weights ω : ℂ) •
    ensemble.configurationGreenOfRegulator energy regulator ω) v)).im = _
  simp only [sum_apply, smul_apply, inner_sum, inner_smul_right, Complex.im_sum,
    Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero, him]
  simp_rw [mul_left_comm (ensemble.law.weights _) (-regulator)]
  rw [← Finset.mul_sum]

/-- Average the uniform lower bound from the finite family of spectral shifts.
The constant does not require selecting a positive-weight configuration. -/
private theorem averagedGreenOfRegulator_antilipschitz
    (energy regulator : ℝ) (hregulator : regulator ≠ 0) :
    ∃ c : NNReal, AntilipschitzWith c (ensemble.averagedGreenOfRegulator energy regulator) := by
  let shift (ω : Ω) := algebraMap ℂ (H →L[ℂ] H) (spectralParameterOfRegulator energy regulator) -
    (ensemble.configurationHamiltonian ω).1
  let G := ensemble.configurationGreenOfRegulator energy regulator
  obtain ⟨B, hB⟩ := Finite.exists_le (fun ω => ‖shift ω‖ ^ 2)
  let K := max 1 B
  have hK : 0 < K := lt_max_of_lt_left zero_lt_one
  refine ⟨_, antilipschitz_of_abs_im_inner_lower _ _ (div_pos (abs_pos.mpr hregulator) hK) ?_⟩
  intro v
  have hpoint (ω : Ω) : ‖v‖ ^ 2 ≤ K * ‖G ω v‖ ^ 2 := by
    have hleft : shift ω * G ω = 1 :=
      spectralShift_mul_resolvent_spectralParameterOfRegulator
        (ensemble.configurationHamiltonian ω).1
        (ensemble.configurationHamiltonian ω).2 energy regulator hregulator
    have h := (shift ω).le_opNorm (G ω v)
    rw [← mul_apply_eq_comp, hleft, one_apply_eq_self] at h
    have hs := pow_le_pow_left₀ (norm_nonneg v) h 2
    rw [mul_pow] at hs
    exact hs.trans (mul_le_mul_of_nonneg_right ((hB ω).trans (le_max_right _ _)) (sq_nonneg _))
  rw [ensemble.im_inner_self_averagedGreenOfRegulator_apply energy regulator hregulator,
    abs_mul, abs_neg, div_mul_eq_mul_div, div_le_iff₀ hK, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  rw [mul_comm _ K]
  calc
    ‖v‖ ^ 2 = ∑ ω, ensemble.law.weights ω * ‖v‖ ^ 2 := by
      rw [← Finset.sum_mul, ensemble.law.total_of_fintype, one_mul]
    _ ≤ ∑ ω, ensemble.law.weights ω * (K * ‖G ω v‖ ^ 2) :=
      Finset.sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left (hpoint ω) (ensemble.law.weights_nonneg ω)
    _ = K * ∑ ω, ensemble.law.weights ω * ‖G ω v‖ ^ 2 := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun ω _ => mul_left_comm _ _ _
    _ ≤ _ := mul_le_mul_of_nonneg_left (le_abs_self _) hK.le

/-- At any nonzero signed regulator the exact averaged Green operator is a unit in arbitrary
Hilbert-space dimension. -/
theorem averagedGreenOfRegulator_isUnit
    (energy regulator : ℝ) (hregulator : regulator ≠ 0) :
    IsUnit (ensemble.averagedGreenOfRegulator energy regulator) := by
  obtain ⟨_, hanti⟩ := ensemble.averagedGreenOfRegulator_antilipschitz
    energy regulator hregulator
  obtain ⟨_, hopp⟩ := ensemble.averagedGreenOfRegulator_antilipschitz
    energy (-regulator) (neg_ne_zero.mpr hregulator)
  apply QuantumTheory.isUnit_of_antilipschitz_of_star_injective _ hanti
  simpa only [ensemble.star_averagedGreenOfRegulator] using hopp.injective

/-- Canonical exact finite-disorder self-energy at an arbitrary nonzero signed regulator. -/
noncomputable def exactSelfEnergyOfRegulator
    (energy regulator : ℝ) (hregulator : regulator ≠ 0) : H →L[ℂ] H :=
  let hunit := ensemble.averagedGreenOfRegulator_isUnit energy regulator hregulator
  (algebraMap ℂ (H →L[ℂ] H) (spectralParameterOfRegulator energy regulator) -
      ensemble.baseHamiltonian.1) - (↑(hunit.unit⁻¹) : H →L[ℂ] H)

/-- At a nonzero signed regulator, the canonical exact self-energy is the unique self-energy
satisfying the exact two-sided Dyson relation for the clean and disorder-averaged Green operators. -/
theorem isSelfEnergy_iff_eq_exactSelfEnergyOfRegulator
    (energy regulator : ℝ) (hregulator : regulator ≠ 0) (selfEnergy : H →L[ℂ] H) :
    IsSelfEnergy
        (ensemble.freeGreenOfRegulator energy regulator)
        (ensemble.averagedGreenOfRegulator energy regulator)
        selfEnergy ↔
      selfEnergy = ensemble.exactSelfEnergyOfRegulator energy regulator hregulator := by
  have hunit := ensemble.averagedGreenOfRegulator_isUnit energy regulator hregulator
  exact IsSelfEnergy.iff_eq_inverse_sub_inverse
    (spectralShift_mul_resolvent_spectralParameterOfRegulator
      ensemble.baseHamiltonian.1 ensemble.baseHamiltonian.2 energy regulator hregulator)
    (resolvent_spectralParameterOfRegulator_mul_spectralShift
      ensemble.baseHamiltonian.1 ensemble.baseHamiltonian.2 energy regulator hregulator)
    hunit.val_inv_mul hunit.mul_val_inv

/-- The canonical exact finite-disorder self-energy satisfies the exact two-sided Dyson relation at
any nonzero signed regulator. -/
theorem exactSelfEnergyOfRegulator_isSelfEnergy
    (energy regulator : ℝ) (hregulator : regulator ≠ 0) :
    IsSelfEnergy
      (ensemble.freeGreenOfRegulator energy regulator)
      (ensemble.averagedGreenOfRegulator energy regulator)
      (ensemble.exactSelfEnergyOfRegulator energy regulator hregulator) := by
  exact (ensemble.isSelfEnergy_iff_eq_exactSelfEnergyOfRegulator
    energy regulator hregulator _).2 rfl

/-- The imaginary part of the exact self-energy on the image of the averaged resolvent
is the signed variance of the resolvent vectors. -/
theorem im_inner_exactSelfEnergyOfRegulator_apply_averagedGreen
    (energy regulator : ℝ) (hregulator : regulator ≠ 0) (v : H) :
    let G := ensemble.averagedGreenOfRegulator energy regulator
    (inner ℂ (G v) (ensemble.exactSelfEnergyOfRegulator energy regulator hregulator (G v))).im =
      -regulator * ∑ ω, ensemble.law.weights ω *
        ‖ensemble.configurationGreenOfRegulator energy regulator ω v - G v‖ ^ 2 := by
  intro G
  let selfEnergy := ensemble.exactSelfEnergyOfRegulator energy regulator hregulator
  let z := spectralParameterOfRegulator energy regulator
  have hG : IsUnit G := ensemble.averagedGreenOfRegulator_isUnit energy regulator hregulator
  have hshift : (algebraMap ℂ (H →L[ℂ] H) z - ensemble.baseHamiltonian.1 - selfEnergy) * G = 1 := by
    dsimp only [selfEnergy, z, exactSelfEnergyOfRegulator]
    rw [sub_sub_cancel]
    exact hG.val_inv_mul
  have him := QuantumTheory.im_inner_self_rightInverse_apply
    ensemble.baseHamiltonian.1 selfEnergy G ensemble.baseHamiltonian.2 z hshift v
  dsimp only [G, z] at him
  rw [spectralParameterOfRegulator_im,
    ensemble.im_inner_self_averagedGreenOfRegulator_apply energy regulator hregulator v] at him
  let F := fun ω => ensemble.configurationGreenOfRegulator energy regulator ω v
  have hmean : LinearMap.finiteWeightedAverage ensemble.law.weights F = G v :=
    (ensemble.map_average (ContinuousLinearMap.apply ℂ H v).toLinearMap _).symm
  have hvar := LinearMap.sum_mul_norm_sub_finiteWeightedAverage_sq_add ensemble.law.weights
    ensemble.law.total_of_fintype F (0 : H)
  simp only [hmean, sub_zero] at hvar
  change -regulator * (∑ ω, ensemble.law.weights ω * ‖F ω‖ ^ 2) =
    (inner ℂ (G v) (selfEnergy (G v))).im - regulator * ‖G v‖ ^ 2 at him
  rw [← hvar, mul_add] at him
  change (inner ℂ (G v) (selfEnergy (G v))).im =
    -regulator * ∑ ω, ensemble.law.weights ω * ‖F ω - G v‖ ^ 2
  linarith only [him]

/-- The exact averaged-Dyson self-energy is dissipative in the signed half-plane. -/
theorem exactSelfEnergyOfRegulator_dissipative
    (energy regulator : ℝ) (hregulator : regulator ≠ 0) (v : H) :
    regulator * (inner ℂ v (ensemble.exactSelfEnergyOfRegulator energy regulator hregulator v)).im ≤
      0 := by
  obtain ⟨w, rfl⟩ := (ContinuousLinearMap.isUnit_iff_bijective.mp
    (ensemble.averagedGreenOfRegulator_isUnit energy regulator hregulator)).2 v
  rw [ensemble.im_inner_exactSelfEnergyOfRegulator_apply_averagedGreen
    energy regulator hregulator w, ← mul_assoc, mul_neg, ← pow_two, neg_mul]
  exact neg_nonpos.mpr (mul_nonneg (sq_nonneg _) (Finset.sum_nonneg fun ω _ =>
    mul_nonneg (ensemble.law.weights_nonneg ω) (sq_nonneg _)))


/-- Exact disorder average of a two-operator insertion with a fixed middle vertex. -/
noncomputable def averagedOperatorInsertion
    (left right : Ω → H →L[ℂ] H) (vertex : H →L[ℂ] H) : H →L[ℂ] H :=
  ensemble.average (fun ω => left ω * vertex * right ω)

/-- Connected disorder insertion, centered separately in both operator factors. -/
noncomputable def connectedOperatorInsertion
    (left right : Ω → H →L[ℂ] H) (vertex : H →L[ℂ] H) : H →L[ℂ] H :=
  ensemble.average (fun ω =>
    (left ω - ensemble.average left) * vertex *
      (right ω - ensemble.average right))

/-- Exact two-operator decomposition. The correction is the covariance of the two operator
families, with their noncommutative order and the middle vertex preserved. -/
theorem averagedOperatorInsertion_eq_mean_add_connected
    (left right : Ω → H →L[ℂ] H) (vertex : H →L[ℂ] H) :
    ensemble.averagedOperatorInsertion left right vertex =
      ensemble.average left * vertex * ensemble.average right +
        ensemble.connectedOperatorInsertion left right vertex := by
  let B : (H →L[ℂ] H) →ₗ[ℂ] (H →L[ℂ] H) →ₗ[ℂ] (H →L[ℂ] H) :=
    (LinearMap.mul ℂ (H →L[ℂ] H)).comp
      ((LinearMap.mul ℂ (H →L[ℂ] H)).flip vertex)
  exact LinearMap.finiteWeightedSum_bilinear_eq_mean_add_centered
    (fun ω => (ensemble.law.weights ω : ℂ))
    (by exact_mod_cast ensemble.law.total_of_fintype) B left right

/-- Exact connected two-Green insertion (disorder covariance), not a ladder approximation. -/
noncomputable def connectedTwoGreenInsertionOfRegulators
    (energyLeft regulatorLeft energyRight regulatorRight : ℝ)
    (vertex : H →L[ℂ] H) : H →L[ℂ] H :=
  ensemble.connectedOperatorInsertion
    (fun ω => ensemble.configurationGreenOfRegulator energyLeft regulatorLeft ω)
    (fun ω => ensemble.configurationGreenOfRegulator energyRight regulatorRight ω)
    vertex

/-- The two operator families may be controlled around arbitrary deterministic
reference operators. Hilbert-space variance avoids any pointwise centering factor. -/
theorem norm_connectedOperatorInsertion_le
    (L R : Ω → H →L[ℂ] H) (vertex L₀ R₀ : H →L[ℂ] H) {a b : ℝ}
    (hL : ∀ ω, ‖L ω - L₀‖ ≤ a) (hR : ∀ ω, ‖R ω - R₀‖ ≤ b) :
    ‖ensemble.connectedOperatorInsertion L R vertex‖ ≤ a * ‖vertex‖ * b := by
  obtain ⟨ω⟩ := ensemble.law.nonempty
  have ha := (norm_nonneg _).trans (hL ω)
  have hb := (norm_nonneg _).trans (hR ω)
  -- Recenter only the left factor at L₀; the right fluctuation has zero mean.
  have h := ensemble.averagedOperatorInsertion_eq_mean_add_connected
    (L - fun _ => L₀) (R - fun _ => ensemble.average R) vertex
  simp only [connectedOperatorInsertion, map_sub, ensemble.average_const, sub_self,
    mul_zero, zero_add, Pi.sub_apply, sub_zero, sub_sub_sub_cancel_right] at h
  unfold connectedOperatorInsertion
  rw [← h]
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x => ?_
  let d := fun ω => (R ω - ensemble.average R) x
  have hd : ∑ ω, ensemble.law.weights ω * ‖d ω‖ ≤ b * ‖x‖ := by
    have hpoint (ω : Ω) : ‖R ω x - R₀ x‖ ≤ b * ‖x‖ :=
      ((R ω - R₀).le_opNorm x).trans (mul_le_mul_of_nonneg_right
        (hR ω) (norm_nonneg _))
    simpa only [d, sub_apply, average, LinearMap.finiteWeightedAverage,
      LinearMap.finiteWeightedSum_apply, sum_apply, smul_apply] using
      ensemble.law.sum_norm_sub_finiteWeightedAverage_le_of_forall (fun ω => R ω x) (R₀ x)
        (b * ‖x‖) hpoint
  have hpoint (ω : Ω) : ‖(L ω - L₀) (vertex (d ω))‖ ≤ a * ‖vertex‖ * ‖d ω‖ := by
    rw [mul_assoc]
    exact ((L ω - L₀).le_opNorm _).trans (mul_le_mul
      (hL ω) (vertex.le_opNorm _) (norm_nonneg _) ha)
  have havg := LinearMap.norm_finiteWeightedAverage_le_sum_of_forall ensemble.law.weights
    ensemble.law.nonneg _ _ hpoint
  rw [show (∑ ω, ensemble.law.weights ω * (a * ‖vertex‖ * ‖d ω‖)) =
    a * ‖vertex‖ * (∑ ω, ensemble.law.weights ω * ‖d ω‖) from by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _] at havg
  refine le_trans ?_ (havg.trans (mul_le_mul_of_nonneg_left hd
    (mul_nonneg ha (norm_nonneg _))) |>.trans_eq (mul_assoc _ _ _).symm)
  simp only [d, averagedOperatorInsertion, average, LinearMap.finiteWeightedAverage,
    LinearMap.finiteWeightedSum_apply, sum_apply, smul_apply, Pi.sub_apply,
    mul_apply_eq_comp, le_refl]

/-- Exact connected two-Green disorder insertion is quadratically bounded at two
independent nonzero regulators for a uniform operator-norm potential bound.

This is a **nonasymptotic** estimate for exact disorder covariance, *not* an identification
with a noncrossing Born-ladder vertex. No assumption `E[V]=0` is required. -/
theorem norm_connectedTwoGreenInsertion_le_uniformPotential_sq
    (energyLeft regulatorLeft energyRight regulatorRight : ℝ)
    (hregLeft : regulatorLeft ≠ 0) (hregRight : regulatorRight ≠ 0)
    (vertex : H →L[ℂ] H)
    (potentialBound : ℝ)
    (hpotential : ∀ ω, ‖(ensemble.impurityPotential ω).1‖ ≤ potentialBound) :
    ‖ensemble.connectedTwoGreenInsertionOfRegulators
        energyLeft regulatorLeft energyRight regulatorRight vertex‖ ≤
      ((|regulatorLeft|⁻¹) ^ 2 * potentialBound) * ‖vertex‖ *
        ((|regulatorRight|⁻¹) ^ 2 * potentialBound) := by
  exact ensemble.norm_connectedOperatorInsertion_le _ _ vertex
    (ensemble.freeGreenOfRegulator energyLeft regulatorLeft)
    (ensemble.freeGreenOfRegulator energyRight regulatorRight)
    (fun ω => ensemble.norm_configurationGreen_sub_free_le
      energyLeft regulatorLeft hregLeft ω potentialBound (hpotential ω))
    (fun ω => ensemble.norm_configurationGreen_sub_free_le
      energyRight regulatorRight hregRight ω potentialBound (hpotential ω))


end FiniteDisorderEnsemble

end
end QuantumTheory
