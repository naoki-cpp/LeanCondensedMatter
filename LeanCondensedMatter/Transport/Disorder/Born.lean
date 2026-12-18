import LeanCondensedMatter.Math.Analysis.Inequalities.FiniteAverage
import LeanCondensedMatter.Math.LinearAlgebra.FiniteAverage
import LeanCondensedMatter.Math.OperatorTheory.Spectral.Resolvent
import LeanCondensedMatter.Transport.Disorder.Moments
import LeanCondensedMatter.Transport.Disorder.Resolvent
import LeanCondensedMatter.Transport.Resolvent.Basic
import Mathlib.Analysis.Normed.Ring.Basic
import Mathlib.Tactic.NthRewrite
import Mathlib.Tactic.Ring

set_option linter.style.header false

/-!
# Finite-disorder Born expansion

The first-Born self-energy is the second moment applied to the clean Green operator.
Here `γ` is an arbitrary nonzero signed regulator in the estimates; physical branches use
`γ = side.regulator η`. [Piraud, Pezzé and Sanchez-Palencia, Eqs. (2)–(3)](https://arxiv.org/pdf/1211.5872#page=6)
give the ordered resolvent identity. Finite substitution suffices here; no series convergence
is used.

The first insertion `G₀ Vω G₀` controls configuration fluctuations to second order and averages
to zero under centering. The centered second-order averaged Green function has an exact
cubic remainder bounded by `|γ|⁻⁴ E[‖Vω‖³]`. The estimates are not uniform at vanishing
regulator and do not identify the Born self-energy with the exact or self-consistent one.
-/

namespace QuantumTheory
namespace Transport

open scoped BigOperators

noncomputable section

variable {H Ω : Type*}
variable [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable [Fintype Ω]

namespace FiniteDisorderEnsemble

variable (ensemble : FiniteDisorderEnsemble (H := H) (Ω := Ω))

private theorem average_sandwich
    (left right : H →L[ℂ] H) (term : Ω → H →L[ℂ] H) :
    ensemble.average (fun ω => left * term ω * right) =
      left * ensemble.average term * right :=
  (LinearMap.map_finiteWeightedSum (fun ω => (ensemble.probability ω : ℂ))
    ((ContinuousLinearMap.mulLeftRight ℂ (H →L[ℂ] H)) left right).toLinearMap term).symm

/-- First-Born self-energy `E[V G₀ V]` (Piraud, Pezzé and Sanchez-Palencia,
arXiv:1211.5872, Eq. (38)), with the clean resolvent at signed regulator `γ`.
Centering makes this the leading self-energy term, not a self-consistent closure. -/
noncomputable def bornSelfEnergyOfRegulator
    (energy regulator : ℝ) : H →L[ℂ] H :=
  ensemble.secondMoment (ensemble.freeGreenOfRegulator energy regulator)

/-- For a scalar impurity on the whole state space, the Born term is
`E[u²] G₀`. This uses the raw second moment, not a variance unless centered.
An internal-space identity alone does not specify spatial disorder correlations
(cf. Ado et al., arXiv:1710.09354, Eqs. (1)–(2)). -/
theorem bornSelfEnergyOfRegulator_of_scalar
    (amplitude : Ω → ℝ)
    (hscalar : ∀ ω, (ensemble.impurityPotential ω).1 =
      (amplitude ω : ℂ) • (1 : H →L[ℂ] H))
    (energy regulator : ℝ) :
    ensemble.bornSelfEnergyOfRegulator energy regulator =
      ensemble.scalarSecondMomentStrength amplitude • ensemble.freeGreenOfRegulator energy regulator := by
  rw [bornSelfEnergyOfRegulator,
    ensemble.secondMoment_eq_scalarSecondMomentStrength_smul_id amplitude hscalar,
    smul_apply, ContinuousLinearMap.id_apply]

/-- The first-Born self-energy has the dissipative sign of the clean resolvent. -/
theorem bornSelfEnergyOfRegulator_dissipative
    (energy regulator : ℝ) (hregulator : regulator ≠ 0) (ψ : H) :
    regulator * (inner ℂ ψ (ensemble.bornSelfEnergyOfRegulator energy regulator ψ)).im ≤ 0 := by
  unfold bornSelfEnergyOfRegulator
  apply ensemble.secondMoment_dissipative
  intro v
  unfold freeGreenOfRegulator
  rw [QuantumTheory.im_inner_self_resolvent_apply _ ensemble.baseHamiltonian.2 _
    (by simpa only [spectralParameterOfRegulator_im] using hregulator),
    spectralParameterOfRegulator_im, ← mul_assoc, mul_neg, neg_mul]
  exact neg_nonpos.mpr (mul_nonneg (mul_self_nonneg _) (sq_nonneg _))

/-- Adjointing the first-Born self-energy reverses the signed regulator. -/
theorem star_bornSelfEnergyOfRegulator
    (energy regulator : ℝ) :
    star (ensemble.bornSelfEnergyOfRegulator energy regulator) =
      ensemble.bornSelfEnergyOfRegulator energy (-regulator) := by
  unfold bornSelfEnergyOfRegulator freeGreenOfRegulator
  rw [← ensemble.secondMoment_star,
    star_resolvent_spectralParameterOfRegulator _ ensemble.baseHamiltonian.2]

/-- Exact finite-ensemble third-order remainder of the centered Born expansion.

For any nonzero signed regulator, the averaged resolvent equals the clean Green operator
plus the first nonzero Born contribution `G₀ C₂(G₀) G₀` and a *specified* remainder
containing three impurity potentials and one exact configuration Green operator.

This is an identity, not an asymptotic expansion or an error estimate. A norm bound
requires additional quantitative control of the impurity potentials and resolvents. -/
theorem averagedGreenOfRegulator_eq_born_add_exactRemainder_of_centered
    (energy regulator : ℝ) (hregulator : regulator ≠ 0)
    (hcentered : ensemble.IsCentered) :
    ensemble.averagedGreenOfRegulator energy regulator =
      ensemble.freeGreenOfRegulator energy regulator +
        ensemble.freeGreenOfRegulator energy regulator *
          ensemble.bornSelfEnergyOfRegulator energy regulator *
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
  have hpoint : G = (fun _ => G₀) + (fun ω => G₀ * V ω * G₀) +
      (fun ω => G₀ * (V ω * G₀ * V ω) * G₀) + remainder := by
    funext ω
    have h := ensemble.configurationGreenOfRegulator_isSelfEnergy energy regulator hregulator ω
    dsimp only [Pi.add_apply, G, G₀, V, remainder]
    nth_rw 1 [h.leftDyson_secondOrder, h.rightDyson]
    simp only [mul_add, mul_assoc, add_assoc]
  have hmean : ensemble.average V = 0 := hcentered
  change ensemble.average G = G₀ +
    G₀ * ensemble.secondMoment G₀ * G₀ + ensemble.average remainder
  rw [hpoint, map_add, map_add, map_add, ensemble.average_const, ensemble.average_sandwich,
    hmean, mul_zero, zero_mul, add_zero, ensemble.average_sandwich, ensemble.secondMoment_eq_average]

/-- The linear Dyson insertion uses the clean propagator on both sides. -/
noncomputable def firstDysonInsertionOfRegulator (energy regulator : ℝ) (ω : Ω) : H →L[ℂ] H :=
  let G₀ := ensemble.freeGreenOfRegulator energy regulator
  G₀ * (ensemble.impurityPotential ω).1 * G₀

/-- Only the mean of the linear term vanishes under centering. -/
theorem average_firstDysonInsertion_eq_zero (energy regulator : ℝ) (hcentered : ensemble.IsCentered) :
    ensemble.average (ensemble.firstDysonInsertionOfRegulator energy regulator) = 0 := by
  let G₀ := ensemble.freeGreenOfRegulator energy regulator
  let V := fun ω => (ensemble.impurityPotential ω).1
  have h : ensemble.average (ensemble.firstDysonInsertionOfRegulator energy regulator) =
      G₀ * ensemble.average V * G₀ := ensemble.average_sandwich G₀ G₀ V
  rw [h, show ensemble.average V = 0 from hcentered, mul_zero, zero_mul]

/-- Configuration-wise Dyson remainder about the clean propagator, before centering. -/
theorem norm_configurationGreen_sub_firstDyson_sub_free_le
    (energy regulator : ℝ) (hregulator : regulator ≠ 0) (ω : Ω) (potentialBound : ℝ)
    (hpotential : ‖(ensemble.impurityPotential ω).1‖ ≤ potentialBound) :
    ‖ensemble.configurationGreenOfRegulator energy regulator ω -
      ensemble.firstDysonInsertionOfRegulator energy regulator ω -
      ensemble.freeGreenOfRegulator energy regulator‖ ≤ |regulator|⁻¹ ^ 3 * potentialBound ^ 2 := by
  let G₀ := ensemble.freeGreenOfRegulator energy regulator
  have hfree : ‖G₀‖ ≤ |regulator|⁻¹ :=
    norm_resolvent_spectralParameterOfRegulator_le
      ensemble.baseHamiltonian.1 ensemble.baseHamiltonian.2 energy regulator hregulator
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
  have h := LinearMap.norm_sub_finiteWeightedAverage_le_of_forall ensemble.probability
    ensemble.probability_nonneg ensemble.probability_sum (G - A)
    (ensemble.freeGreenOfRegulator energy regulator) _ (fun ξ =>
      ensemble.norm_configurationGreen_sub_firstDyson_sub_free_le energy regulator
        hregulator ξ potentialBound (hpotential ξ)) ω
  change ‖G ω - A ω - ensemble.average (G - A)‖ ≤ _ at h
  rw [map_sub, ensemble.average_firstDysonInsertion_eq_zero energy regulator hcentered,
    sub_zero, sub_right_comm] at h
  rw [mul_assoc (2 : ℝ)]
  exact h

/-- Normalized third absolute operator-norm moment of the finite impurity ensemble. -/
noncomputable def impurityThirdNormMoment : ℝ :=
  ∑ ω, ensemble.probability ω * ‖(ensemble.impurityPotential ω).1‖ ^ 3

/-- Fixed-regulator norm bound on the exact finite-ensemble cubic remainder appearing
in the centered Born expansion, independent of a separate centering hypothesis. -/
theorem norm_exactBornRemainder_le_thirdNormMoment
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
    norm_resolvent_spectralParameterOfRegulator_le
      ensemble.baseHamiltonian.1 ensemble.baseHamiltonian.2 energy regulator hregulator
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
  refine (LinearMap.norm_finiteWeightedAverage_le_sum_of_forall ensemble.probability
    ensemble.probability_nonneg remainder _ hpoint).trans_eq ?_
  unfold impurityThirdNormMoment
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun ω _ => mul_left_comm _ _ _

/-- The exact quenched Green operator is within the third norm moment of its centered
second-order Born approximation at every nonzero signed regulator. -/
theorem norm_averagedGreen_sub_bornSecondOrder_le
    (energy regulator : ℝ) (hregulator : regulator ≠ 0)
    (hcentered : ensemble.IsCentered) :
    ‖ensemble.averagedGreenOfRegulator energy regulator -
      (ensemble.freeGreenOfRegulator energy regulator +
        ensemble.freeGreenOfRegulator energy regulator *
          ensemble.bornSelfEnergyOfRegulator energy regulator *
            ensemble.freeGreenOfRegulator energy regulator)‖ ≤
      |regulator|⁻¹ ^ 4 * ensemble.impurityThirdNormMoment := by
  rw [ensemble.averagedGreenOfRegulator_eq_born_add_exactRemainder_of_centered
    energy regulator hregulator hcentered]
  simpa only [add_sub_cancel_left] using
    ensemble.norm_exactBornRemainder_le_thirdNormMoment energy regulator hregulator

end FiniteDisorderEnsemble

end
end Transport
end QuantumTheory
