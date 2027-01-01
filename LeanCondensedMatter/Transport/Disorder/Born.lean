import LeanCondensedMatter.QuantumTheory.GreenFunction.SelfEnergy
import LeanCondensedMatter.Math.OperatorTheory.AffineFixedPoint
import LeanCondensedMatter.Math.Analysis.Inequalities.FiniteAverage
import LeanCondensedMatter.Math.LinearAlgebra.FiniteAverage
import LeanCondensedMatter.Math.OperatorTheory.Spectral.Resolvent
import LeanCondensedMatter.QuantumTheory.Disorder.Finite
import LeanCondensedMatter.QuantumTheory.Disorder.Resolvent
import LeanCondensedMatter.QuantumTheory.GreenFunction.Resolvent
import Mathlib.Analysis.Normed.Ring.Basic
import Mathlib.Tactic.Ring
import LeanCondensedMatter.Transport.Disorder.Ladder
import Mathlib.Analysis.Normed.Operator.Mul
import Mathlib.Tactic.Abel
import Mathlib.Tactic.GCongr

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

For a uniform impurity bound `M` and inverse absolute regulators `B_L`, `B_R`,
the clean first ladder rung approximates the centered connected insertion to cubic order.
If `q = M² B_L B_R < 1`, the resummed vertex includes the bare source and adds a
higher-rung error bounded by `B_L B_R q² ‖J‖ / (1 − q)`.
The disconnected product stays separate ([Pokorný and Janiš, Eq. (3)](https://arxiv.org/pdf/1209.6128#page=2));
the dressed vertex already includes the bare source, `Υ = J + L(Υ)`
([Sinitsyn et al., Fig. 2 and Eq. (11)](https://arxiv.org/pdf/cond-mat/0602598#page=2)).
No SCBA closure, diffusion pole or DC limit is asserted.
-/

namespace QuantumTheory
open Transport

open scoped BigOperators

noncomputable section

variable {H Ω : Type*}
variable [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable [Fintype Ω]

namespace Transport
section

variable (H₀ : Observable H) (C₂ : (H →L[ℂ] H) →L[ℂ] (H →L[ℂ] H))

/-- First-Born self-energy `E[V G₀ V]` (Piraud, Pezzé and Sanchez-Palencia,
arXiv:1211.5872, Eq. (38)), with the clean resolvent at signed regulator `γ`.
Centering makes this the leading self-energy term, not a self-consistent closure. -/
noncomputable def bornSelfEnergyOfRegulator
    (energy regulator : ℝ) : H →L[ℂ] H :=
  C₂ (resolvent H₀.1 (spectralParameterOfRegulator energy regulator))

/-- The first-Born self-energy has the dissipative sign of the clean resolvent. -/
theorem bornSelfEnergyOfRegulator_dissipative
    (energy regulator : ℝ) (hregulator : regulator ≠ 0)
    (hdiss : ∀ K : H →L[ℂ] H, (∀ v, regulator * (inner ℂ v (K v)).im ≤ 0) →
      ∀ v, regulator * (inner ℂ v (C₂ K v)).im ≤ 0) (ψ : H) :
    regulator * (inner ℂ ψ (bornSelfEnergyOfRegulator H₀ C₂ energy regulator ψ)).im ≤ 0 := by
  unfold bornSelfEnergyOfRegulator
  apply hdiss
  intro v
  rw [QuantumTheory.im_inner_self_resolvent_apply _ H₀.2 _
    (by simpa only [spectralParameterOfRegulator_im] using hregulator),
    spectralParameterOfRegulator_im, ← mul_assoc, mul_neg, neg_mul]
  exact neg_nonpos.mpr (mul_nonneg (mul_self_nonneg _) (sq_nonneg _))

/-- Adjointing the first-Born self-energy reverses the signed regulator. -/
theorem star_bornSelfEnergyOfRegulator
    (hstar : ∀ K, C₂ (star K) = star (C₂ K))
    (energy regulator : ℝ) :
    star (bornSelfEnergyOfRegulator H₀ C₂ energy regulator) =
      bornSelfEnergyOfRegulator H₀ C₂ energy (-regulator) := by
  unfold bornSelfEnergyOfRegulator
  rw [← hstar,
    star_resolvent_spectralParameterOfRegulator _ H₀.2]

end
end Transport

namespace FiniteDisorderEnsemble

variable (ensemble : FiniteDisorderEnsemble (H := H) (Ω := Ω))

/-- For a scalar impurity on the whole state space, the Born term is
`E[u²] G₀`. This uses the raw second moment, not a variance unless centered.
An internal-space identity alone does not specify spatial disorder correlations
(cf. Ado et al., arXiv:1710.09354, Eqs. (1)–(2)). -/
theorem bornSelfEnergyOfRegulator_of_scalar
    (amplitude : Ω → ℝ)
    (hscalar : ∀ ω, (ensemble.impurityPotential ω).1 =
      (amplitude ω : ℂ) • (1 : H →L[ℂ] H))
    (energy regulator : ℝ) :
    bornSelfEnergyOfRegulator ensemble.baseHamiltonian ensemble.secondMoment energy regulator =
      ensemble.scalarSecondMomentStrength amplitude • ensemble.freeGreenOfRegulator energy regulator := by
  rw [bornSelfEnergyOfRegulator, freeGreenOfRegulator,
    ensemble.secondMoment_eq_scalarSecondMomentStrength_smul_id amplitude hscalar,
    smul_apply, ContinuousLinearMap.id_apply]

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
          bornSelfEnergyOfRegulator ensemble.baseHamiltonian ensemble.secondMoment energy regulator *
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

/-- Normalized third absolute operator-norm moment of the finite impurity ensemble. -/
noncomputable def impurityThirdNormMoment : ℝ :=
  ∑ ω, ensemble.law.weights ω * ‖(ensemble.impurityPotential ω).1‖ ^ 3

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
second-order Born approximation at every nonzero signed regulator. -/
theorem norm_averagedGreen_sub_bornSecondOrder_le
    (energy regulator : ℝ) (hregulator : regulator ≠ 0)
    (hcentered : ensemble.IsCentered) :
    ‖ensemble.averagedGreenOfRegulator energy regulator -
      (ensemble.freeGreenOfRegulator energy regulator +
        ensemble.freeGreenOfRegulator energy regulator *
          bornSelfEnergyOfRegulator ensemble.baseHamiltonian ensemble.secondMoment energy regulator *
            ensemble.freeGreenOfRegulator energy regulator)‖ ≤
      |regulator|⁻¹ ^ 4 * ensemble.impurityThirdNormMoment := by
  rw [ensemble.averagedGreenOfRegulator_eq_born_add_exactRemainder_of_centered
    energy regulator hregulator hcentered]
  simpa only [add_sub_cancel_left] using
    ensemble.norm_exactBornRemainder_le_thirdNormMoment energy regulator hregulator

/-- Explicit microscopic fixed-regulator sufficient bound for small ladder norm.
The clean resolvents have norms at most the inverse absolute regulators. -/
theorem norm_freeGreenLadder_le_uniformPotential_sq
    (energyLeft regulatorLeft energyRight regulatorRight : ℝ)
    (hregLeft : regulatorLeft ≠ 0) (hregRight : regulatorRight ≠ 0)
    (potentialBound : ℝ)
    (hpotential : ∀ ω, ‖(ensemble.impurityPotential ω).1‖ ≤ potentialBound) :
    ‖retardedAdvancedLadderCLM ensemble.secondMoment
      (ensemble.freeGreenOfRegulator energyLeft regulatorLeft)
      (ensemble.freeGreenOfRegulator energyRight regulatorRight)‖ ≤
      potentialBound ^ 2 * |regulatorLeft|⁻¹ * |regulatorRight|⁻¹ := by
  have hmoment : ‖ensemble.secondMoment‖ ≤ potentialBound ^ 2 :=
    ensemble.norm_secondMoment_le.trans <| by
      rw [← one_mul (potentialBound ^ 2), ← ensemble.law.total_of_fintype, Finset.sum_mul]
      exact Finset.sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (norm_nonneg _) (hpotential ω) 2) (ensemble.law.weights_nonneg ω)
  refine (norm_retardedAdvancedLadderCLM_le ensemble.secondMoment _ _).trans ?_
  exact mul_le_mul (mul_le_mul hmoment
    (ensemble.norm_freeGreenOfRegulator_le _ _ hregLeft) (norm_nonneg _) (sq_nonneg _))
    (ensemble.norm_freeGreenOfRegulator_le _ _ hregRight) (norm_nonneg _) (by positivity)

/-- The first rung is the average of a pair of first-order Dyson insertions.
It uses the clean Green operators to contract the raw second moment (a covariance
for centered disorder); compare Piraud et al., arXiv:1211.5872, Eqs. (48)–(49).
The full irreducible vertex of Eq. (17) is not identified with this Born term. -/
theorem firstBornTwoGreenRungOfRegulators_eq_average_firstDyson
    (energyLeft regulatorLeft energyRight regulatorRight : ℝ)
    (vertex : H →L[ℂ] H) :
    let L := ensemble.freeGreenOfRegulator energyLeft regulatorLeft
    let R := ensemble.freeGreenOfRegulator energyRight regulatorRight
    L * retardedAdvancedLadderCLM ensemble.secondMoment L R vertex * R =
      ensemble.average (fun ω =>
        ensemble.firstDysonInsertionOfRegulator energyLeft regulatorLeft ω * vertex *
          ensemble.firstDysonInsertionOfRegulator energyRight regulatorRight ω) := by
  intro L R
  simpa only [retardedAdvancedLadderCLM_apply, ensemble.secondMoment_eq_average,
    firstDysonInsertionOfRegulator, ContinuousLinearMap.coe_coe,
    ContinuousLinearMap.mulLeftRight_apply, mul_assoc, L, R] using
    ensemble.map_average ((ContinuousLinearMap.mulLeftRight ℂ (H →L[ℂ] H)) L R).toLinearMap
      (fun ω => (ensemble.impurityPotential ω).1 * (L * vertex * R) *
        (ensemble.impurityPotential ω).1)

/-- Exact connected two-Green insertion differs from the first Born covariance rung
by at most a *cubic* expression in a uniform impurity-norm bound. The bound is
independent of the Hilbert-space dimension and requires no Gaussian moments.

Write `Bᴸ = |γᴸ|⁻¹` and `Bᴿ = |γᴿ|⁻¹`. The right-hand side equals
`((Bᴸ)^3 (Bᴿ)^2 + (Bᴸ)^2 (Bᴿ)^3) M³ ‖J‖`.
This estimate alone does not control higher rungs or vanishing broadening. -/
theorem norm_connectedTwoGreen_sub_firstBornRung_le_cubic
    (energyLeft regulatorLeft energyRight regulatorRight : ℝ)
    (hregLeft : regulatorLeft ≠ 0) (hregRight : regulatorRight ≠ 0)
    (hcentered : ensemble.IsCentered)
    (vertex : H →L[ℂ] H)
    (potentialBound : ℝ)
    (hpotential : ∀ ω, ‖(ensemble.impurityPotential ω).1‖ ≤ potentialBound) :
    let L₀ := ensemble.freeGreenOfRegulator energyLeft regulatorLeft
    let R₀ := ensemble.freeGreenOfRegulator energyRight regulatorRight
    ‖ensemble.connectedTwoGreenInsertionOfRegulators
        energyLeft regulatorLeft energyRight regulatorRight vertex -
      L₀ * retardedAdvancedLadderCLM ensemble.secondMoment L₀ R₀ vertex * R₀‖ ≤
      ((|regulatorLeft|⁻¹) ^ 3 * potentialBound ^ 2) *
          ‖vertex‖ * ((|regulatorRight|⁻¹) ^ 2 * potentialBound) +
      ((|regulatorLeft|⁻¹) ^ 2 * potentialBound) * ‖vertex‖ *
          ((|regulatorRight|⁻¹) ^ 3 * potentialBound ^ 2) := by
  intro L₀ R₀
  rw [ensemble.firstBornTwoGreenRungOfRegulators_eq_average_firstDyson]
  let L := ensemble.configurationGreenOfRegulator energyLeft regulatorLeft
  let R := ensemble.configurationGreenOfRegulator energyRight regulatorRight
  let A := ensemble.firstDysonInsertionOfRegulator energyLeft regulatorLeft
  let B := ensemble.firstDysonInsertionOfRegulator energyRight regulatorRight
  have hA : ensemble.average A = 0 :=
    ensemble.average_firstDysonInsertion_eq_zero _ _ hcentered
  have hB : ensemble.average B = 0 :=
    ensemble.average_firstDysonInsertion_eq_zero _ _ hcentered
  have hsplit : ensemble.connectedOperatorInsertion L R vertex -
      ensemble.average (fun ω => A ω * vertex * B ω) =
      ensemble.connectedOperatorInsertion (L - A) R vertex +
      ensemble.connectedOperatorInsertion A (R - B) vertex := by
    simp only [connectedOperatorInsertion, map_sub, hA, hB, sub_zero]
    rw [← map_sub, ← map_add]
    apply congrArg ensemble.average
    funext ω
    simp only [Pi.sub_apply, Pi.add_apply, sub_mul, mul_sub]
    abel
  unfold connectedTwoGreenInsertionOfRegulators
  rw [hsplit]
  have hfree := ensemble.norm_freeGreenOfRegulator_le energyLeft regulatorLeft hregLeft
  have hfirst (ω : Ω) : ‖A ω - 0‖ ≤ |regulatorLeft|⁻¹ ^ 2 * potentialBound := by
    rw [sub_zero, sq, mul_right_comm]
    exact norm_mul_le_of_le (norm_mul_le_of_le hfree (hpotential ω)) hfree
  have herr (E γ : ℝ) (hγ : γ ≠ 0) (ω : Ω) :=
    ensemble.norm_configurationGreen_sub_firstDyson_sub_free_le
      E γ hγ ω potentialBound (hpotential ω)
  exact norm_add_le_of_le
    (ensemble.norm_connectedOperatorInsertion_le (L - A) R vertex L₀ R₀
      (herr energyLeft regulatorLeft hregLeft) (fun ω =>
        ensemble.norm_configurationGreen_sub_free_le energyRight regulatorRight
          hregRight ω potentialBound (hpotential ω)))
    (ensemble.norm_connectedOperatorInsertion_le A (R - B) vertex 0 R₀ hfirst
      (herr energyRight regulatorRight hregRight))

/-- Compare the connected insertion to the ladder correction via the first Born rung.
The microscopic smallness condition supplies the inverse and bounds the higher rungs. -/
theorem norm_connectedTwoGreen_sub_resummedFreeLadder_le
    (energyLeft regulatorLeft energyRight regulatorRight : ℝ)
    (hregLeft : regulatorLeft ≠ 0) (hregRight : regulatorRight ≠ 0)
    (hcentered : ensemble.IsCentered)
    (vertex : H →L[ℂ] H)
    (potentialBound : ℝ)
    (hpotential : ∀ ω, ‖(ensemble.impurityPotential ω).1‖ ≤ potentialBound)
    (hsmall : potentialBound ^ 2 * |regulatorLeft|⁻¹ *
        |regulatorRight|⁻¹ < 1) :
    ‖ensemble.connectedTwoGreenInsertionOfRegulators
        energyLeft regulatorLeft energyRight regulatorRight vertex -
      ensemble.freeGreenOfRegulator energyLeft regulatorLeft *
        (Ring.inverse (1 - retardedAdvancedLadderCLM ensemble.secondMoment
            (ensemble.freeGreenOfRegulator energyLeft regulatorLeft)
            (ensemble.freeGreenOfRegulator energyRight regulatorRight)) vertex - vertex) *
        ensemble.freeGreenOfRegulator energyRight regulatorRight‖ ≤
      (((|regulatorLeft|⁻¹) ^ 3 * potentialBound ^ 2) *
          ‖vertex‖ * ((|regulatorRight|⁻¹) ^ 2 * potentialBound) +
        ((|regulatorLeft|⁻¹) ^ 2 * potentialBound) * ‖vertex‖ *
          ((|regulatorRight|⁻¹) ^ 3 * potentialBound ^ 2)) +
      (|regulatorLeft|⁻¹ * |regulatorRight|⁻¹) *
        ((potentialBound ^ 2 * |regulatorLeft|⁻¹ * |regulatorRight|⁻¹) ^ 2 /
          (1 - potentialBound ^ 2 * |regulatorLeft|⁻¹ * |regulatorRight|⁻¹) *
          ‖vertex‖) := by
  let freeLeft := ensemble.freeGreenOfRegulator energyLeft regulatorLeft
  let freeRight := ensemble.freeGreenOfRegulator energyRight regulatorRight
  let ladder := retardedAdvancedLadderCLM ensemble.secondMoment freeLeft freeRight
  let connected := ensemble.connectedTwoGreenInsertionOfRegulators
    energyLeft regulatorLeft energyRight regulatorRight vertex
  let firstRung := freeLeft * ladder vertex * freeRight
  let leftBound : ℝ := |regulatorLeft|⁻¹
  let rightBound : ℝ := |regulatorRight|⁻¹
  let q : ℝ := potentialBound ^ 2 * leftBound * rightBound
  have hleft : ‖freeLeft‖ ≤ leftBound :=
    ensemble.norm_freeGreenOfRegulator_le energyLeft regulatorLeft hregLeft
  have hright : ‖freeRight‖ ≤ rightBound :=
    ensemble.norm_freeGreenOfRegulator_le energyRight regulatorRight hregRight
  have hq : ‖ladder‖ ≤ q :=
    ensemble.norm_freeGreenLadder_le_uniformPotential_sq
      energyLeft regulatorLeft energyRight regulatorRight
      hregLeft hregRight potentialBound hpotential
  have hinvertible : IsUnit (1 - ladder) := isUnit_one_sub_of_norm_lt_one (hq.trans_lt hsmall)
  let dressed := Ring.inverse (1 - ladder) vertex
  let truncated := (fun v : H →L[ℂ] H => vertex + ladder v)^[2] 0
  have htail : ‖truncated - dressed‖ ≤
      q ^ 2 / (1 - q) * ‖vertex‖ :=
    ContinuousLinearMap.norm_iterate_affine_sub_inverse_one_sub_le ladder hinvertible vertex q hq hsmall 2
  rw [← sub_add_sub_cancel connected firstRung (freeLeft * (dressed - vertex) * freeRight)]
  refine (norm_add_le _ _).trans (add_le_add
    (ensemble.norm_connectedTwoGreen_sub_firstBornRung_le_cubic
      energyLeft regulatorLeft energyRight regulatorRight
      hregLeft hregRight hcentered vertex potentialBound hpotential) ?_)
  have hdiff :
      firstRung - freeLeft * (dressed - vertex) * freeRight =
        freeLeft * (truncated - dressed) * freeRight := by
    dsimp only [firstRung]
    rw [← sub_mul, ← mul_sub, sub_sub_eq_add_sub, add_comm (ladder vertex)]
    simp only [truncated, Function.iterate_succ_apply',
      Function.iterate_zero_apply, map_zero, add_zero]
  rw [hdiff]
  refine norm_mul₃_le.trans ?_
  rw [mul_right_comm]
  gcongr

end FiniteDisorderEnsemble

end
end QuantumTheory
