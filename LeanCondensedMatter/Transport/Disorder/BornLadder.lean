import LeanCondensedMatter.Math.Analysis.Inequalities.FiniteAverage
import LeanCondensedMatter.Transport.Disorder.Ladder
import LeanCondensedMatter.Transport.Disorder.LinearizedFluctuation
import LeanCondensedMatter.Transport.Disorder.Moments
import LeanCondensedMatter.Transport.Disorder.Resolvent
import LeanCondensedMatter.Transport.Disorder.TwoGreen
import Mathlib.Analysis.Normed.Operator.Mul
import Mathlib.Analysis.Normed.Ring.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Tactic.Abel
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Ring

set_option linter.style.header false

/-!
# Born ladder corrections to the two-Green covariance

For finite disorder, `‖Vω‖ ≤ M` and nonzero signed regulators, put
`B_L = |γL|⁻¹`, `B_R = |γR|⁻¹` and `q = M² B_L B_R`. The microscopic
norm bound `‖L‖ ≤ q` makes `I-L` Neumann-invertible when `q < 1` and the
finite iterates converge geometrically. Invertibility alone does not ensure
convergence. For centered disorder the clean first rung
`G₀ᴸ C₂(G₀ᴸ J G₀ᴿ) G₀ᴿ` approximates the connected insertion to cubic order in `M`
without a smallness assumption. If `q < 1`, replacing it by `G₀ᴸ (Υ − J) G₀ᴿ` adds
at most `B_L B_R q² ‖J‖ / (1 − q)` to the bound.

The disconnected product is separate ([Pokorný and Janiš, Eq. (3)](https://arxiv.org/pdf/1209.6128#page=2)):
the dressed vertex already includes the bare source, `Υ = J + L(Υ)`
([Sinitsyn et al., Fig. 2 and Eq. (11)](https://arxiv.org/pdf/cond-mat/0602598#page=2)).
Only the decomposition is shared. The fixed-regulator estimates with clean propagators
do not identify a continuum SCBA vertex, diffusion pole, or DC Hall limit.
-/

namespace QuantumTheory.Transport

noncomputable section

section GeometricConvergence

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]

/-- After `n` ladder rungs beyond the bare vertex, the error is bounded by
`q^(n+1) ‖J‖ / (1-q)`. The bare vertex is the first iterate of the affine
Bethe–Salpeter update starting at zero. Invertibility supplies the fixed point;
the separate norm bound ensures this iteration approximates it. -/
theorem norm_finiteLadderVertex_sub_resummedLadderVertex_le
    (ladder : V →L[ℂ] V) (hinvertible : IsUnit (1 - ladder))
    (bareVertex : V) (q : ℝ)
    (hq : ‖ladder‖ ≤ q) (hsmall : q < 1) (n : ℕ) :
    ‖finiteLadderVertex ladder bareVertex n -
      resummedLadderVertex ladder hinvertible bareVertex‖ ≤
      q ^ (n + 1) / (1 - q) * ‖bareVertex‖ := by
  let step : V → V := fun v => bareVertex + ladder v
  let K : NNReal := ⟨q, (norm_nonneg ladder).trans hq⟩
  have hc : ContractingWith K step := by
    refine ⟨hsmall, LipschitzWith.of_dist_le_mul ?_⟩
    intro v w
    simp only [step, dist_eq_norm, add_sub_add_left_eq_sub, ← map_sub]
    exact (ladder.le_opNorm _).trans (mul_le_mul_of_nonneg_right hq (norm_nonneg _))
  have hfixed : Function.IsFixedPt step (resummedLadderVertex ladder hinvertible bareVertex) :=
    (resummedLadderVertex_fixedPoint ladder hinvertible bareVertex).symm
  have hdist := hc.toLipschitzWith.dist_iterate_succ_le_geometric 0 (n + 1)
  rw [Function.iterate_succ_apply' step (n + 1) 0] at hdist
  change ‖step^[n + 1] 0 - resummedLadderVertex ladder hinvertible bareVertex‖ ≤ _
  rw [← dist_eq_norm]
  refine (hc.dist_le_of_fixedPoint _ hfixed).trans ?_
  refine (div_le_div_of_nonneg_right hdist hc.one_sub_K_pos.le).trans_eq ?_
  simp only [step, map_zero, add_zero, dist_zero_left, show (K : ℝ) = q from rfl]
  ring

/-- Under strict norm contraction, finite ladder sums converge to the
inverse-defined vertex. No completeness hypothesis is needed when the inverse
is supplied. -/
theorem tendsto_finiteLadderVertex_of_norm_lt_one
    (ladder : V →L[ℂ] V) (hinvertible : IsUnit (1 - ladder))
    (bareVertex : V) (hsmall : ‖ladder‖ < 1) :
    Filter.Tendsto (finiteLadderVertex ladder bareVertex) Filter.atTop
      (nhds (resummedLadderVertex ladder hinvertible bareVertex)) := by
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  refine squeeze_zero (fun _ => norm_nonneg _)
    (norm_finiteLadderVertex_sub_resummedLadderVertex_le
      ladder hinvertible bareVertex ‖ladder‖ le_rfl hsmall) ?_
  have h := tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg ladder) hsmall
  simpa only [Function.comp_def, zero_div, zero_mul] using
    ((h.comp (Filter.tendsto_add_atTop_nat 1)).div_const (1 - ‖ladder‖)).mul_const ‖bareVertex‖

end GeometricConvergence

variable {H Ω : Type*}
variable [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable [Fintype Ω]

namespace FiniteDisorderEnsemble

variable (ensemble : FiniteDisorderEnsemble (H := H) (Ω := Ω))

/-- Retain the actual second-moment norm for the supplied-Green ladder.
The RA order is that of Sinitsyn et al., arXiv:cond-mat/0602598, Eq. (11);
the bound concerns the finite operator map, not their momentum integral. -/
theorem norm_retardedAdvancedLadderCLM_le (leftGreen rightGreen : H →L[ℂ] H) :
    ‖ensemble.retardedAdvancedLadderCLM leftGreen rightGreen‖ ≤
      ‖ensemble.secondMoment‖ * ‖leftGreen‖ * ‖rightGreen‖ := by
  rw [retardedAdvancedLadderCLM, mul_assoc]
  exact (ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_mul_of_nonneg_left
    (ContinuousLinearMap.opNorm_mulLeftRight_apply_apply_le ℂ _ _ _) (norm_nonneg _))

/-- Explicit microscopic fixed-regulator sufficient bound for small ladder norm.
The clean resolvents have norms at most the inverse absolute regulators. -/
theorem norm_freeGreenLadder_le_uniformPotential_sq
    (energyLeft regulatorLeft energyRight regulatorRight : ℝ)
    (hregLeft : regulatorLeft ≠ 0) (hregRight : regulatorRight ≠ 0)
    (potentialBound : ℝ)
    (hpotential : ∀ ω, ‖(ensemble.impurityPotential ω).1‖ ≤ potentialBound) :
    ‖ensemble.retardedAdvancedLadderCLM
      (ensemble.freeGreenOfRegulator energyLeft regulatorLeft)
      (ensemble.freeGreenOfRegulator energyRight regulatorRight)‖ ≤
      potentialBound ^ 2 * |regulatorLeft|⁻¹ * |regulatorRight|⁻¹ := by
  have hgreen (E γ : ℝ) (hγ : γ ≠ 0) :
      ‖ensemble.freeGreenOfRegulator E γ‖ ≤ |γ|⁻¹ :=
    norm_resolvent_spectralParameterOfRegulator_le
      ensemble.baseHamiltonian.1 ensemble.baseHamiltonian.2 E γ hγ
  have hmoment : ‖ensemble.secondMoment‖ ≤ potentialBound ^ 2 := by
    refine ensemble.norm_secondMoment_le.trans ?_
    calc
      _ ≤ ∑ ω, ensemble.probability ω * potentialBound ^ 2 :=
        Finset.sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (norm_nonneg _) (hpotential ω) 2) (ensemble.probability_nonneg ω)
      _ = _ := by rw [← Finset.sum_mul, ensemble.probability_sum, one_mul]
  refine (ensemble.norm_retardedAdvancedLadderCLM_le _ _).trans ?_
  exact mul_le_mul (mul_le_mul hmoment (hgreen _ _ hregLeft) (norm_nonneg _) (sq_nonneg _))
    (hgreen _ _ hregRight) (norm_nonneg _) (by positivity)

/-- First rung from the raw second moment, a covariance for centered disorder.
This contracts the Born vertex `E[V ⊗ V]`
(Piraud et al., arXiv:1211.5872, §5.1, Eqs. (48)–(49)) with *clean* propagators;
the full irreducible vertex of Eq. (17) is not assumed to equal it. -/
noncomputable def firstBornTwoGreenRungOfRegulators
    (energyLeft regulatorLeft energyRight regulatorRight : ℝ)
    (vertex : H →L[ℂ] H) : H →L[ℂ] H :=
  let left := ensemble.freeGreenOfRegulator energyLeft regulatorLeft
  let right := ensemble.freeGreenOfRegulator energyRight regulatorRight
  left * ensemble.secondMoment (left * vertex * right) * right

/-- The first rung is the exact average of a pair of first-order Dyson insertions.
The order of all noncommuting operators is preserved. -/
theorem firstBornTwoGreenRungOfRegulators_eq_average_firstDyson
    (energyLeft regulatorLeft energyRight regulatorRight : ℝ)
    (vertex : H →L[ℂ] H) :
    ensemble.firstBornTwoGreenRungOfRegulators
        energyLeft regulatorLeft energyRight regulatorRight vertex =
      ensemble.average (fun ω =>
        ensemble.firstDysonInsertionOfRegulator energyLeft regulatorLeft ω * vertex *
          ensemble.firstDysonInsertionOfRegulator energyRight regulatorRight ω) := by
  let L := ensemble.freeGreenOfRegulator energyLeft regulatorLeft
  let R := ensemble.freeGreenOfRegulator energyRight regulatorRight
  simpa only [firstBornTwoGreenRungOfRegulators, ensemble.secondMoment_eq_average,
    firstDysonInsertionOfRegulator, average, LinearMap.finiteWeightedAverage,
    ContinuousLinearMap.coe_coe, ContinuousLinearMap.mulLeftRight_apply, mul_assoc, L, R] using
    (LinearMap.map_finiteWeightedSum (fun ω => (ensemble.probability ω : ℂ))
      ((ContinuousLinearMap.mulLeftRight ℂ (H →L[ℂ] H)) L R).toLinearMap
      (fun ω => (ensemble.impurityPotential ω).1 * (L * vertex * R) *
        (ensemble.impurityPotential ω).1))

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
    ‖ensemble.connectedTwoGreenInsertionOfRegulators
        energyLeft regulatorLeft energyRight regulatorRight vertex -
      ensemble.firstBornTwoGreenRungOfRegulators
        energyLeft regulatorLeft energyRight regulatorRight vertex‖ ≤
      ((|regulatorLeft|⁻¹) ^ 3 * potentialBound ^ 2) *
          ‖vertex‖ * ((|regulatorRight|⁻¹) ^ 2 * potentialBound) +
      ((|regulatorLeft|⁻¹) ^ 2 * potentialBound) * ‖vertex‖ *
          ((|regulatorRight|⁻¹) ^ 3 * potentialBound ^ 2) := by
  rw [ensemble.firstBornTwoGreenRungOfRegulators_eq_average_firstDyson]
  let L := ensemble.configurationGreenOfRegulator energyLeft regulatorLeft
  let R := ensemble.configurationGreenOfRegulator energyRight regulatorRight
  let L₀ := ensemble.freeGreenOfRegulator energyLeft regulatorLeft
  let R₀ := ensemble.freeGreenOfRegulator energyRight regulatorRight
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
  have hfree : ‖L₀‖ ≤ |regulatorLeft|⁻¹ :=
    norm_resolvent_spectralParameterOfRegulator_le
      ensemble.baseHamiltonian.1 ensemble.baseHamiltonian.2 energyLeft regulatorLeft hregLeft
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
        (resummedLadderVertex
          (ensemble.retardedAdvancedLadderCLM
            (ensemble.freeGreenOfRegulator energyLeft regulatorLeft)
            (ensemble.freeGreenOfRegulator energyRight regulatorRight))
          (isUnit_one_sub_of_norm_lt_one
            ((ensemble.norm_freeGreenLadder_le_uniformPotential_sq energyLeft regulatorLeft
              energyRight regulatorRight hregLeft hregRight potentialBound hpotential).trans_lt hsmall))
          vertex - vertex) *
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
  let ladder := ensemble.retardedAdvancedLadderCLM freeLeft freeRight
  let connected := ensemble.connectedTwoGreenInsertionOfRegulators
    energyLeft regulatorLeft energyRight regulatorRight vertex
  let firstRung := ensemble.firstBornTwoGreenRungOfRegulators
    energyLeft regulatorLeft energyRight regulatorRight vertex
  let leftBound : ℝ := |regulatorLeft|⁻¹
  let rightBound : ℝ := |regulatorRight|⁻¹
  let q : ℝ := potentialBound ^ 2 * leftBound * rightBound
  have hleft : ‖freeLeft‖ ≤ leftBound :=
    norm_resolvent_spectralParameterOfRegulator_le
      ensemble.baseHamiltonian.1 ensemble.baseHamiltonian.2
      energyLeft regulatorLeft hregLeft
  have hright : ‖freeRight‖ ≤ rightBound :=
    norm_resolvent_spectralParameterOfRegulator_le
      ensemble.baseHamiltonian.1 ensemble.baseHamiltonian.2
      energyRight regulatorRight hregRight
  have hq : ‖ladder‖ ≤ q :=
    ensemble.norm_freeGreenLadder_le_uniformPotential_sq
      energyLeft regulatorLeft energyRight regulatorRight
      hregLeft hregRight potentialBound hpotential
  have hinvertible : IsUnit (1 - ladder) := isUnit_one_sub_of_norm_lt_one (hq.trans_lt hsmall)
  let dressed := resummedLadderVertex ladder hinvertible vertex
  let truncated := finiteLadderVertex ladder vertex 1
  have htail : ‖truncated - dressed‖ ≤
      q ^ 2 / (1 - q) * ‖vertex‖ :=
    norm_finiteLadderVertex_sub_resummedLadderVertex_le ladder hinvertible vertex q hq hsmall 1
  rw [← sub_add_sub_cancel connected firstRung (freeLeft * (dressed - vertex) * freeRight)]
  refine (norm_add_le _ _).trans (add_le_add
    (ensemble.norm_connectedTwoGreen_sub_firstBornRung_le_cubic
      energyLeft regulatorLeft energyRight regulatorRight
      hregLeft hregRight hcentered vertex potentialBound hpotential) ?_)
  have hdiff :
      firstRung - freeLeft * (dressed - vertex) * freeRight =
        freeLeft * (truncated - dressed) * freeRight := by
    change freeLeft * ladder vertex * freeRight -
      freeLeft * (dressed - vertex) * freeRight = _
    rw [← sub_mul, ← mul_sub, sub_sub_eq_add_sub, add_comm (ladder vertex)]
    simp only [truncated, finiteLadderVertex, Function.iterate_succ_apply',
      Function.iterate_zero_apply, map_zero, add_zero]
  rw [hdiff]
  refine norm_mul₃_le.trans ?_
  rw [mul_right_comm]
  gcongr

end FiniteDisorderEnsemble

end
end QuantumTheory.Transport
