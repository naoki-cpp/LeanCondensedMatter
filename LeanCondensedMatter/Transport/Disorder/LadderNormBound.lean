import LeanCondensedMatter.Math.Analysis.Inequalities.FiniteAverage
import LeanCondensedMatter.Transport.Disorder.FirstRungNormBound
import Mathlib.Analysis.Normed.Ring.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Tactic.Ring

set_option linter.style.header false

/-!
# Microscopic operator norm and geometric tail of a finite-disorder ladder

The exact finite second moment `C₂(X)=E[Vω X Vω]` and the associated linear
ladder `L(X)=C₂(Gᴸ X Gᴿ)` are bounded in terms of the uniform microscopic
potential norm `M`. In particular, for clean signed-regulator propagators,

```text
‖L‖ ≤ M² / (|γL| |γR|).
```

When the right-hand side is strictly below one, the bounded ladder has a
Neumann-invertible shift `I-L`. Finite ladder iterates converge to the
resummed vertex with a geometric error bound at every truncation order. No diagrammatic identification with exact disorder
averaging or vanishing-regulator limit is implied.
-/

namespace QuantumTheory.Transport

noncomputable section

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
  have hiter : finiteLadderVertex ladder bareVertex n = step^[n + 1] 0 := by
    induction n with
    | zero => simp [finiteLadderVertex, step]
    | succ n ih =>
      rw [Function.iterate_succ_apply' step (n + 1) 0, finiteLadderVertex]
      exact congrArg step ih
  have hdist := hc.toLipschitzWith.dist_iterate_succ_le_geometric 0 (n + 1)
  rw [Function.iterate_succ_apply' step (n + 1) 0] at hdist
  rw [hiter, ← dist_eq_norm]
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

variable {H Ω : Type*}
variable [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable [Fintype Ω]

namespace FiniteDisorderEnsemble

variable (ensemble : FiniteDisorderEnsemble (H := H) (Ω := Ω))

/-- Microscopic norm control of the exact finite second-moment action. -/
theorem norm_secondMoment_le_uniformPotential_sq
    (kernel : H →L[ℂ] H) (potentialBound : ℝ)
    (hpotential : ∀ ω, ‖(ensemble.impurityPotential ω).1‖ ≤ potentialBound) :
    ‖ensemble.secondMoment kernel‖ ≤
      potentialBound ^ 2 * ‖kernel‖ := by
  have hbound : 0 ≤ potentialBound :=
    ensemble.uniformPotentialBound_nonneg potentialBound hpotential
  rw [ensemble.secondMoment_eq_average]
  apply LinearMap.norm_finiteWeightedAverage_le_of_forall ensemble.probability
    ensemble.probability_nonneg ensemble.probability_sum _ _
  intro ω
  let impurity := (ensemble.impurityPotential ω).1
  have hp : ‖impurity‖ ≤ potentialBound := hpotential ω
  change ‖impurity * kernel * impurity‖ ≤
    potentialBound ^ 2 * ‖kernel‖
  calc
    ‖impurity * kernel * impurity‖ ≤
        ‖impurity‖ * ‖kernel‖ * ‖impurity‖ :=
      norm_mul₃_le
    _ ≤ potentialBound * ‖kernel‖ * potentialBound := by
      gcongr
    _ = potentialBound ^ 2 * ‖kernel‖ := by ring

/-- The supplied finite covariance ladder has norm at most
`M² ‖Gᴸ‖ ‖Gᴿ‖`, without Gaussian or momentum-space assumptions. -/
theorem norm_retardedAdvancedLadderCLM_le_uniformPotential_sq
    (leftGreen rightGreen : H →L[ℂ] H)
    (potentialBound : ℝ)
    (hpotential : ∀ ω, ‖(ensemble.impurityPotential ω).1‖ ≤ potentialBound) :
    ‖ensemble.retardedAdvancedLadderCLM leftGreen rightGreen‖ ≤
      potentialBound ^ 2 * ‖leftGreen‖ * ‖rightGreen‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _
    (by positivity)
  intro vertex
  change ‖ensemble.secondMoment (leftGreen * vertex * rightGreen)‖ ≤
    (potentialBound ^ 2 * ‖leftGreen‖ * ‖rightGreen‖) * ‖vertex‖
  calc
    ‖ensemble.secondMoment (leftGreen * vertex * rightGreen)‖ ≤
        potentialBound ^ 2 * ‖leftGreen * vertex * rightGreen‖ :=
      ensemble.norm_secondMoment_le_uniformPotential_sq
        _ potentialBound hpotential
    _ ≤ potentialBound ^ 2 *
        (‖leftGreen‖ * ‖vertex‖ * ‖rightGreen‖) :=
      mul_le_mul_of_nonneg_left (norm_mul₃_le) (sq_nonneg _)
    _ = (potentialBound ^ 2 * ‖leftGreen‖ * ‖rightGreen‖) *
        ‖vertex‖ := by ring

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
  let freeLeft := ensemble.freeGreenOfRegulator energyLeft regulatorLeft
  let freeRight := ensemble.freeGreenOfRegulator energyRight regulatorRight
  let leftBound : ℝ := |regulatorLeft|⁻¹
  let rightBound : ℝ := |regulatorRight|⁻¹
  have hleft : ‖freeLeft‖ ≤ leftBound :=
    norm_resolvent_spectralParameterOfRegulator_le
      ensemble.baseHamiltonian.1 ensemble.baseHamiltonian.2
      energyLeft regulatorLeft hregLeft
  have hright : ‖freeRight‖ ≤ rightBound :=
    norm_resolvent_spectralParameterOfRegulator_le
      ensemble.baseHamiltonian.1 ensemble.baseHamiltonian.2
      energyRight regulatorRight hregRight
  change ‖ensemble.retardedAdvancedLadderCLM freeLeft freeRight‖ ≤
    potentialBound ^ 2 * leftBound * rightBound
  calc
    _ ≤ potentialBound ^ 2 * ‖freeLeft‖ * ‖freeRight‖ :=
      ensemble.norm_retardedAdvancedLadderCLM_le_uniformPotential_sq
        freeLeft freeRight potentialBound hpotential
    _ ≤ _ := by gcongr

/-- The microscopic condition `M²/(|γL| |γR|)<1` makes
`I - L` invertible on the bounded-operator space. -/
theorem isUnit_one_sub_freeGreenLadder_of_smallPotential
    (energyLeft regulatorLeft energyRight regulatorRight : ℝ)
    (hregLeft : regulatorLeft ≠ 0) (hregRight : regulatorRight ≠ 0)
    (potentialBound : ℝ)
    (hpotential : ∀ ω, ‖(ensemble.impurityPotential ω).1‖ ≤ potentialBound)
    (hsmall : potentialBound ^ 2 * |regulatorLeft|⁻¹ *
        |regulatorRight|⁻¹ < 1) :
    IsUnit (1 - ensemble.retardedAdvancedLadderCLM
      (ensemble.freeGreenOfRegulator energyLeft regulatorLeft)
      (ensemble.freeGreenOfRegulator energyRight regulatorRight)) := by
  exact isUnit_one_sub_of_norm_lt_one
    (lt_of_le_of_lt
      (ensemble.norm_freeGreenLadder_le_uniformPotential_sq
        energyLeft regulatorLeft energyRight regulatorRight
        hregLeft hregRight potentialBound hpotential) hsmall)

end FiniteDisorderEnsemble

end
end QuantumTheory.Transport
