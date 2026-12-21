import LeanCondensedMatter.Transport.Disorder.Finite
import Mathlib.Logic.Function.Iterate
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Tactic.Ring

set_option linter.style.header false

/-!
# Retarded-advanced ladder algebra

This module owns the bounded algebra shared by non-crossing vertex corrections. For a finite
disorder ensemble and supplied retarded/advanced Green operators, the ladder action is

```text
L_RA(Γ) = C₂(Gᴿ Γ Gᴬ),
```

where `C₂ = E[V (·) V]` is the same canonical exact second-moment action used by the Born
self-energy. The ladder itself is represented as a bounded complex-linear map, so downstream clean,
SCBA, and other consumers can supply whichever Green operators their approximation requires.

Using the same second-moment kernel in the self-energy and vertex channels is motivated by the
conserving-approximation framework of Baym and Kadanoff, *Phys. Rev.* **124**, 287–299 (1961),
[doi:10.1103/PhysRev.124.287](https://doi.org/10.1103/PhysRev.124.287). No Φ-derivability or Ward
identity is asserted here.

The public algebra is intentionally small: the RA kernel, finite fixed-point iterates, and
conditional resummation on any normed complex coefficient space when `I - L` is a unit. The
fixed-point/resummation algebra is stated for an arbitrary complex normed space. Convergence of
the finite iterates requires a separate contraction bound, not just invertibility. No Born
approximation, Ward identity, SCBA closure, crossed diagram, or thermodynamic limit is asserted here.
-/

namespace QuantumTheory
namespace Transport

noncomputable section

namespace FiniteDisorderEnsemble

variable {H Ω : Type*}
variable [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable [Fintype Ω]
variable (ensemble : FiniteDisorderEnsemble (H := H) (Ω := Ω))

/-- Finite second-moment ladder map `Γ ↦ C₂(Gᴿ Γ Gᴬ)` for supplied left/right Green operators.
The same exact second moment owns both this map and the finite Born self-energy. -/
noncomputable def retardedAdvancedLadderCLM
    (retardedGreen advancedGreen : H →L[ℂ] H) :
    (H →L[ℂ] H) →L[ℂ] (H →L[ℂ] H) :=
  ensemble.secondMoment.comp
    ((ContinuousLinearMap.mulLeftRight ℂ (H →L[ℂ] H)) retardedGreen advancedGreen)

/-- Evaluation of the finite second-moment ladder is the expected operator insertion
`C₂(Gᴿ Γ Gᴬ)`. -/
@[simp]
theorem retardedAdvancedLadderCLM_apply
    (retardedGreen advancedGreen vertex : H →L[ℂ] H) :
    ensemble.retardedAdvancedLadderCLM retardedGreen advancedGreen vertex =
      ensemble.secondMoment (retardedGreen * vertex * advancedGreen) :=
  rfl

/-- Retain the actual second-moment norm for the supplied-Green ladder.
The RA order is that of Sinitsyn et al., arXiv:cond-mat/0602598, Eq. (11);
the bound concerns the finite operator map, not their momentum integral. -/
theorem norm_retardedAdvancedLadderCLM_le (leftGreen rightGreen : H →L[ℂ] H) :
    ‖ensemble.retardedAdvancedLadderCLM leftGreen rightGreen‖ ≤
      ‖ensemble.secondMoment‖ * ‖leftGreen‖ * ‖rightGreen‖ := by
  rw [retardedAdvancedLadderCLM, mul_assoc]
  exact (ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_mul_of_nonneg_left
    (ContinuousLinearMap.opNorm_mulLeftRight_apply_apply_le ℂ _ _ _) (norm_nonneg _))

end FiniteDisorderEnsemble

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]

/-- Finite fixed-point ladder iterate. `n = 0` is the bare vertex and each successor performs the
exact algebraic update `Γ ↦ J + L(Γ)`. -/
noncomputable def finiteLadderVertex
    (ladder : V →L[ℂ] V)
    (bareVertex : V) (n : ℕ) : V :=
  (fun v : V => bareVertex + ladder v)^[n + 1] 0

/-- For invertible `I - L`, the resummed vertex is a bounded complex-linear function
of the bare source. Invertibility alone does not assert convergence of the finite iterates. -/
noncomputable def resummedLadderVertex
    (ladder : V →L[ℂ] V) (hinvertible : IsUnit (1 - ladder)) : V →L[ℂ] V :=
  ↑(hinvertible.unit⁻¹)

/-- Invertibility of `I - L` identifies the resummed ladder vertex with the
unique solution of the fixed-point equation. -/
theorem eq_resummedLadderVertex_iff
    (ladder : V →L[ℂ] V) (hinvertible : IsUnit (1 - ladder))
    (bareVertex dressedVertex : V) :
    dressedVertex = resummedLadderVertex ladder hinvertible bareVertex ↔
      dressedVertex = bareVertex + ladder dressedVertex := by
  constructor
  · rintro rfl
    apply (sub_eq_iff_eq_add).mp
    change ((1 - ladder) * (↑(hinvertible.unit⁻¹) : V →L[ℂ] V)) bareVertex = bareVertex
    simpa using congrArg (fun T : V →L[ℂ] V => T bareVertex) hinvertible.mul_val_inv
  · intro hfixed
    have hshifted : (1 - ladder) dressedVertex = bareVertex := (sub_eq_iff_eq_add).2 hfixed
    unfold resummedLadderVertex
    rw [← hshifted, ← mul_apply_eq_comp, hinvertible.val_inv_mul, one_apply_eq_self]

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
  let dressed := resummedLadderVertex ladder hinvertible bareVertex
  have hc : ContractingWith K step :=
    ⟨hsmall, ((isometry_add_left bareVertex).lipschitzWith.comp ladder.lipschitzWith).weaken
      (by simpa only [one_mul] using (NNReal.coe_le_coe.mp hq : ‖ladder‖₊ ≤ K))⟩
  have hfixed : Function.IsFixedPt step dressed :=
    ((eq_resummedLadderVertex_iff ladder hinvertible bareVertex _).mp rfl).symm
  have hzero : dist (0 : V) dressed ≤ ‖bareVertex‖ / (1 - q) := by
    simpa only [step, map_zero, add_zero, dist_zero_left, show (K : ℝ) = q from rfl] using
      hc.dist_le_of_fixedPoint 0 hfixed
  have hiter := (hc.toLipschitzWith.iterate (n + 1)).dist_le_mul 0 dressed
  rw [show step^[n + 1] dressed = dressed from hfixed.iterate _, NNReal.coe_pow] at hiter
  rw [← dist_eq_norm]
  exact hiter.trans
    ((mul_le_mul_of_nonneg_left hzero (pow_nonneg K.2 _)).trans_eq (by ring))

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

end
end Transport
end QuantumTheory
