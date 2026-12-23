import Mathlib.Algebra.GroupWithZero.Units.Basic
import Mathlib.Analysis.Normed.Operator.Mul
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Logic.Function.Iterate
import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Tactic.Ring

set_option linter.style.header false

/-!
# Affine fixed-point equations for bounded linear maps
-/

namespace ContinuousLinearMap

noncomputable section

variable {𝕜 V : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup V] [NormedSpace 𝕜 V]

/-- For a unit shift `I - L`, its inverse applied to a source is exactly the
unique solution of the affine fixed-point equation. -/
theorem eq_inverse_one_sub_apply_iff
    (ladder : V →L[𝕜] V) (hinvertible : IsUnit (1 - ladder))
    (bareVertex dressedVertex : V) :
    dressedVertex = Ring.inverse (1 - ladder) bareVertex ↔
      dressedVertex = bareVertex + ladder dressedVertex := by
  rw [Ring.inverse_of_isUnit hinvertible]
  constructor
  · rintro rfl
    apply (sub_eq_iff_eq_add).mp
    change ((1 - ladder) * (↑(hinvertible.unit⁻¹) : V →L[𝕜] V)) bareVertex = bareVertex
    simpa using congrArg (fun T : V →L[𝕜] V => T bareVertex) hinvertible.mul_val_inv
  · intro hfixed
    have hshifted : (1 - ladder) dressedVertex = bareVertex := (sub_eq_iff_eq_add).2 hfixed
    rw [← hshifted, ← mul_apply_eq_comp, hinvertible.val_inv_mul, one_apply_eq_self]

/-- The error after n affine iterations starting from zero is bounded by
the geometric contraction estimate. Invertibility supplies the fixed point;
no completeness assumption is needed. -/
theorem norm_iterate_affine_sub_inverse_one_sub_le
    (ladder : V →L[𝕜] V) (hinvertible : IsUnit (1 - ladder))
    (bareVertex : V) (q : ℝ)
    (hq : ‖ladder‖ ≤ q) (hsmall : q < 1) (n : ℕ) :
    ‖(fun v : V => bareVertex + ladder v)^[n] 0 -
      Ring.inverse (1 - ladder) bareVertex‖ ≤
      q ^ n / (1 - q) * ‖bareVertex‖ := by
  let step : V → V := fun v => bareVertex + ladder v
  let K : NNReal := ⟨q, (norm_nonneg ladder).trans hq⟩
  let dressed := Ring.inverse (1 - ladder) bareVertex
  have hc : ContractingWith K step :=
    ⟨hsmall, ((isometry_add_left bareVertex).lipschitzWith.comp ladder.lipschitzWith).weaken
      (by simpa only [one_mul] using (NNReal.coe_le_coe.mp hq : ‖ladder‖₊ ≤ K))⟩
  have hfixed : Function.IsFixedPt step dressed :=
    ((eq_inverse_one_sub_apply_iff ladder hinvertible bareVertex _).mp rfl).symm
  have hzero : dist (0 : V) dressed ≤ ‖bareVertex‖ / (1 - q) := by
    simpa only [step, map_zero, add_zero, dist_zero_left, show (K : ℝ) = q from rfl] using
      hc.dist_le_of_fixedPoint 0 hfixed
  have hiter := (hc.toLipschitzWith.iterate n).dist_le_mul 0 dressed
  rw [show step^[n] dressed = dressed from hfixed.iterate _, NNReal.coe_pow] at hiter
  rw [← dist_eq_norm]
  exact hiter.trans
    ((mul_le_mul_of_nonneg_left hzero (pow_nonneg K.2 _)).trans_eq (by ring))

/-- Under strict norm contraction, affine iterates starting from zero converge
to the inverse-defined solution. No completeness hypothesis is needed. -/
theorem tendsto_iterate_affine_of_norm_lt_one
    (ladder : V →L[𝕜] V) (hinvertible : IsUnit (1 - ladder))
    (bareVertex : V) (hsmall : ‖ladder‖ < 1) :
    Filter.Tendsto (fun n => (fun v : V => bareVertex + ladder v)^[n] 0) Filter.atTop
      (nhds (Ring.inverse (1 - ladder) bareVertex)) := by
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  refine squeeze_zero (fun _ => norm_nonneg _)
    (norm_iterate_affine_sub_inverse_one_sub_le
      ladder hinvertible bareVertex ‖ladder‖ le_rfl hsmall) ?_
  have h := tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg ladder) hsmall
  simpa only [zero_div, zero_mul] using
    (h.div_const (1 - ‖ladder‖)).mul_const ‖bareVertex‖

end

end ContinuousLinearMap
