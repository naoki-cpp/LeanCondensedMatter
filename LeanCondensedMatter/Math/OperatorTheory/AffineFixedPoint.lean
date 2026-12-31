import Mathlib.Algebra.GroupWithZero.Units.Basic
import Mathlib.Analysis.Normed.Operator.Mul
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Logic.Function.Iterate
import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring

set_option linter.style.header false

/-!
# Affine fixed-point equations for linear maps
-/

/-- A rotation block on two vectors gives an affine fixed point in any ambient
module. Neither independence of the vectors nor invertibility on a complement
is needed. The denominator controls only this explicit solution. -/
theorem LinearMap.isFixedPt_affine_of_rotation_block {K V : Type*}
    [Field K] [AddCommGroup V] [Module K V] (L : V →ₗ[K] V) (b t : V) (x y : K)
    (hb : L b = x • b + y • t) (ht : L t = x • t - y • b)
    (hd : (1 - x) ^ 2 + y ^ 2 ≠ 0) :
    Function.IsFixedPt (fun z => b + L z)
      (((1 - x) ^ 2 + y ^ 2)⁻¹ • ((1 - x) • b + y • t)) := by
  apply Eq.symm
  apply sub_eq_iff_eq_add.mp
  rw [map_smul, map_add, map_smul, map_smul, hb, ht, ← smul_sub]
  have he : (1 - x) • b + y • t - ((1 - x) • (x • b + y • t) + y • (x • t - y • b)) =
      ((1 - x) ^ 2 + y ^ 2) • b := by
    module
  rw [he, inv_smul_smul₀ hd]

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

/-- The residual of any trial vector bounds its distance to the affine fixed
point. The trial vector need not belong to an invariant subspace. -/
theorem norm_inverse_one_sub_apply_sub_le [CompleteSpace V] (L : V →L[𝕜] V)
    (hsmall : ‖L‖ < 1) (b x : V) :
    ‖Ring.inverse (1 - L) b - x‖ ≤ ‖x - (b + L x)‖ / (1 - ‖L‖) := by
  have hc : ContractingWith ‖L‖₊ (fun z => b + L z) :=
    ⟨hsmall, ((isometry_add_left b).lipschitzWith.comp L.lipschitzWith).weaken (by simp)⟩
  have hf : Function.IsFixedPt (fun z => b + L z) (Ring.inverse (1 - L) b) :=
    ((L.eq_inverse_one_sub_apply_iff (isUnit_one_sub_of_norm_lt_one hsmall) b _).mp rfl).symm
  rw [← dist_eq_norm, dist_comm, ← dist_eq_norm]
  exact hc.dist_le_of_fixedPoint x hf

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
    ((mul_le_mul_of_nonneg_left hzero (pow_nonneg K.2 _)).trans_eq (by
      rw [← mul_div_assoc, div_mul_eq_mul_div]))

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
