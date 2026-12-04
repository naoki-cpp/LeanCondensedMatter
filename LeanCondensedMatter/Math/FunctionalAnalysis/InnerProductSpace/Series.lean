module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.MeanInequalities
import Mathlib.Tactic.NormNum

public section

/-!
# Inner-product series

Absolute summability and Cauchy–Schwarz bounds for arbitrary square-summable vector families.
-/

variable {𝕜 E ι : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]

/-- The absolute inner-product series of two square-summable vector families is summable
and bounded by the product of their square-sum roots. -/
theorem summable_norm_inner_and_tsum_le_of_hasSum_norm_sq
    {x y : ι → E} {a b : ℝ}
    (hx : HasSum (fun i => ‖x i‖ ^ 2) a) (hy : HasSum (fun i => ‖y i‖ ^ 2) b) :
    Summable (fun i => ‖inner 𝕜 (x i) (y i)‖) ∧
      ∑' i, ‖inner 𝕜 (x i) (y i)‖ ≤ Real.sqrt a * Real.sqrt b := by
  obtain ⟨hsum, hC⟩ :=
    Real.summable_and_inner_le_Lp_mul_Lq_tsum_of_nonneg (p := 2) (q := 2)
      (f := fun i => ‖x i‖) (g := fun i => ‖y i‖)
      (by rw [Real.holderConjugate_iff]; norm_num)
      (fun _ => norm_nonneg _) (fun _ => norm_nonneg _)
      (by simpa only [Real.rpow_two] using hx.summable)
      (by simpa only [Real.rpow_two] using hy.summable)
  have hle (i : ι) : ‖inner 𝕜 (x i) (y i)‖ ≤ ‖x i‖ * ‖y i‖ :=
    norm_inner_le_norm (𝕜 := 𝕜) (x i) (y i)
  have hinner : Summable (fun i => ‖inner 𝕜 (x i) (y i)‖) :=
    Summable.of_nonneg_of_le (fun i => norm_nonneg _) hle hsum
  refine ⟨hinner, (hinner.tsum_le_tsum hle hsum).trans ?_⟩
  simpa only [Real.rpow_two, hx.tsum_eq, hy.tsum_eq, ← Real.sqrt_eq_rpow] using hC
