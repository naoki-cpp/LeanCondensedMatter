import Mathlib.Analysis.Normed.Algebra.Exponential
import Mathlib.Analysis.Normed.Operator.Basic

set_option linter.style.header false

/-! # Exponentials on eigenvectors

A bounded operator exponential acts on any eigenvector through the scalar
exponential of its eigenvalue. No eigenbasis or finite-dimensionality is needed.
-/

namespace NormedSpace
noncomputable section

variable {𝕜 H : Type*} [NontriviallyNormedField 𝕜] [CharZero 𝕜]
  [ContinuousSMul ℚ 𝕜] [CompleteSpace 𝕜] [NormedAddCommGroup H]
  [NormedSpace 𝕜 H] [CompleteSpace H]

/-- Evaluate the exponential of a bounded linear operator on an eigenvector over a complete
normed field with continuous rational scalar multiplication. -/
theorem exp_apply_of_eigenvector (T : H →L[𝕜] H) (v : H) (c : 𝕜)
    (heigen : T v = c • v) :
    (NormedSpace.exp T) v = (NormedSpace.exp c) • v := by
  have hpow (n : ℕ) : (T ^ n) v = c ^ n • v := by
    induction n with
    | zero => simp
    | succ n ih =>
        rw [pow_succ T, pow_succ' c]
        simp only [mul_apply_eq_comp, heigen, map_smul, ih, smul_smul]
  let eval : (H →L[𝕜] H) →L[𝕜] H := ContinuousLinearMap.apply 𝕜 H v
  let span : 𝕜 →L[𝕜] H := ContinuousLinearMap.toSpanSingleton 𝕜 v
  have hop := (NormedSpace.exp_series_hasSum_exp' (𝕂 := 𝕜) T).map
    eval eval.continuous
  have hscalar := (NormedSpace.exp_series_hasSum_exp' (𝕂 := 𝕜) c).map
    span span.continuous
  apply hop.unique
  refine hscalar.congr_fun fun n => ?_
  change ((Nat.factorial n : 𝕜)⁻¹) • ((T ^ n) v) =
    (((Nat.factorial n : 𝕜)⁻¹) * c ^ n) • v
  rw [hpow, smul_smul]

end
end NormedSpace
