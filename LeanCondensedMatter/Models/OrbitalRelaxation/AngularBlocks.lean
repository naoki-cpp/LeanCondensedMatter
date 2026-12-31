import LeanCondensedMatter.Math.Geometry.SphericalMoments
import LeanCondensedMatter.Math.LinearAlgebra.Matrix.CartesianProjectors
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

set_option linter.style.header false

/-! # Angular averages of longitudinal and transverse blocks

At unit radius, a direction defines the longitudinal numerator `nnᵀ`
and the complementary transverse matrix. These are projectors on the
sphere, as in [Manchon et al., Eq. (4)](https://arxiv.org/pdf/2512.06355v1#page=2).
The entrywise angular averages separate antisymmetric dipoles
from symmetric traceless quadrupoles, without a radial or kinetic limit.
-/

namespace QuantumTheory.Models.OrbitalRelaxation

open CartesianProjectors SphericalMoments
open scoped Matrix

private theorem continuous_longitudinalBlock
    (X : Matrix (Fin 3) (Fin 3) ℝ) (i j : Fin 3) :
    Continuous (fun n : Fin 3 → ℝ => (Matrix.vecMulVec n n * X * Matrix.vecMulVec n n) i j) := by
  simp only [Matrix.mul_apply, Matrix.vecMulVec_apply]
  fun_prop

private theorem continuous_transverseLongitudinalBlock
    (X : Matrix (Fin 3) (Fin 3) ℝ) (i j : Fin 3) :
    Continuous (fun n : Fin 3 → ℝ => (transverse n * X * Matrix.vecMulVec n n) i j) := by
  simp only [Matrix.mul_apply, Matrix.vecMulVec_apply, transverse, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, dotProduct]
  fun_prop

private theorem continuous_longitudinalTransverseBlock
    (X : Matrix (Fin 3) (Fin 3) ℝ) (i j : Fin 3) :
    Continuous (fun n : Fin 3 → ℝ => (Matrix.vecMulVec n n * X * transverse n) i j) := by
  simp only [Matrix.mul_apply, Matrix.vecMulVec_apply, transverse, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, dotProduct]
  fun_prop

/-- Longitudinal sandwich average. The three fourth-moment pairings
produce the trace, transpose, and unchanged matrix contributions. -/
theorem sphericalAverage_longitudinal_mul_mul_longitudinal
    (X : Matrix (Fin 3) (Fin 3) ℝ) (i j : Fin 3) :
    sphericalAverage 1 (fun n => (Matrix.vecMulVec n n * X * Matrix.vecMulVec n n) i j)
      (.of_continuous (continuous_longitudinalBlock X i j)) =
      (X.trace * (if i = j then 1 else 0) + X i j + X j i) / 15 := by
  have hpoint (n : Fin 3 → ℝ) :
      (Matrix.vecMulVec n n * X * Matrix.vecMulVec n n) i j =
        ∑ ab : Fin 3 × Fin 3, X ab.1 ab.2 * (n i * n j * n ab.1 * n ab.2) := by
    simp only [Fintype.sum_prod_type, Matrix.mul_apply, Matrix.vecMulVec_apply, Fin.sum_univ_three]
    ring
  simp_rw [hpoint]
  rw [sphericalAverage_sum_mul]
  rotate_left
  · intro l; fun_prop
  simp only [sphericalAverage_fourthMoment, Fintype.sum_prod_type, one_pow]
  fin_cases i <;> fin_cases j <;> norm_num [Matrix.trace, Fin.sum_univ_three] <;> ring

/-- The transverse-longitudinal block average is the longitudinal
one-sided moment minus the longitudinal sandwich. -/
theorem sphericalAverage_transverse_mul_mul_longitudinal
    (X : Matrix (Fin 3) (Fin 3) ℝ) (i j : Fin 3) :
    sphericalAverage 1 (fun n => (transverse n * X * Matrix.vecMulVec n n) i j)
      (.of_continuous (continuous_transverseLongitudinalBlock X i j)) =
      (4 * X i j - X j i - X.trace * (if i = j then 1 else 0)) / 15 := by
  let W (ab : Fin 3 × Fin 3) : ℝ := X ab.1 ab.2
  let w (ab : (Fin 3 × Fin 3) ⊕ (Fin 3 × Fin 3)) : ℝ :=
    Sum.elim (fun p => X i p.1) (fun p => -W p) ab
  let a (ab : (Fin 3 × Fin 3) ⊕ (Fin 3 × Fin 3)) : Fin 3 := Sum.elim Prod.snd (fun _ => i) ab
  let b (ab : (Fin 3 × Fin 3) ⊕ (Fin 3 × Fin 3)) : Fin 3 := Sum.elim Prod.snd Prod.fst ab
  let c (ab : (Fin 3 × Fin 3) ⊕ (Fin 3 × Fin 3)) : Fin 3 := Sum.elim Prod.fst Prod.snd ab
  have hpoint (n : Fin 3 → ℝ) :
      (transverse n * X * Matrix.vecMulVec n n) i j =
        ∑ ab, w ab * (n (a ab) * n j * n (b ab) * n (c ab)) := by
    rw [transverse, sub_mul, sub_mul, smul_mul_assoc, smul_mul_assoc, one_mul]
    simp only [Fintype.sum_sum_type, Fintype.sum_prod_type, w, W, a, b, c, Sum.elim_inl, Sum.elim_inr,
      Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, Matrix.vecMulVec_apply,
      dotProduct, Fin.sum_univ_three]
    ring
  simp_rw [hpoint]
  rw [sphericalAverage_sum_mul]
  rotate_left
  · intro l; fun_prop
  simp only [sphericalAverage_fourthMoment, Fintype.sum_sum_type, Fintype.sum_prod_type, w, W, a, b, c,
    Sum.elim_inl, Sum.elim_inr, one_pow]
  fin_cases i <;> fin_cases j <;> norm_num [Matrix.trace, Fin.sum_univ_three] <;> ring

/-- Transposing the mixed block exchanges the two projectors. -/
theorem sphericalAverage_longitudinal_mul_mul_transverse
    (X : Matrix (Fin 3) (Fin 3) ℝ) (i j : Fin 3) :
    sphericalAverage 1 (fun n => (Matrix.vecMulVec n n * X * transverse n) i j)
      (.of_continuous (continuous_longitudinalTransverseBlock X i j)) =
      (4 * X i j - X j i - X.trace * (if i = j then 1 else 0)) / 15 := by
  have h (n : Fin 3 → ℝ) :
      (Matrix.vecMulVec n n * X * transverse n) i j =
        (transverse n * X.transpose * Matrix.vecMulVec n n) j i := by
    have hN : (Matrix.vecMulVec n n).transpose = Matrix.vecMulVec n n := by
      ext a b; simp [Matrix.vecMulVec_apply, mul_comm]
    have hP : (transverse n).transpose = transverse n := by
      simp [transverse, hN]
    calc
      _ = (Matrix.vecMulVec n n * X * transverse n).transpose j i := rfl
      _ = _ := by rw [Matrix.transpose_mul, Matrix.transpose_mul, hN, hP, mul_assoc]
  simp_rw [h]
  rw [sphericalAverage_transverse_mul_mul_longitudinal]
  simp [Matrix.trace, eq_comm]

/-- Both mixed blocks have the same angular weight for a dipole. Real
antisymmetric matrices represent the generators before multiplication by i. -/
theorem sphericalAverage_mixedBlocks_antisymmetric
    (X : Matrix (Fin 3) (Fin 3) ℝ) (hX : X.transpose = -X) (i j : Fin 3) :
    sphericalAverage 1 (fun n => (transverse n * X * Matrix.vecMulVec n n) i j)
      (.of_continuous (continuous_transverseLongitudinalBlock X i j)) = X i j / 3 ∧
      sphericalAverage 1 (fun n => (Matrix.vecMulVec n n * X * transverse n) i j)
      (.of_continuous (continuous_longitudinalTransverseBlock X i j)) = X i j / 3 := by
  have hij : X j i = -X i j := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℝ => M i j) hX
  have htr : X.trace = 0 := by
    unfold Matrix.trace
    apply Finset.sum_eq_zero
    intro k _
    have hk : X k k = -X k k := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℝ => M k k) hX
    change X k k = 0
    linarith
  rw [sphericalAverage_transverse_mul_mul_longitudinal,
    sphericalAverage_longitudinal_mul_mul_transverse, hij, htr]
  constructor <;> ring

/-- Both mixed blocks have weight 1/5 for a symmetric traceless
quadrupole. The 3/5 comparison concerns these angular factors, not a
ratio of fully normalized rates. -/
theorem sphericalAverage_mixedBlocks_symmetric_trace_zero
    (X : Matrix (Fin 3) (Fin 3) ℝ) (hX : X.transpose = X) (htr : X.trace = 0)
    (i j : Fin 3) :
    sphericalAverage 1 (fun n => (transverse n * X * Matrix.vecMulVec n n) i j)
      (.of_continuous (continuous_transverseLongitudinalBlock X i j)) = X i j / 5 ∧
      sphericalAverage 1 (fun n => (Matrix.vecMulVec n n * X * transverse n) i j)
      (.of_continuous (continuous_longitudinalTransverseBlock X i j)) = X i j / 5 := by
  have hij : X j i = X i j := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℝ => M i j) hX
  rw [sphericalAverage_transverse_mul_mul_longitudinal,
    sphericalAverage_longitudinal_mul_mul_transverse, hij, htr]
  constructor <;> ring

end QuantumTheory.Models.OrbitalRelaxation
