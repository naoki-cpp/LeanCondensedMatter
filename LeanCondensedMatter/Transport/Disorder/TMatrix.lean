import Mathlib.Algebra.Algebra.Basic
import Mathlib.Basic.Complex.Basic
import Mathlib.Tactic.Abel
import Mathlib.Analysis.Normed.Algebra.Exponential
import Mathlib.Analysis.Normed.Ring.Units
import Mathlib.Tactic.Ring

set_option linter.style.header false

/-!
# Scalar-potential T-matrix algebra

The impurity potential is a scalar multiple of the identity in an arbitrary (possibly
noncommutative) complex algebra. A supplied Green loop need not commute with other
operators. Invertibility of `1 - v • G` is an explicit assumption; no Born approximation,
geometric-series convergence, thermodynamic limit, or disorder ensemble is implied.
In a complex normed algebra the exact correction also admits a quadratic norm bound.
-/

namespace QuantumTheory.Transport

noncomputable section

variable {R : Type*} [Ring R] [Algebra ℂ R]

/-- Scalar-impurity T-matrix `v (1 - v G)⁻¹`, defined for a unit shift. -/
noncomputable def scalarImpurityTMatrix
    (strength : ℂ) (greenLoop : R)
    (hinvertible : IsUnit (1 - strength • greenLoop)) : R :=
  strength • (↑(hinvertible.unit⁻¹) : R)

/-- The shifted T-matrix reproduces the bare scalar potential. -/
theorem scalarImpurityShift_mul_tMatrix
    (strength : ℂ) (greenLoop : R)
    (hinvertible : IsUnit (1 - strength • greenLoop)) :
    (1 - strength • greenLoop) *
      scalarImpurityTMatrix strength greenLoop hinvertible = strength • (1 : R) := by
  unfold scalarImpurityTMatrix
  rw [mul_smul_comm, hinvertible.mul_val_inv]

/-- Exact Lippmann–Schwinger equation `T = vI + vGT`; invertibility alone suffices. -/
theorem scalarImpurityTMatrix_fixedPoint
    (strength : ℂ) (greenLoop : R)
    (hinvertible : IsUnit (1 - strength • greenLoop)) :
    scalarImpurityTMatrix strength greenLoop hinvertible =
      strength • (1 : R) +
        strength • (greenLoop * scalarImpurityTMatrix strength greenLoop hinvertible) := by
  have h := scalarImpurityShift_mul_tMatrix strength greenLoop hinvertible
  simp only [sub_mul, one_mul, smul_mul_assoc] at h
  exact (sub_eq_iff_eq_add).mp h

/-- The exact correction beyond the bare impurity is `T - vI = vGT`. -/
theorem scalarImpurityTMatrix_sub_bare
    (strength : ℂ) (greenLoop : R)
    (hinvertible : IsUnit (1 - strength • greenLoop)) :
    scalarImpurityTMatrix strength greenLoop hinvertible - strength • (1 : R) =
      strength • (greenLoop * scalarImpurityTMatrix strength greenLoop hinvertible) := by
  have hfixed := scalarImpurityTMatrix_fixedPoint strength greenLoop hinvertible
  calc
    _ = (strength • (1 : R) +
          strength • (greenLoop * scalarImpurityTMatrix strength greenLoop hinvertible)) -
          strength • (1 : R) :=
      congrArg (fun x : R => x - strength • (1 : R)) hfixed
    _ = _ := by abel

end
end Transport
end QuantumTheory

namespace QuantumTheory.Transport

noncomputable section

open Asymptotics Filter Topology

variable {R : Type*} [NormedRing R] [NormedAlgebra ℂ R]

/-- A scalar impurity with a unit shift has a quadratic bare-potential remainder.
The bound keeps the full inverse-shift norm without a Born approximation. -/
theorem norm_scalarImpurityTMatrix_sub_bare_le
    (strength : ℂ) (greenLoop : R)
    (hinvertible : IsUnit (1 - strength • greenLoop)) :
    ‖scalarImpurityTMatrix strength greenLoop hinvertible - strength • (1 : R)‖ ≤
      ‖strength‖ ^ 2 * ‖greenLoop‖ * ‖(↑(hinvertible.unit⁻¹) : R)‖ := by
  rw [scalarImpurityTMatrix_sub_bare, norm_smul]
  calc
    ‖strength‖ * ‖greenLoop * scalarImpurityTMatrix strength greenLoop hinvertible‖ ≤
        ‖strength‖ * (‖greenLoop‖ * ‖scalarImpurityTMatrix strength greenLoop hinvertible‖) :=
      mul_le_mul_of_nonneg_left (norm_mul_le _ _) (norm_nonneg _)
    _ = ‖strength‖ ^ 2 * ‖greenLoop‖ * ‖(↑(hinvertible.unit⁻¹) : R)‖ := by
      rw [scalarImpurityTMatrix, norm_smul]
      ring

/-- For a fixed Green loop, the scalar-impurity T-matrix in a normed complex algebra has a genuine quadratic
remainder at zero impurity strength:
`T(v_imp) - v_imp I = O(v_imp²)`.
The use of `Ring.inverse` only totalizes the family away from the unit neighborhood; locally it is
the ordinary inverse in a neighborhood of zero. -/
theorem scalarImpurityTMatrix_sub_bare_isBigO_sq [HasSummableGeomSeries R]
    (greenLoop : R) :
    (fun impurityStrength : ℝ =>
      (((impurityStrength : ℝ) : ℂ)) •
          Ring.inverse
            ((1 : R) -
              (((impurityStrength : ℝ) : ℂ)) • greenLoop) -
        (((impurityStrength : ℝ) : ℂ)) •
          (1 : R))
      =O[𝓝 0] (fun impurityStrength : ℝ => impurityStrength ^ 2) := by
  have hzero :
      Tendsto (fun strength : ℝ => -((strength : ℂ) • greenLoop)) (𝓝 0) (𝓝 0) := by
    simpa using ((Complex.continuous_ofReal.tendsto 0).smul_const greenLoop).neg
  have hinverse :=
    (NormedRing.inverse_add_norm_diff_first_order
      (R := R) (1 : Rˣ)).comp_tendsto hzero
  rcases isBigO_iff'.mp hinverse with ⟨C, _hCpos, hC⟩
  refine IsBigO.of_bound (C * ‖greenLoop‖) ?_
  filter_upwards [hC] with impurityStrength hbound
  have hbound' :
      ‖Ring.inverse
            ((1 : R) -
              (((impurityStrength : ℝ) : ℂ)) • greenLoop) -
          (1 : R)‖ ≤
        C * ‖(((impurityStrength : ℝ) : ℂ)) • greenLoop‖ := by
    simpa [Function.comp_def, sub_eq_add_neg, norm_neg, Real.norm_eq_abs,
      abs_of_nonneg (norm_nonneg _)] using hbound
  rw [← smul_sub, norm_smul]
  calc
    ‖((impurityStrength : ℝ) : ℂ)‖ *
        ‖Ring.inverse
            ((1 : R) -
              (((impurityStrength : ℝ) : ℂ)) • greenLoop) -
          (1 : R)‖ ≤
      ‖((impurityStrength : ℝ) : ℂ)‖ *
        (C * ‖(((impurityStrength : ℝ) : ℂ)) • greenLoop‖) :=
      mul_le_mul_of_nonneg_left hbound' (norm_nonneg _)
    _ = (C * ‖greenLoop‖) * ‖impurityStrength ^ 2‖ := by
      rw [norm_smul]
      simp only [Complex.norm_real, Real.norm_eq_abs, norm_pow]
      ring

end

end QuantumTheory.Transport
