import Mathlib.Algebra.Algebra.Basic
import Mathlib.Basic.Complex.Basic
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Normed.Algebra.Exponential
import Mathlib.Analysis.Normed.Ring.Units
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Topology.Instances.Matrix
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

/-- Exact Lippmann–Schwinger equation `T = vI + vGT`; invertibility alone suffices. -/
theorem scalarImpurityTMatrix_fixedPoint
    (strength : ℂ) (greenLoop : R)
    (hinvertible : IsUnit (1 - strength • greenLoop)) :
    scalarImpurityTMatrix strength greenLoop hinvertible =
      strength • (1 : R) +
        strength • (greenLoop * scalarImpurityTMatrix strength greenLoop hinvertible) := by
  apply sub_eq_iff_eq_add.mp
  rw [← smul_mul_assoc, ← one_sub_mul, scalarImpurityTMatrix, mul_smul_comm,
    hinvertible.mul_val_inv]

/-- T-matrix difference at two Green loops. For real strength and conjugate retarded/advanced
loops this gives the optical theorem of Špička, Lipavský and Morawetz,
arXiv:cond-mat/9803076, Eq. (41) and the text after (59), before division by `2i`.
The ordered difference itself needs neither conjugacy nor commuting loops. -/
theorem scalarImpurityTMatrix_sub
    (strength : ℂ) (G₁ G₂ : R)
    (h₁ : IsUnit (1 - strength • G₁)) (h₂ : IsUnit (1 - strength • G₂)) :
    scalarImpurityTMatrix strength G₁ h₁ - scalarImpurityTMatrix strength G₂ h₂ =
      scalarImpurityTMatrix strength G₁ h₁ * (G₁ - G₂) * scalarImpurityTMatrix strength G₂ h₂ := by
  unfold scalarImpurityTMatrix
  rw [← Ring.inverse_of_isUnit h₁, ← Ring.inverse_of_isUnit h₂, ← smul_sub,
    Ring.inverse_sub_inverse (iff_of_true h₁ h₂), sub_sub_sub_cancel_left, ← smul_sub]
  simp only [smul_mul_assoc, mul_smul_comm]

/-- Density-linear approximation `Σ_T = n_imp T` (Onoda–Sugimoto–Nagaosa,
arXiv:cond-mat/0605580, Eqs. (12)–(13)). The subscript 0 there means zero electric
field, not zero disorder. The loop is supplied, not solved from their Dyson equation (5). -/
noncomputable def scalarImpuritySelfEnergy (density strength : ℝ) (greenLoop : R)
    (hinvertible : IsUnit (1 - (strength : ℂ) • greenLoop)) : R :=
  (density : ℂ) • scalarImpurityTMatrix (strength : ℂ) greenLoop hinvertible

/-- Two exact scattering iterations separate the mean potential, the quadratic
term (Born for a clean loop) and all subsequent rescattering. -/
theorem scalarImpuritySelfEnergy_eq_meanPotential_add_quadratic_add_rescattering
    (density strength : ℝ) (greenLoop : R)
    (hinvertible : IsUnit (1 - (strength : ℂ) • greenLoop)) :
    scalarImpuritySelfEnergy density strength greenLoop hinvertible =
      ((density * strength : ℝ) : ℂ) • (1 : R) +
      ((density * strength ^ 2 : ℝ) : ℂ) • greenLoop +
      ((density * strength ^ 2 : ℝ) : ℂ) •
        (greenLoop ^ 2 * scalarImpurityTMatrix (strength : ℂ) greenLoop hinvertible) := by
  unfold scalarImpuritySelfEnergy
  have h := scalarImpurityTMatrix_fixedPoint (strength : ℂ) greenLoop hinvertible
  conv_lhs => rw [h, h]
  simp only [mul_add, mul_smul_comm, mul_one, smul_add, smul_smul, pow_two, mul_assoc,
    Complex.ofReal_mul, add_assoc]

end

open Asymptotics Filter Topology

/-- In every finite matrix dimension the shift is invertible near zero strength,
including at zero, without a choice of matrix norm. -/
theorem eventually_isUnit_scalarImpurityShiftMatrix {ι : Type*} [Fintype ι] [DecidableEq ι]
    (greenLoop : Matrix ι ι ℂ) :
    ∀ᶠ v : ℝ in 𝓝 0, IsUnit (1 - (v : ℂ) • greenLoop) := by
  have h : Continuous (fun v : ℝ => 1 - (v : ℂ) • greenLoop) :=
    continuous_const.sub (Complex.continuous_ofReal.smul continuous_const)
  simpa only [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero] using
    h.matrix_det.continuousAt.eventually_ne (x := 0) (y := 0) (by simp)

variable {R : Type*} [NormedRing R] [NormedAlgebra ℂ R]

/-- A scalar impurity with a unit shift has a quadratic bare-potential remainder.
The bound keeps the full inverse-shift norm without a Born approximation. -/
theorem norm_scalarImpurityTMatrix_sub_bare_le
    (strength : ℂ) (greenLoop : R)
    (hinvertible : IsUnit (1 - strength • greenLoop)) :
    ‖scalarImpurityTMatrix strength greenLoop hinvertible - strength • (1 : R)‖ ≤
      ‖strength‖ ^ 2 * ‖greenLoop‖ * ‖(↑(hinvertible.unit⁻¹) : R)‖ := by
  rw [sub_eq_iff_eq_add'.mpr (scalarImpurityTMatrix_fixedPoint strength greenLoop hinvertible),
    norm_smul]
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
  have hloop : (fun v : ℝ => ‖-((v : ℂ) • greenLoop)‖) =O[𝓝 0] (fun v => v) := by
    refine isBigO_of_le' (c := ‖greenLoop‖) _ fun v => ?_
    simp [norm_smul, mul_comm]
  have hcast : (fun v : ℝ => (v : ℂ)) =O[𝓝 0] (fun v => v) :=
    isBigO_of_le _ fun v => by simp
  simpa [Function.comp_def, sub_eq_add_neg, smul_add, smul_neg, smul_eq_mul, pow_two] using
    hcast.smul (hinverse.trans hloop)

end QuantumTheory.Transport
