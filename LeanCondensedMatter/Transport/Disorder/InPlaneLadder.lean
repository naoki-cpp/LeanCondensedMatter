import LeanCondensedMatter.Math.LinearAlgebra.Matrix.FinTwoCharpoly
import LeanCondensedMatter.Math.OperatorTheory.AffineFixedPoint
import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Topology.Instances.Matrix
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

set_option linter.style.header false

/-!
# Isotropic in-plane ladder coefficient algebra

A two-component rung `r = (X,Y)` acts through the matrix
`[[X, -Y], [Y, X]]`. The canonical action, determinant, generic
resummation bridge, and convergence statements use the full coefficient
vector. The fixed-point solution for the first Cartesian basis vector is
explicit when the shifted determinant is nonzero.
-/

namespace QuantumTheory.Transport

noncomputable section

open Filter
open scoped Matrix

/-- The two-component ladder as a bounded complex-linear endomorphism, suitable for
the generic ladder resummation API. -/
def inPlaneLadderCLM
    (rung : Fin 2 → ℂ) :
    (Fin 2 → ℂ) →L[ℂ] (Fin 2 → ℂ) :=
  LinearMap.toContinuousLinearMap (Matrix.mulVecLin (Matrix.planarRotationBlock rung))

@[simp]
theorem inPlaneLadderCLM_apply
    (rung coefficients : Fin 2 → ℂ) :
    inPlaneLadderCLM rung coefficients = ((Matrix.planarRotationBlock rung).mulVec coefficients) :=
  rfl

/-- The shifted ladder endomorphism is invertible exactly when its matrix determinant is nonzero. -/
theorem inPlaneLadderShift_isUnit_iff
    (rung : Fin 2 → ℂ) :
    IsUnit (1 - inPlaneLadderCLM rung) ↔ (1 - Matrix.planarRotationBlock rung).det ≠ 0 := by
  let E : Matrix (Fin 2) (Fin 2) ℂ ≃ₐ[ℂ]
      ((Fin 2 → ℂ) →L[ℂ] (Fin 2 → ℂ)) :=
    Matrix.toLinAlgEquiv'.trans (Module.End.toContinuousLinearMap (Fin 2 → ℂ))
  change IsUnit (1 - E (Matrix.planarRotationBlock rung)) ↔ (1 - Matrix.planarRotationBlock rung).det ≠ 0
  rw [← map_one E, ← map_sub E, isUnit_map_iff E]
  rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]

/-- First column of the totalized inverse shift. The fixed-point interpretation
requires a nonzero shifted determinant. -/
def inPlaneLadderSolvedVector (rung : Fin 2 → ℂ) : Fin 2 → ℂ :=
  (1 - Matrix.planarRotationBlock rung)⁻¹ *ᵥ ![1, 0]

@[simp] theorem inPlaneLadderSolvedVector_apply_x (rung : Fin 2 → ℂ) :
    inPlaneLadderSolvedVector rung 0 =
      (1 - rung 0) / (1 - Matrix.planarRotationBlock rung).det :=
  congrFun (Matrix.inv_one_sub_planarRotationBlock_mulVec_first rung) 0

@[simp] theorem inPlaneLadderSolvedVector_apply_y (rung : Fin 2 → ℂ) :
    inPlaneLadderSolvedVector rung 1 = rung 1 / (1 - Matrix.planarRotationBlock rung).det :=
  congrFun (Matrix.inv_one_sub_planarRotationBlock_mulVec_first rung) 1

/-- Convergence of rung vectors propagates to the solved ladder vector whenever the limiting
shifted-ladder determinant is nonzero. -/
theorem tendsto_inPlaneLadderSolvedVector
    {ι : Type*} {l : Filter ι}
    {rung : ι → (Fin 2 → ℂ)} {rung₀ : (Fin 2 → ℂ)}
    (hrung : Tendsto rung l (nhds rung₀))
    (hdet : (1 - Matrix.planarRotationBlock rung₀).det ≠ 0) :
    Tendsto
      (fun a => inPlaneLadderSolvedVector (rung a))
      l (nhds (inPlaneLadderSolvedVector rung₀)) := by
  have hinv := continuousAt_matrix_inv (1 - Matrix.planarRotationBlock rung₀)
    (by rw [Ring.inverse_eq_inv']; exact continuousAt_inv₀ hdet)
  have hcol : Continuous (fun A : Matrix (Fin 2) (Fin 2) ℂ => A *ᵥ ![1, 0]) :=
    continuous_id.matrix_mulVec continuous_const
  exact hcol.continuousAt.tendsto.comp (hinv.tendsto.comp
    (tendsto_const_nhds.sub (Matrix.continuous_planarRotationBlock.continuousAt.tendsto.comp hrung)))

/-- A normalized transverse rung limit passes to the dressed transverse
coefficient by division by the limiting shifted-ladder determinant. Neither
the normalization scale nor the bare rung needs a separate nonzero limit. -/
theorem tendsto_inPlaneLadderSolvedVector_y_div
    {ι : Type*} {l : Filter ι} {rung : ι → (Fin 2 → ℂ)} {scale : ι → ℂ}
    {b D : ℂ} (hy : Tendsto (fun q => rung q 1 / scale q) l (nhds b))
    (hdet : Tendsto (fun q => (1 - Matrix.planarRotationBlock (rung q)).det) l (nhds D)) (hD : D ≠ 0) :
    Tendsto (fun q => inPlaneLadderSolvedVector (rung q) 1 / scale q) l (nhds (b / D)) := by
  simp only [inPlaneLadderSolvedVector_apply_y]
  exact (hy.div hdet hD).congr' (.of_forall fun _ => div_right_comm _ _ _)

/-- With no transverse bare source, the transverse action equals the solved coordinate.
This is an algebraic property of the totalized formula, even at a singular rung. -/
theorem inPlaneLadderAction_solved_apply_y (rung : Fin 2 → ℂ) :
    ((Matrix.planarRotationBlock rung).mulVec (inPlaneLadderSolvedVector rung)) 1 =
      inPlaneLadderSolvedVector rung 1 := by
  rw [Matrix.planarRotationBlock_mulVec_one, inPlaneLadderSolvedVector_apply_x, inPlaneLadderSolvedVector_apply_y]
  ring

/-- The explicit coefficient vector solves the two-component ladder fixed-point equation. -/
theorem inPlaneLadderSolvedVector_fixedPoint
    (rung : Fin 2 → ℂ) (hdet : (1 - Matrix.planarRotationBlock rung).det ≠ 0) :
    inPlaneLadderSolvedVector rung =
      (![1, 0] : Fin 2 → ℂ) + ((Matrix.planarRotationBlock rung).mulVec (inPlaneLadderSolvedVector rung)) := by
  apply sub_eq_iff_eq_add.mp
  simpa only [Matrix.sub_mulVec, Matrix.one_mulVec] using
    (show (1 - Matrix.planarRotationBlock rung) *ᵥ inPlaneLadderSolvedVector rung = ![1, 0] by
      rw [inPlaneLadderSolvedVector, Matrix.mulVec_mulVec,
        Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hdet), Matrix.one_mulVec])

/-- The explicit two-component solution is the generic algebraically resummed ladder vertex. -/
theorem inPlaneLadderSolvedVector_eq_resummedLadderVertex
    (rung : Fin 2 → ℂ) (hunit : IsUnit (1 - inPlaneLadderCLM rung)) :
    inPlaneLadderSolvedVector rung =
      Ring.inverse (1 - inPlaneLadderCLM rung)
        (![1, 0] : Fin 2 → ℂ) := by
  exact (ContinuousLinearMap.eq_inverse_one_sub_apply_iff _ hunit _ _).mpr
    (inPlaneLadderSolvedVector_fixedPoint rung ((inPlaneLadderShift_isUnit_iff rung).mp hunit))

/-- Exact remainder after keeping the transverse coefficient once, as in
Ado et al., arXiv:1504.03658, Eqs. (9)–(11). Use the signed transverse entry of
the supplied rung: the paper uses `Gᴬ σₓ Gᴿ`. The longitudinal rung is held fixed.
No weak-disorder scaling or convergence of the ladder series is assumed. -/
theorem inPlaneLadderSolvedVector_sub_firstOrder
    (rung : Fin 2 → ℂ)
    (hx : 1 - rung 0 ≠ 0) (hdet : (1 - Matrix.planarRotationBlock rung).det ≠ 0) :
    let F := (1 - rung 0)⁻¹
    inPlaneLadderSolvedVector rung - (![F, F ^ 2 * rung 1] : Fin 2 → ℂ) =
      (-(F * rung 1) ^ 2) • inPlaneLadderSolvedVector rung := by
  intro F
  funext i
  fin_cases i <;>
    simp [F, Matrix.cons_val_zero, Matrix.cons_val_one] <;>
    field_simp [hx, hdet] <;> simp only [Matrix.det_one_sub_planarRotationBlock] <;> ring

/-- With no transverse mixing, the explicit formula reduces to the scalar longitudinal
factor. At `x = 1` both expressions are totalized to zero, not a solution of the
singular ladder equation. -/
theorem inPlaneLadderSolvedVector_zero_transverse (x : ℂ) :
    inPlaneLadderSolvedVector ((![x, 0] : Fin 2 → ℂ)) =
      (![(1 - x)⁻¹, 0] : Fin 2 → ℂ) := by
  funext direction
  fin_cases direction <;> simp [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.det_one_sub_planarRotationBlock, pow_two]

end

end QuantumTheory.Transport
