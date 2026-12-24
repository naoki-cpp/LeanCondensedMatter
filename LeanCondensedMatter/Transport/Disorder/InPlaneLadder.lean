import LeanCondensedMatter.Math.LinearAlgebra.Matrix.FinTwoCharpoly
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

set_option linter.style.header false

/-!
# Isotropic in-plane ladder coefficient algebra

A two-component rung `r = (X,Y)` acts through the matrix
`[[X, -Y], [Y, X]]`. The source is the first Cartesian basis vector.
The longitudinal and transverse formulas use the full coefficient vector.
The inverse action for arbitrary matrices and sources belongs to `MatrixInverse`.
-/

namespace QuantumTheory.Transport

noncomputable section

open Filter
open scoped Matrix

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
