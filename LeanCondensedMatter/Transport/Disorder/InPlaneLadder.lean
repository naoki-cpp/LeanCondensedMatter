import LeanCondensedMatter.Math.LinearAlgebra.Matrix.FinTwoCharpoly
import LeanCondensedMatter.Math.OperatorTheory.MatrixInverse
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

/-- First column of the inverse shift. At a singular shift we retain the zero
convention, which does not give a solution of the ladder equation. -/
def inPlaneLadderSolvedVector (rung : Fin 2 → ℂ) : Fin 2 → ℂ :=
  if (1 - Matrix.planarRotationBlock rung).det ≠ 0 then
    (1 - Matrix.planarRotationBlock rung)⁻¹ *ᵥ ![1, 0]
  else 0

/-- The inverse column solves the ladder equation on the nonsingular domain. -/
theorem inPlaneLadderSolvedVector_eq_add (rung : Fin 2 → ℂ)
    (hd : (1 - Matrix.planarRotationBlock rung).det ≠ 0) :
    inPlaneLadderSolvedVector rung =
      ![1, 0] + Matrix.planarRotationBlock rung *ᵥ inPlaneLadderSolvedVector rung := by
  rw [inPlaneLadderSolvedVector, ite_eq_left hd]
  exact Matrix.inv_one_sub_mulVec_eq_add _ _ (isUnit_iff_ne_zero.mpr hd)

theorem inPlaneLadderSolvedVector_apply_x (rung : Fin 2 → ℂ)
    (hd : (1 - Matrix.planarRotationBlock rung).det ≠ 0) :
    inPlaneLadderSolvedVector rung 0 =
      (1 - rung 0) / (1 - Matrix.planarRotationBlock rung).det := by
  rw [inPlaneLadderSolvedVector, ite_eq_left hd]
  exact congrFun (Matrix.inv_one_sub_planarRotationBlock_mulVec_first rung hd) 0

theorem inPlaneLadderSolvedVector_apply_y (rung : Fin 2 → ℂ)
    (hd : (1 - Matrix.planarRotationBlock rung).det ≠ 0) :
    inPlaneLadderSolvedVector rung 1 = rung 1 / (1 - Matrix.planarRotationBlock rung).det := by
  rw [inPlaneLadderSolvedVector, ite_eq_left hd]
  exact congrFun (Matrix.inv_one_sub_planarRotationBlock_mulVec_first rung hd) 1

theorem tendsto_inPlaneLadderSolvedVector {ι : Type*} {l : Filter ι}
    {rung : ι → Fin 2 → ℂ} {target : Fin 2 → ℂ}
    (hr : Tendsto rung l (nhds target)) (hd : (1 - Matrix.planarRotationBlock target).det ≠ 0) :
    Tendsto (fun q => inPlaneLadderSolvedVector (rung q)) l
      (nhds (inPlaneLadderSolvedVector target)) := by
  rw [show inPlaneLadderSolvedVector target = (1 - Matrix.planarRotationBlock target)⁻¹ *ᵥ ![1, 0] by
    rw [inPlaneLadderSolvedVector, ite_eq_left hd]]
  have hm := Matrix.continuous_planarRotationBlock.continuousAt.tendsto.comp hr
  have hM : Tendsto (fun q => 1 - Matrix.planarRotationBlock (rung q)) l
      (nhds (1 - Matrix.planarRotationBlock target)) := tendsto_const_nhds.sub hm
  have hv : Tendsto (fun _ : ι => (![1, 0] : Fin 2 → ℂ)) l (nhds ![1, 0]) := tendsto_const_nhds
  refine (Matrix.tendsto_inv_mulVec hM hv hd).congr' ?_
  filter_upwards [(Matrix.tendsto_det_one_sub_planarRotationBlock hr).eventually_ne hd] with q hq
  rw [inPlaneLadderSolvedVector, ite_eq_left hq]

/-- A normalized transverse rung limit passes to the dressed transverse
coefficient by division by the limiting shifted-ladder determinant. Neither
the normalization scale nor the bare rung needs a separate nonzero limit. -/
theorem tendsto_inPlaneLadderSolvedVector_y_div
    {ι : Type*} {l : Filter ι} {rung : ι → (Fin 2 → ℂ)} {scale : ι → ℂ}
    {b D : ℂ} (hscale : ∀ᶠ q in l, scale q ≠ 0)
    (hy : Tendsto (fun q => rung q 1 / scale q) l (nhds b))
    (hdet : Tendsto (fun q => (1 - Matrix.planarRotationBlock (rung q)).det) l (nhds D)) (hD : D ≠ 0) :
    Tendsto (fun q => inPlaneLadderSolvedVector (rung q) 1 / scale q) l (nhds (b / D)) := by
  have hdetNe : ∀ᶠ q in l, (1 - Matrix.planarRotationBlock (rung q)).det ≠ 0 :=
    hdet.eventually_ne hD
  refine (hy.div hdet hD).congr' ?_
  change ∀ᶠ q in l, rung q 1 / scale q / (1 - Matrix.planarRotationBlock (rung q)).det =
    inPlaneLadderSolvedVector (rung q) 1 / scale q
  refine (hdetNe.and hscale).mono ?_
  intro q hdata
  have hd := hdata.1
  have _hq := hdata.2
  rw [inPlaneLadderSolvedVector_apply_y _ hd, div_right_comm]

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
    simp [F, inPlaneLadderSolvedVector_apply_x _ hdet, inPlaneLadderSolvedVector_apply_y _ hdet, Matrix.cons_val_zero, Matrix.cons_val_one] <;>
    field_simp [hx, hdet] <;> simp only [Matrix.det_one_sub_planarRotationBlock] <;> ring

/-- Without transverse mixing a nonsingular ladder reduces to the scalar factor. -/
theorem inPlaneLadderSolvedVector_zero_transverse (x : ℂ)
    (hd : (1 - Matrix.planarRotationBlock (![x, 0] : Fin 2 → ℂ)).det ≠ 0) :
    inPlaneLadderSolvedVector ((![x, 0] : Fin 2 → ℂ)) =
      (![(1 - x)⁻¹, 0] : Fin 2 → ℂ) := by
  have _hx : (1 - x) * (1 - x) ≠ 0 := by
    simpa [Matrix.det_one_sub_planarRotationBlock, pow_two] using hd
  funext direction
  fin_cases direction <;>
    simp [inPlaneLadderSolvedVector_apply_x _ hd, inPlaneLadderSolvedVector_apply_y _ hd,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.det_one_sub_planarRotationBlock, pow_two]

end

end QuantumTheory.Transport
