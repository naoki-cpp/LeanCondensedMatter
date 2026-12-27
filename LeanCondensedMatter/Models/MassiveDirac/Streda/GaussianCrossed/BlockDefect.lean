import Mathlib.LinearAlgebra.Multilinear.Basic
import LeanCondensedMatter.Models.MassiveDirac.Streda.GaussianCrossed.RealSpace
import LeanCondensedMatter.Transport.Disorder.GaussianCrossed
import Mathlib.Tactic.Abel

set_option linter.style.header false

/-!
# Block defects in finite crossed-trace comparisons

Compare the ordered X and Ψ traces of supplied finite spinor blocks with the
massive-Dirac reference Fourier blocks at fixed cutoff and broadening. The
telescoping trace identity is independent of the site and momentum basis;
the site and finite Fourier comparisons account for those separately.
-/

namespace QuantumTheory.Models.MassiveDirac

open QuantumTheory.Transport

noncomputable section

private def fourMatrixBlockDefect (B C D E b c d e : Matrix (Fin 2) (Fin 2) ℂ) : ℂ :=
  Matrix.trace ((B - b) * C * D * E) + Matrix.trace (b * (C - c) * D * E) +
    Matrix.trace (b * c * (D - d) * E) + Matrix.trace (b * c * d * (E - e))

private theorem trace_four_blocks_sub (B C D E b c d e : Matrix (Fin 2) (Fin 2) ℂ) :
    Matrix.trace (B * C * D * E) - Matrix.trace (b * c * d * e) =
      fourMatrixBlockDefect B C D E b c d e := by
  let F := (Matrix.traceLinearMap (Fin 2) ℂ ℂ).compMultilinearMap
    (MultilinearMap.mkPiAlgebraFin ℂ 4 (Matrix (Fin 2) (Fin 2) ℂ))
  have eval (x : Fin 4 → Matrix (Fin 2) (Fin 2) ℂ) :
      F x = Matrix.trace (x 0 * x 1 * x 2 * x 3) := by
    change Matrix.trace (List.ofFn x).prod = _
    simp [List.ofFn_succ, Matrix.mul_assoc]
  have h := F.map_sub_map_piecewise ![b, c, d, e] ![B, C, D, E] Finset.univ
  norm_num [Fin.sum_univ_four, Finset.piecewise, eval] at h
  rw [← neg_sub, h]
  simp only [fourMatrixBlockDefect, ← neg_sub B b, ← neg_sub C c, ← neg_sub D d, ← neg_sub E e,
    Matrix.neg_mul, Matrix.mul_neg, Matrix.trace_neg, neg_add, neg_neg, add_assoc]

/-- Difference between two ordered crossed kernels, expanded so that each
trace contains one explicit block difference. The arguments are finite retarded,
advanced and ordered current blocks, followed by their reference blocks. -/
def gaussianCrossedBlockDefect (diagram : GaussianCrossedDiagram)
    (gR gA R A : (Fin 2 → ℝ) → Matrix (Fin 2) (Fin 2) ℂ)
    (J j : Fin 2 → (Fin 2 → ℝ) → Matrix (Fin 2) (Fin 2) ℂ) (r : Fin 2 → ℝ) : ℂ :=
  match diagram with
  | .x => fourMatrixBlockDefect (J 0 r) (gR (-r)) (J 1 r) (gA (-r))
      (j 0 r) (R (-r)) (j 1 r) (A (-r))
  | .psi =>
    let z := fourMatrixBlockDefect (J 0 r) (gR (-r)) (gR r) (J 1 (-r))
      (j 0 r) (R (-r)) (R r) (j 1 (-r))
    z + (starRingEnd ℂ) z

/-- The exact change of the ordered crossed trace is the sum of its one-block
differences. In the Ψ trace the retarded block occurs twice, and the conjugate
placement is kept. No smallness or symmetry of either block family is assumed. -/
theorem gaussianCrossedTraceKernel_eq_reference_add_defect (diagram : GaussianCrossedDiagram)
    (gR gA R A : (Fin 2 → ℝ) → Matrix (Fin 2) (Fin 2) ℂ)
    (J j : Fin 2 → (Fin 2 → ℝ) → Matrix (Fin 2) (Fin 2) ℂ) (r : Fin 2 → ℝ) :
    gaussianCrossedTraceKernel diagram gR gA J r =
      gaussianCrossedTraceKernel diagram R A j r + gaussianCrossedBlockDefect diagram gR gA R A J j r := by
  apply sub_eq_iff_eq_add'.mp
  cases diagram <;>
    simp only [gaussianCrossedBlockDefect, gaussianCrossedTraceKernel, gaussianCrossedTraceTensor, gaussianCrossedTraceWord,
      ← trace_four_blocks_sub, map_sub]
  abel

/-- The error in using the physical model's Born-Dyson Fourier blocks in place of
the actual finite-site Green and ordered current blocks. Each traced error term
contains one explicit block difference. In Ψ the retarded block occurs twice. -/
def finiteSiteGaussianCrossedBlockDefect (diagram : GaussianCrossedDiagram)
    (v m μ η g hbar pMax : ℝ) (gR gA : (Fin 2 → ℝ) → Matrix (Fin 2) (Fin 2) ℂ)
    (J : Fin 2 → (Fin 2 → ℝ) → Matrix (Fin 2) (Fin 2) ℂ) (r : Fin 2 → ℝ) : ℂ :=
  let R := finiteCutoffContinuumBornDysonRealSpaceGreenMatrix .retarded v m μ η g hbar pMax
  let A := finiteCutoffContinuumBornDysonRealSpaceGreenMatrix .advanced v m μ η g hbar pMax
  let j := fun i => finiteCutoffContinuumBornDysonGaussianCrossedRealSpaceCurrentBlock
    i v m μ η g hbar pMax
  gaussianCrossedBlockDefect diagram gR gA R A J j r

/-- A direct comparison between the spinor blocks from the finite-site crossing
contraction and the existing massive-Dirac crossed trace kernel. In particular
the source-block residual compares the finite `R Y A` orientation with the
model's Eq. (14) `A (F σy) R`; equal vertex order is not an input. Bare-to-Born,
dressing and discretization discrepancies need not vanish. -/
theorem finiteSiteGaussianCrossedTraceKernel_eq_model_add_blockDefect
    (diagram : GaussianCrossedDiagram) (v m μ η g hbar pMax : ℝ)
    (gR gA : (Fin 2 → ℝ) → Matrix (Fin 2) (Fin 2) ℂ)
    (J : Fin 2 → (Fin 2 → ℝ) → Matrix (Fin 2) (Fin 2) ℂ) (r : Fin 2 → ℝ) :
    gaussianCrossedTraceKernel diagram gR gA J r =
      finiteCutoffContinuumBornDysonGaussianCrossedTraceKernel diagram v m μ η g hbar pMax r +
        finiteSiteGaussianCrossedBlockDefect diagram v m μ η g hbar pMax gR gA J r := by
  exact gaussianCrossedTraceKernel_eq_reference_add_defect diagram gR gA _ _ J _ r

end

end QuantumTheory.Models.MassiveDirac
