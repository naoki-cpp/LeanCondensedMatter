import LeanCondensedMatter.Models.MassiveDirac.Streda.GaussianCrossed.RealSpaceIntegral
import LeanCondensedMatter.Models.MassiveDirac.Disorder.Propagator.BornDyson.Invertibility
import LeanCondensedMatter.Transport.Analysis.MomentumGrid
import Mathlib.Topology.Instances.Matrix

set_option linter.style.header false

/-!
# Displacement quadrature for the regulated Gaussian crossed diagrams

After the momentum integrals defining the current and Green blocks, the remaining
displacement integral is a two-dimensional Lebesgue integral over a fixed disk.
The outer grid contributes only its cell area, not a second momentum measure.
-/

namespace QuantumTheory.Models.MassiveDirac

open InternalSpace QuantumTheory.Transport PolarRadialKernels Filter MeasureTheory
open scoped Topology

noncomputable section

private theorem continuous_bornDysonGreen
    (side : SpectralSide) (v m μ η g hbar pMax : ℝ)
    (hη : η ≠ 0) (hg : 0 ≤ g) (hpMax : 0 ≤ pMax) :
    Continuous (fun p : Fin 2 → ℝ =>
      finiteCutoffContinuumBornDysonGreenMatrix side v m (p 0) (p 1) μ η g hbar pMax) := by
  let D (p : Fin 2 → ℝ) :=
    finiteCutoffContinuumBornDysonDenominator side v m (p 0) (p 1) μ η g hbar pMax
  have hd : Continuous D := by
    unfold D finiteCutoffContinuumBornDysonDenominator
    fun_prop
  have hi : Continuous (fun p => (D p)⁻¹) :=
    hd.inv₀ fun p => finiteCutoffContinuumBornDysonDenominator_ne_zero
      side v m (p 0) (p 1) μ η g hbar pMax hη hg hpMax
  have hx : Continuous (fun p : Fin 2 → ℝ => ((v * p 0 : ℝ) : ℂ)) :=
    Complex.continuous_ofReal.comp (continuous_const.mul (continuous_apply 0))
  have hy : Continuous (fun p : Fin 2 → ℝ => ((v * p 1 : ℝ) : ℂ)) :=
    Complex.continuous_ofReal.comp (continuous_const.mul (continuous_apply 1))
  apply continuous_matrix
  intro i j
  simp only [finiteCutoffContinuumBornDysonGreenMatrix, finiteCutoffContinuumBornDysonScalarCoefficient,
    finiteCutoffContinuumBornDysonPauliCoefficient, InternalSpace.pauliAxisComponent,
    Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  exact (((hi.mul continuous_const).mul continuous_const).add
    ((hi.mul hx).mul continuous_const) |>.add
    ((hi.mul hy).mul continuous_const)).add ((hi.mul continuous_const).mul continuous_const)

/-- At finite momentum cutoff and nonzero broadening the massive-Dirac crossed
trace is continuous in Cartesian displacement, with the `Ψ` conjugate
term and every reversal of displacement kept in the kernel. -/
theorem continuous_finiteCutoffContinuumBornDysonGaussianCrossedTraceKernel
    (diagram : GaussianCrossedDiagram) (v m μ η g hbar pMax : ℝ)
    (hη : η ≠ 0) (hg : 0 ≤ g) (hpMax : 0 ≤ pMax) :
    Continuous (finiteCutoffContinuumBornDysonGaussianCrossedTraceKernel
      diagram v m μ η g hbar pMax) := by
  let f (side : SpectralSide) (p : Fin 2 → ℝ) :=
    finiteCutoffContinuumBornDysonGreenMatrix side v m (p 0) (p 1) μ η g hbar pMax
  have hf (s : SpectralSide) : Continuous (f s) :=
    continuous_bornDysonGreen s v m μ η g hbar pMax hη hg hpMax
  let G (side : SpectralSide) :=
    finiteCutoffContinuumBornDysonRealSpaceGreenMatrix side v m μ η g hbar pMax
  have hG (side : SpectralSide) : Continuous (G side) := by
    apply continuous_matrix
    intro i j
    exact continuous_finiteCutoffMomentumPolarInverseFourier hbar pMax hpMax _
      ((hf side).matrix_elem i j)
  let J (source : Fin 2) :=
    finiteCutoffContinuumBornDysonGaussianCrossedRealSpaceCurrentBlock source v m μ η g hbar pMax
  have hJ (source : Fin 2) : Continuous (J source) := by
    let V : Matrix2 := finiteCutoffContinuumBornDysonGaussianCrossedCurrentFactor
      v m μ η g hbar pMax • inPlanePauli source
    have hv : Continuous (fun p => f .advanced p * V * f .retarded p) :=
      ((hf .advanced).matrix_mul continuous_const).matrix_mul (hf .retarded)
    apply continuous_matrix
    intro i j
    exact continuous_finiteCutoffMomentumPolarInverseFourier hbar pMax hpMax _ (hv.matrix_elem i j)
  have hRn := (hG .retarded).comp (continuous_neg : Continuous fun r : Fin 2 → ℝ => -r)
  have hAn := (hG .advanced).comp (continuous_neg : Continuous fun r : Fin 2 → ℝ => -r)
  cases diagram with
  | x =>
    exact ((((hJ 0).matrix_mul hRn).matrix_mul (hJ 1)).matrix_mul hAn).matrix_trace
  | psi =>
    have h := ((((hJ 0).matrix_mul hRn).matrix_mul (hG .retarded)).matrix_mul
      ((hJ 1).comp (continuous_neg : Continuous fun r : Fin 2 → ℝ => -r))).matrix_trace
    exact h.add (Complex.continuous_conj.comp h)

/-- With both cutoffs, the broadening and the disorder strength held fixed,
the displacement-grid sum of the regulated crossed trace converges to the
existing weighted real-space integral. The factor `g²` is the two scalar
correlators; the outer Jacobian is the ordinary displacement cell area
`1/n²`. This step follows the separate momentum limits and asserts no
joint refinement of an underlying torus, DC limit or cutoff removal. -/
theorem tendsto_gaussianCrossedDisplacementGrid_weightedRealSpaceIntegral
    (diagram : GaussianCrossedDiagram) (v m μ η g hbar pMax rMax : ℝ)
    (hη : η ≠ 0) (hg : 0 ≤ g) (hpMax : 0 ≤ pMax) (hrMax : 0 ≤ rMax) :
    Tendsto (fun n : ℕ => ((g ^ 2 : ℝ) : ℂ) *
      ((∑' r : cutoffMomentumGrid rMax n,
        finiteCutoffContinuumBornDysonGaussianCrossedTraceKernel diagram v m μ η g hbar pMax r) /
        (n : ℂ) ^ 2)) atTop
      (𝓝 (finiteCutoffContinuumBornDysonGaussianCrossedWeightedRealSpaceIntegral
        diagram v m μ η g hbar pMax rMax)) := by
  let F := finiteCutoffContinuumBornDysonGaussianCrossedTraceKernel diagram v m μ η g hbar pMax
  have hF : Continuous F :=
    continuous_finiteCutoffContinuumBornDysonGaussianCrossedTraceKernel
      diagram v m μ η g hbar pMax hη hg hpMax
  have h := (tendsto_cutoffMomentumGrid_integral rMax F hF).const_mul ((g ^ 2 : ℝ) : ℂ)
  rw [integral_momentumDisk_eq_polar rMax hrMax F hF] at h
  exact h

end

end QuantumTheory.Models.MassiveDirac
