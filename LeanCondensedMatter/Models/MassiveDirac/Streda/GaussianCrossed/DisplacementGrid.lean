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

private theorem continuous_crossedTrace (diagram : GaussianCrossedDiagram)
    (G : SpectralSide → (Fin 2 → ℝ) → Matrix2)
    (J : Fin 2 → (Fin 2 → ℝ) → Matrix2)
    (hG : ∀ side, Continuous (G side)) (hJ : ∀ source, Continuous (J source)) :
    Continuous (gaussianCrossedTraceKernel diagram (G .retarded) (G .advanced) J) := by
  have hRn := (hG .retarded).comp (continuous_neg : Continuous fun r : Fin 2 → ℝ => -r)
  have hAn := (hG .advanced).comp (continuous_neg : Continuous fun r : Fin 2 → ℝ => -r)
  cases diagram with
  | x =>
    exact ((((hJ 0).matrix_mul hRn).matrix_mul (hJ 1)).matrix_mul hAn).matrix_trace
  | psi =>
    have h := ((((hJ 0).matrix_mul hRn).matrix_mul (hG .retarded)).matrix_mul
      ((hJ 1).comp (continuous_neg : Continuous fun r : Fin 2 → ℝ => -r))).matrix_trace
    exact h.add (Complex.continuous_conj.comp h)

private theorem continuous_bornDysonRealSpaceGreen
    (side : SpectralSide) (v m μ η g hbar pMax : ℝ)
    (hη : η ≠ 0) (hg : 0 ≤ g) (hpMax : 0 ≤ pMax) :
    Continuous (finiteCutoffContinuumBornDysonRealSpaceGreenMatrix side v m μ η g hbar pMax) := by
  apply continuous_matrix
  intro i j
  let f (p : Fin 2 → ℝ) :=
    finiteCutoffContinuumBornDysonGreenMatrix side v m (p 0) (p 1) μ η g hbar pMax i j
  change Continuous (finiteCutoffMomentumPolarInverseFourier hbar pMax (fun p θ => f (polarPoint2D p θ)))
  exact continuous_finiteCutoffMomentumPolarInverseFourier hbar pMax hpMax f
    ((continuous_bornDysonGreen side v m μ η g hbar pMax hη hg hpMax).matrix_elem i j)

/-- An ordered finite-cutoff current Fourier block is continuous in displacement. -/
theorem continuous_finiteCutoffContinuumBornDysonFourierVertex
    (side : SpectralSide) (V : Matrix2) (v m μ η g hbar pMax : ℝ)
    (hη : η ≠ 0) (hg : 0 ≤ g) (hpMax : 0 ≤ pMax) :
    Continuous (finiteCutoffContinuumBornDysonFourierVertex side V v m μ η g hbar pMax) := by
  let f (s : SpectralSide) (p : Fin 2 → ℝ) :=
    finiteCutoffContinuumBornDysonGreenMatrix s v m (p 0) (p 1) μ η g hbar pMax
  have hf (s : SpectralSide) : Continuous (f s) :=
    continuous_bornDysonGreen s v m μ η g hbar pMax hη hg hpMax
  have hv : Continuous (fun p => f side p * V * f side.opposite p) :=
    ((hf side).matrix_mul continuous_const).matrix_mul (hf side.opposite)
  apply continuous_matrix
  intro i j
  let fᵥ (p : Fin 2 → ℝ) := (f side p * V * f side.opposite p) i j
  change Continuous (finiteCutoffMomentumPolarInverseFourier hbar pMax (fun p θ => fᵥ (polarPoint2D p θ)))
  exact continuous_finiteCutoffMomentumPolarInverseFourier hbar pMax hpMax fᵥ (hv.matrix_elem i j)

/-- The massive-Dirac crossed trace is continuous in Cartesian displacement
at finite momentum cutoff and nonzero broadening. -/
theorem continuous_finiteCutoffContinuumBornDysonGaussianCrossedTraceKernel
    (diagram : GaussianCrossedDiagram) (v m μ η g hbar pMax : ℝ)
    (hη : η ≠ 0) (hg : 0 ≤ g) (hpMax : 0 ≤ pMax) :
    Continuous (finiteCutoffContinuumBornDysonGaussianCrossedTraceKernel
      diagram v m μ η g hbar pMax) := by
  let G (side : SpectralSide) :=
    finiteCutoffContinuumBornDysonRealSpaceGreenMatrix side v m μ η g hbar pMax
  let V (source : Fin 2) : Matrix2 :=
    finiteCutoffContinuumBornDysonGaussianCrossedCurrentFactor v m μ η g hbar pMax • inPlanePauli source
  let J (source : Fin 2) :=
    finiteCutoffContinuumBornDysonFourierVertex .advanced (V source) v m μ η g hbar pMax
  change Continuous (gaussianCrossedTraceKernel diagram (G .retarded) (G .advanced) J)
  exact continuous_crossedTrace diagram G J
    (fun side => continuous_bornDysonRealSpaceGreen side v m μ η g hbar pMax hη hg hpMax)
    (fun source => continuous_finiteCutoffContinuumBornDysonFourierVertex .advanced (V source)
      v m μ η g hbar pMax hη hg hpMax)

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

/-- Sequential outer displacement refinement for the cyclic mixed-order crossed
trace. The constant vertices may be bare or chosen explicitly; the x
vertex lies between Gᴬ and Gᴿ, and the y vertex between Gᴿ and Gᴬ.
The target is the regulated polar displacement integral of that very trace,
not an identification with the same-order diagonal model. -/
theorem tendsto_gaussianCrossedMixedDisplacementGrid_integral
    (diagram : GaussianCrossedDiagram) (Vx Vy : Matrix2) (v m μ η g hbar pMax rMax : ℝ)
    (hη : η ≠ 0) (hg : 0 ≤ g) (hpMax : 0 ≤ pMax) (hrMax : 0 ≤ rMax) :
    let G (side : SpectralSide) :=
      finiteCutoffContinuumBornDysonRealSpaceGreenMatrix side v m μ η g hbar pMax
    let K := gaussianCrossedTraceKernel diagram (G .retarded) (G .advanced)
      (fun axis => finiteCutoffContinuumBornDysonFourierVertex
        (if axis = 0 then .advanced else .retarded) (if axis = 0 then Vx else Vy)
        v m μ η g hbar pMax)
    Tendsto (fun n : ℕ => ((g ^ 2 : ℝ) : ℂ) *
      ((∑' r : cutoffMomentumGrid rMax n, K r) / (n : ℂ) ^ 2)) atTop
      (𝓝 (((g ^ 2 : ℝ) : ℂ) * ∫ ρ in (0 : ℝ)..rMax, ∫ θ in (0 : ℝ)..(2 * Real.pi),
        (ρ : ℂ) * K (polarPoint2D ρ θ))) := by
  let G (side : SpectralSide) :=
    finiteCutoffContinuumBornDysonRealSpaceGreenMatrix side v m μ η g hbar pMax
  let J (axis : Fin 2) := finiteCutoffContinuumBornDysonFourierVertex
    (if axis = 0 then .advanced else .retarded) (if axis = 0 then Vx else Vy) v m μ η g hbar pMax
  let K := gaussianCrossedTraceKernel diagram (G .retarded) (G .advanced) J
  have hK : Continuous K := continuous_crossedTrace diagram G J
    (fun side => continuous_bornDysonRealSpaceGreen side v m μ η g hbar pMax hη hg hpMax)
    (fun axis => continuous_finiteCutoffContinuumBornDysonFourierVertex
      (if axis = 0 then .advanced else .retarded) (if axis = 0 then Vx else Vy)
      v m μ η g hbar pMax hη hg hpMax)
  have h := (tendsto_cutoffMomentumGrid_integral rMax K hK).const_mul ((g ^ 2 : ℝ) : ℂ)
  rwa [integral_momentumDisk_eq_polar rMax hrMax K hK] at h

end

end QuantumTheory.Models.MassiveDirac
