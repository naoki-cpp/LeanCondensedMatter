import LeanCondensedMatter.Math.Analysis.Fourier.DiskGrid
import LeanCondensedMatter.Models.MassiveDirac.Streda.GaussianCrossed.RealSpaceIntegral
import LeanCondensedMatter.Transport.Disorder.GaussianCrossed
import LeanCondensedMatter.Models.MassiveDirac.Disorder.Propagator.BornDyson.Invertibility
import LeanCondensedMatter.Transport.Analysis.MomentumGrid
import LeanCondensedMatter.Transport.Disorder.FiniteSiteFourier
import Mathlib.Topology.Instances.Matrix

set_option linter.style.header false

/-!
# Displacement quadrature for the regulated Gaussian crossed diagrams

After the momentum integrals defining the current and Green blocks, the remaining
displacement integral is a two-dimensional Lebesgue integral over a fixed disk.
The outer grid contributes only its cell area, not a second momentum measure.
-/

namespace QuantumTheory.Models.MassiveDirac

open DiskGrid
open InternalSpace QuantumTheory.Transport PolarRadialKernels Filter MeasureTheory
open scoped Topology Pointwise

noncomputable section

/-- The crossed trace of continuous Green and current blocks is continuous in displacement. -/
theorem continuous_crossedTrace (diagram : GaussianCrossedDiagram)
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

/-- A regulated Born–Dyson Green matrix at finite momentum cutoff is continuous in displacement. -/
theorem continuous_bornDysonRealSpaceGreen
    (side : SpectralSide) (v m μ η g hbar pMax : ℝ) [NeZero hbar]
    (hη : η ≠ 0) (hg : 0 ≤ g) (hpMax : 0 ≤ pMax) :
    Continuous (finiteCutoffContinuumBornDysonRealSpaceGreenMatrix side v m μ η g hbar pMax) := by
  apply continuous_matrix
  intro i j
  let f (p : Fin 2 → ℝ) :=
    finiteCutoffContinuumBornDysonGreenMatrix side v m (p 0) (p 1) μ η g hbar pMax i j
  change Continuous (finiteCutoffMomentumPolarInverseFourier hbar pMax (fun p θ => f (polarPoint2D p θ)))
  exact continuous_finiteCutoffMomentumPolarInverseFourier hbar pMax hpMax f
    ((continuous_finiteCutoffContinuumBornDysonGreenMatrix side v m μ η g hbar pMax hη hg hpMax).matrix_elem i j)

/-- With cutoff, width, and displacement fixed, Cartesian momentum quadrature
of an actual massive-Dirac Born-Dyson Green entry tends to its existing
polar inverse-Fourier block. This limit does not identify the Cartesian
grid with a chosen torus grid or change the disorder or external regulator. -/
theorem tendsto_massiveDiracGreenEntry_cutoffMomentumGrid
    (side : SpectralSide) (v m μ η g hbar : ℝ) [_hbar_ne : NeZero hbar] (pMax : ℝ)
    (hη : η ≠ 0) (hg : 0 ≤ g) (hpMax : 0 ≤ pMax)
    (r : Fin 2 → ℝ) (i j : Fin 2) :
    Tendsto (fun n : ℕ => (momentumMeasurePrefactor hbar : ℂ) *
      ((∑' k : cutoffMomentumGrid pMax n,
        Complex.exp (Complex.I * (((dotProduct (k : Fin 2 → ℝ) r / hbar : ℝ) : ℂ))) *
          finiteCutoffContinuumBornDysonGreenMatrix side v m (k.1 0) (k.1 1)
            μ η g hbar pMax i j) / (n : ℂ)^2)) atTop
      (𝓝 (finiteCutoffContinuumBornDysonRealSpaceGreenMatrix side v m μ η g hbar pMax r i j)) := by
  let f := fun k : Fin 2 → ℝ =>
    finiteCutoffContinuumBornDysonGreenMatrix side v m (k 0) (k 1) μ η g hbar pMax i j
  exact tendsto_cutoffMomentumGrid_inverseFourier hbar pMax hpMax f
    ((continuous_finiteCutoffContinuumBornDysonGreenMatrix side v m μ η g hbar pMax hη hg hpMax).matrix_elem i j) r

/-- An ordered finite-cutoff current Fourier block is continuous in displacement. -/
theorem continuous_finiteCutoffContinuumBornDysonFourierVertex
    (side : SpectralSide) (V : Matrix2) (v m μ η g hbar pMax : ℝ) [NeZero hbar]
    (hη : η ≠ 0) (hg : 0 ≤ g) (hpMax : 0 ≤ pMax) :
    Continuous (finiteCutoffContinuumBornDysonFourierVertex side V v m μ η g hbar pMax) := by
  let f (s : SpectralSide) (p : Fin 2 → ℝ) :=
    finiteCutoffContinuumBornDysonGreenMatrix s v m (p 0) (p 1) μ η g hbar pMax
  have hf (s : SpectralSide) : Continuous (f s) :=
    continuous_finiteCutoffContinuumBornDysonGreenMatrix s v m μ η g hbar pMax hη hg hpMax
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
    (diagram : GaussianCrossedDiagram) (v m μ η g hbar pMax : ℝ) [NeZero hbar]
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
    (diagram : GaussianCrossedDiagram) (v m μ η g hbar pMax rMax : ℝ) [NeZero hbar]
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

private def mixedBornDysonTrace (d : GaussianCrossedDiagram) (Vx Vy : Matrix2)
    (v m μ η g ℏ P : ℝ) [NeZero ℏ] : (Fin 2 → ℝ) → ℂ :=
  let G s := finiteCutoffContinuumBornDysonRealSpaceGreenMatrix s v m μ η g ℏ P
  gaussianCrossedTraceKernel d (G .retarded) (G .advanced)
    (fun axis => finiteCutoffContinuumBornDysonFourierVertex
      (if axis = 0 then .advanced else .retarded) (if axis = 0 then Vx else Vy) v m μ η g ℏ P)

private theorem continuous_mixedBornDysonTrace
    (d : GaussianCrossedDiagram) (Vx Vy : Matrix2) (v m μ η g ℏ P : ℝ) [NeZero ℏ]
    (hη : η ≠ 0) (hg : 0 ≤ g) (hP : 0 ≤ P) :
    Continuous (mixedBornDysonTrace d Vx Vy v m μ η g ℏ P) := by
  let G (s : SpectralSide) := finiteCutoffContinuumBornDysonRealSpaceGreenMatrix s v m μ η g ℏ P
  let J (i : Fin 2) := finiteCutoffContinuumBornDysonFourierVertex
    (if i = 0 then .advanced else .retarded) (if i = 0 then Vx else Vy) v m μ η g ℏ P
  exact continuous_crossedTrace d G J
    (fun s => continuous_bornDysonRealSpaceGreen s v m μ η g ℏ P hη hg hP)
    (fun i => continuous_finiteCutoffContinuumBornDysonFourierVertex
      (if i = 0 then .advanced else .retarded) (if i = 0 then Vx else Vy) v m μ η g ℏ P hη hg hP)

/-- Sequential outer displacement refinement for the cyclic mixed-order crossed
trace. The constant vertices may be bare or chosen explicitly; the x
vertex lies between Gᴬ and Gᴿ, and the y vertex between Gᴿ and Gᴬ.
The target is the regulated polar displacement integral of that very trace,
not an identification with the same-order diagonal model. -/
theorem tendsto_gaussianCrossedMixedDisplacementGrid_integral
    (diagram : GaussianCrossedDiagram) (Vx Vy : Matrix2) (v m μ η g hbar pMax rMax : ℝ) [NeZero hbar]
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
  let T := mixedBornDysonTrace diagram Vx Vy v m μ η g hbar pMax
  have hT := continuous_mixedBornDysonTrace diagram Vx Vy v m μ η g hbar pMax hη hg hpMax
  have h := (tendsto_cutoffMomentumGrid_integral rMax T hT).const_mul ((g ^ 2 : ℝ) : ℂ)
  rwa [integral_momentumDisk_eq_polar rMax hrMax T hT] at h

private def displacementIndex (M : ℕ) (q : Fin 2 → ℝ) : ℤ × ℤ :=
  (⌊(M : ℝ) * q 0⌋, ⌊(M : ℝ) * q 1⌋)

private theorem displacementIndex_spec (c R : ℝ) (M : ℕ) (hM : M ≠ 0) (q : cutoffMomentumGrid R M) :
    ![c / M * ((displacementIndex M q).1 : ℝ), c / M * ((displacementIndex M q).2 : ℝ)] = c • q.val := by
  have hqmem := (Set.ext_iff.mp (cutoffMomentumGrid_eq R hM) q.val).mp q.property
  obtain ⟨v, hv, he⟩ := hqmem.2
  have hq : ∀ j, ∃ z : ℤ, (z : ℝ) = v j := by
    simpa only [Pi.basisFun_repr, Set.mem_range, algebraMap_int_eq, Int.coe_castRingHom] using
      ((Pi.basisFun ℝ (Fin 2)).mem_span_iff_repr_mem ℤ v).mp hv
  have hh (j) : (⌊(M : ℝ) * q.val j⌋ : ℝ) = M * q.val j := by
    obtain ⟨z, hz⟩ := hq j
    have hm : (M : ℝ) * q.val j = (z : ℝ) := by
      rw [← he]
      change (M : ℝ) * ((M : ℝ)⁻¹ * v j) = (z : ℝ)
      rw [← mul_assoc, mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hM), one_mul, hz]
    rw [hm, Int.floor_intCast]
  funext j
  fin_cases j <;> simp [displacementIndex, hh] <;> field_simp [Nat.cast_ne_zero.mpr hM]

/-- Mixed crossed trace of the actual square-torus Fourier blocks with displacement window
`rMax`. The positive outer mesh index is `M+1`; the torus side is `(M+1)(n+1)`.
The dimensionless coordinate `q` runs over the integer mesh in the disk of radius
`rMax/(2πℏ)`, so the physical displacement is `(2πℏ) q`. Integer offsets are lifted to this window and
evaluated periodically; this is not a sum over all distinct torus displacements. -/
def finiteSiteMixedCrossedDisplacementSum (d : GaussianCrossedDiagram) (Vx Vy : Matrix2)
    (v m μ η g ℏ P rMax : ℝ) [NeZero ℏ] (_hℏ : 0 < ℏ) (M n : ℕ) : ℂ :=
  let c : ℝ := 2 * Real.pi * ℏ
  let a : ℝ := c / ((M + 1 : ℕ) : ℝ)
  let G (s : SpectralSide) (p : Fin 2 → ℝ) :=
    finiteCutoffContinuumBornDysonGreenMatrix s v m (p 0) (p 1) μ η g ℏ P
  let K := FiniteSiteFourier.physicalCutoffKernel (ι := Fin 2) (M+1) n P ℏ
  ((g ^ 2 : ℝ) : ℂ) * (a : ℂ)^2 * ∑' q : cutoffMomentumGrid (rMax / c) (M+1),
    gaussianCrossedTraceKernel d (K (G .retarded)) (K (G .advanced))
      ![K (G .advanced * (fun _ => Vx) * G .retarded), K (G .retarded * (fun _ => Vy) * G .advanced)]
      (displacementIndex (M+1) q)

private theorem inner_finiteSiteMixedCrossedDisplacementSum
    (d : GaussianCrossedDiagram) (Vx Vy : Matrix2) (v m μ η g ℏ P rMax : ℝ) [NeZero ℏ]
    (hη : η ≠ 0) (hg : 0 ≤ g) (hℏ : 0 < ℏ) (hP : 0 ≤ P)
    (M : ℕ) (hM : 2 * P < ((M + 1 : ℕ) : ℝ)) :
    let c : ℝ := 2 * Real.pi * ℏ
    let a : ℝ := c / ((M + 1 : ℕ) : ℝ)
    Tendsto (finiteSiteMixedCrossedDisplacementSum d Vx Vy v m μ η g ℏ P rMax hℏ M) atTop
      (𝓝 (((g ^ 2 : ℝ) : ℂ) * (a : ℂ)^2 * ∑' q : cutoffMomentumGrid (rMax/c) (M+1),
        mixedBornDysonTrace d Vx Vy v m μ η g ℏ P (c • q.val))) := by
  classical
  let c : ℝ := 2 * Real.pi * ℏ
  let a : ℝ := c / ((M + 1 : ℕ) : ℝ)
  let G (s : SpectralSide) (p : Fin 2 → ℝ) :=
    finiteCutoffContinuumBornDysonGreenMatrix s v m (p 0) (p 1) μ η g ℏ P
  let K n := FiniteSiteFourier.physicalCutoffKernel (ι := Fin 2) (M+1) n P ℏ
  let B n := gaussianCrossedTraceKernel d (K n (G .retarded)) (K n (G .advanced))
    ![K n (G .advanced * (fun _ => Vx) * G .retarded), K n (G .retarded * (fun _ => Vy) * G .advanced)]
  let T := mixedBornDysonTrace d Vx Vy v m μ η g ℏ P
  let w := ((g ^ 2 : ℝ) : ℂ) * (a : ℂ)^2
  let D := cutoffMomentumGrid (rMax/c) (M+1)
  letI := (finite_cutoffMomentumGrid (rMax/c) (M + 1)).fintype
  have hG (s) : Continuous (G s) := continuous_finiteCutoffContinuumBornDysonGreenMatrix s _ _ _ _ _ _ _ hη hg hP
  have point (q : D) :
      Tendsto (fun n => w * B n (displacementIndex (M+1) q)) atTop (𝓝 (w * T (c • q.val))) := by
    let z := displacementIndex (M+1) q
    let pos (t : ℤ × ℤ) := ![a * (t.1 : ℝ), a * (t.2 : ℝ)]
    let B' (F : (Fin 2 → ℝ) → Matrix2) (t : ℤ × ℤ) := FiniteSiteFourier.polarCutoffKernel P ℏ F (pos t)
    have h := FiniteSiteFourier.tendsto_crossed_finite_displacement_sum d (M+1) P ℏ hP hℏ.ne' hM
      (fun _ => Vx) (G .retarded) (fun _ => Vy) (G .advanced) continuous_const (hG .retarded)
      continuous_const (hG .advanced) ((g ^ 2 : ℝ) : ℂ) {z}
    simp only [Finset.sum_singleton] at h
    have hpos : pos z = c • q.val := displacementIndex_spec c (rMax/c) (M+1) (Nat.succ_ne_zero M) q
    have hneg : pos (-z) = -(pos z) := by
      funext i
      fin_cases i <;> simp [pos]
    change Tendsto (fun n => w * B n z) atTop (𝓝 (w * T (c • q.val)))
    rw [← hpos]
    convert h using 2
    change w * T (pos z) = w * gaussianCrossedTraceKernel d (B' (G .retarded)) (B' (G .advanced))
      ![B' (G .advanced * (fun _ => Vx) * G .retarded), B' (G .retarded * (fun _ => Vy) * G .advanced)] z
    cases d <;> simp only [T, mixedBornDysonTrace, gaussianCrossedTraceKernel, gaussianCrossedTraceTensor, gaussianCrossedTraceWord, B',
      Matrix.cons_val_zero, Matrix.cons_val_one, Fin.isValue, one_ne_zero, ite_false, hneg] <;> rfl
  change Tendsto (fun n => w * ∑' q : D, B n (displacementIndex (M+1) q)) atTop
    (𝓝 (w * ∑' q : D, T (c • q.val)))
  simp only [tsum_fintype, Finset.mul_sum]
  exact tendsto_finsetSum Finset.univ (fun q _ => point q)

/-- Sequential torus-to-continuum limit of the mixed crossed traces at fixed nonzero
broadening, fixed momentum cutoff and fixed physical displacement radius. The measured vertex
is A X R, the source R Y A; the second limit refines displacement *after* the first momentum
limit. Inner convergence holds for sufficiently fine outer grids.
Neither an unbounded-displacement nor a weak-disorder/DC limit is asserted. -/
theorem tendsto_finiteSiteMixedCrossedDisplacementSum_iterated
    (d : GaussianCrossedDiagram) (Vx Vy : Matrix2) (v m μ η g ℏ P rMax : ℝ) [NeZero ℏ]
    (hη : η ≠ 0) (hg : 0 ≤ g) (hℏ : 0 < ℏ) (hP : 0 ≤ P) (hr : 0 ≤ rMax) :
    let G s := finiteCutoffContinuumBornDysonRealSpaceGreenMatrix s v m μ η g ℏ P
    let T := gaussianCrossedTraceKernel d (G .retarded) (G .advanced)
      (fun axis => finiteCutoffContinuumBornDysonFourierVertex
        (if axis = 0 then .advanced else .retarded) (if axis = 0 then Vx else Vy) v m μ η g ℏ P)
    ∃ S : ℕ → ℂ, (∀ᶠ M in atTop,
      Tendsto (finiteSiteMixedCrossedDisplacementSum d Vx Vy v m μ η g ℏ P rMax hℏ M)
        atTop (𝓝 (S M))) ∧
      Tendsto S atTop (𝓝 (((g ^ 2 : ℝ) : ℂ) * ∫ ρ in (0 : ℝ)..rMax, ∫ θ in (0 : ℝ)..(2 * Real.pi),
        (ρ : ℂ) * T (polarPoint2D ρ θ))) := by
  let c : ℝ := 2 * Real.pi * ℏ
  let T := mixedBornDysonTrace d Vx Vy v m μ η g ℏ P
  have hc : 0 < c := by dsimp [c]; positivity
  have hT := continuous_mixedBornDysonTrace d Vx Vy v m μ η g ℏ P hη hg hP
  have h := ((tendsto_cutoffMomentumGrid_scaledPolarIntegral c rMax hc hr T hT).comp (Filter.tendsto_add_atTop_nat 1)).const_mul
    ((g ^ 2 : ℝ) : ℂ)
  let S := fun M : ℕ => ((g ^ 2 : ℝ) : ℂ) * (((c : ℂ) / ((M + 1 : ℕ) : ℂ)) ^ 2 *
    ∑' q : cutoffMomentumGrid (rMax / c) (M + 1), T (c • q.val))
  refine ⟨S, ?_, h⟩
  filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually_gt_atTop (2 * P)] with M hM
  have hNy : 2 * P < ((M + 1 : ℕ) : ℝ) := by push_cast; linarith
  simpa only [S, Complex.ofReal_div, Complex.ofReal_natCast, mul_assoc, T, c] using
    inner_finiteSiteMixedCrossedDisplacementSum d Vx Vy v m μ η g ℏ P rMax hη hg hℏ hP M hNy

end

end QuantumTheory.Models.MassiveDirac
