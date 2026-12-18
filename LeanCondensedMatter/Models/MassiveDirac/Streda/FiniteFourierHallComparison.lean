import LeanCondensedMatter.Models.MassiveDirac.Streda.FiniteSiteHallComparison
import LeanCondensedMatter.Transport.Disorder.FiniteSiteFourier
import LeanCondensedMatter.Transport.Analysis.MomentumGrid

set_option linter.style.header false

/-!
# Finite Fourier normalization of the crossed Hall sector

The actual site blocks are finite inverse Fourier coefficients of the
retarded/advanced propagators and differently ordered current products. For
cell area `a`, divide each of these four blocks by `a` to use physical
momentum weights before comparing with the model Fourier block. White-noise
variance `g/a` and the trace per area then give a single displacement weight
`g² a`. The comparison is at fixed finite size, not a thermodynamic or
weak-disorder limit.
-/

namespace QuantumTheory.Models.MassiveDirac

open QuantumTheory.Transport QuantumTheory.Transport.FiniteSiteFourier ContinuousLinearMap Filter
open scoped BigOperators Topology

noncomputable section

private theorem gaussianCrossed_smul_blocks {D : Type*} [Neg D]
    (d : GaussianCrossedDiagram) (a : ℝ) (R A : D → Matrix (Fin 2) (Fin 2) ℂ)
    (J : Fin 2 → D → Matrix (Fin 2) (Fin 2) ℂ) (r : D) :
    gaussianCrossedTraceKernel d (fun r => (a : ℂ) • R r) (fun r => (a : ℂ) • A r)
        (fun i r => (a : ℂ) • J i r) r =
      (a : ℂ)^4 * gaussianCrossedTraceKernel d R A J r := by
  cases d <;> simp only [gaussianCrossedTraceKernel, smul_mul_assoc, mul_smul_comm,
    smul_smul, Matrix.trace_smul, smul_eq_mul, map_mul, Complex.conj_ofReal, mul_add]
  all_goals ring

private theorem star_fourierMultiplier {K : Type*} [Fintype K] [DecidableEq K]
    (B : K → Matrix (Fin 2) (Fin 2) ℂ) :
    star (multiplier B) = multiplier (fun k => (B k).conjTranspose) := by
  change star (Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Fin 2 × K) (Matrix.blockDiagonal B)) =
    Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Fin 2 × K) _
  rw [← map_star]
  exact congrArg (Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Fin 2 × K))
    (Matrix.blockDiagonal_conjTranspose B)

private theorem site_projection_selfAdjoint {K : Type*} [Fintype K] [AddCommGroup K]
    (s : AddChar K ℂ) :
    IsSelfAdjoint ((embedding (ι := Fin 2) s).comp (embedding (ι := Fin 2) s).adjoint) := by
  rw [IsSelfAdjoint, star_eq_adjoint, adjoint_comp, adjoint_adjoint]

private theorem siteBlock_three_multiplier {K : Type*} [Fintype K] [DecidableEq K] [AddCommGroup K]
    (B C D : K → Matrix (Fin 2) (Fin 2) ℂ) (s t : AddChar K ℂ) :
    siteMatrixBlock (embedding (ι := Fin 2)) (fun u => (embedding (ι := Fin 2) u).adjoint)
        (multiplier B * multiplier C * multiplier D) s t =
      kernel (B * C * D) (s - t) := by
  rw [← map_mul multiplier B C, ← map_mul multiplier (B * C) D]
  exact siteMatrixBlock_multiplier (B * C * D) s t

private theorem quarticFourierCrossing_sub_endpoints
    {K : Type*} [Fintype K] [DecidableEq K] [AddCommGroup K]
    (X R Y : K → Matrix (Fin 2) (Fin 2) ℂ)
    (hX : ∀ k, (X k).IsHermitian) (hY : ∀ k, (Y k).IsHermitian) :
    let A := fun k => (R k).conjTranspose
    let P := fun s => (embedding (ι := Fin 2) s).comp (embedding (ι := Fin 2) s).adjoint
    let J := ![kernel (fun k => A k * X k * R k), kernel (fun k => R k * Y k * A k)]
    (∑ s, ∑ t, quarticTwoGreenSiteWord P (multiplier X) (multiplier R)
          (multiplier Y) (multiplier A) s t s t) -
        (∑ s, ∑ t, (fourSiteTrace P (multiplier A * multiplier X * multiplier R *
            multiplier Y * multiplier A) (multiplier A) (multiplier A) (multiplier A) s t s t +
          fourSiteTrace P (multiplier R * multiplier Y * multiplier A * multiplier X *
            multiplier R) (multiplier R) (multiplier R) (multiplier R) s t s t)) =
      ∑ s, ∑ t, (gaussianCrossedTraceKernel .x (kernel R) (kernel A) J (s - t) +
        gaussianCrossedTraceKernel .psi (kernel R) (kernel A) J (s - t)) := by
  intro A P J
  have hXX : IsSelfAdjoint (multiplier X) :=
    (star_fourierMultiplier X).trans (congrArg multiplier (funext hX))
  have hYY : IsSelfAdjoint (multiplier Y) :=
    (star_fourierMultiplier Y).trans (congrArg multiplier (funext hY))
  have h := quarticTwoGreenSiteWord_crossing_eq_endpoints_add_gaussianCrossed
    (embedding (K := K) (ι := Fin 2)) (fun s => (embedding (ι := Fin 2) s).adjoint)
    site_projection_selfAdjoint (multiplier X) (multiplier R) (multiplier Y) (multiplier A)
    hXX hYY (star_fourierMultiplier R) (· - ·) (fun s t => (neg_sub s t).symm)
    (kernel R) (kernel A) J (siteMatrixBlock_multiplier R) (siteMatrixBlock_multiplier A)
    (siteBlock_three_multiplier A X R) (siteBlock_three_multiplier R Y A)
  exact sub_eq_iff_eq_add'.mpr h

/-- Per-area opposite-site fourth-order contraction with the two endpoint words
subtracted explicitly. The finite kernels are computed from the supplied
momentum matrices, not assumed equal to the continuum kernels. The lift assigns
odd, injective physical coordinates to separations (e.g. centered representatives
on an odd square torus scaled by the lattice spacing). No approximation of an
integral or claim about the unmixed words is used. The model's Pauli vertices are
dimensionless; the charge-current and Bastin prefactors remain downstream. -/
theorem finiteFourierCrossing_tracePerArea_eq_massiveDirac_model_add_defect
    {K : Type*} [Fintype K] [DecidableEq K] [AddCommGroup K]
    (X R Y : K → Matrix (Fin 2) (Fin 2) ℂ)
    (hX : ∀ k, (X k).IsHermitian) (hY : ∀ k, (Y k).IsHermitian)
    (lift : AddChar K ℂ → (Fin 2 → ℝ)) (hinj : Function.Injective lift)
    (hneg : ∀ s, lift (-s) = -lift s)
    (a v m μ η g hbar pMax : ℝ) (ha : a ≠ 0) :
    let A := fun k => (R k).conjTranspose
    let P := fun s => (embedding (ι := Fin 2) s).comp (embedding (ι := Fin 2) s).adjoint
    let J := ![kernel (fun k => A k * X k * R k), kernel (fun k => R k * Y k * A k)]
    let phys := fun (F : AddChar K ℂ → Matrix (Fin 2) (Fin 2) ℂ) r =>
      ((a : ℂ)⁻¹) • F (Function.invFun lift r)
    ((g / a : ℝ) : ℂ)^2 / (((Fintype.card (AddChar K ℂ) : ℝ) * a : ℝ) : ℂ) *
      ((∑ s, ∑ t, quarticTwoGreenSiteWord P (multiplier X) (multiplier R)
          (multiplier Y) (multiplier A) s t s t) -
        ∑ s, ∑ t, (fourSiteTrace P (multiplier A * multiplier X * multiplier R *
            multiplier Y * multiplier A) (multiplier A) (multiplier A) (multiplier A) s t s t +
          fourSiteTrace P (multiplier R * multiplier Y * multiplier A * multiplier X *
            multiplier R) (multiplier R) (multiplier R) (multiplier R) s t s t)) =
      (g : ℂ)^2 * ∑ s, (a : ℂ) *
        ∑ d : GaussianCrossedDiagram,
          (finiteCutoffContinuumBornDysonGaussianCrossedTraceKernel d v m μ η g hbar pMax (lift s) +
            finiteSiteGaussianCrossedBlockDefect d v m μ η g hbar pMax
              (phys (kernel R)) (phys (kernel A)) (fun i => phys (J i)) (lift s)) := by
  intro A P J phys
  rw [quarticFourierCrossing_sub_endpoints X R Y hX hY]
  have ha' : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha
  have hphys (F : AddChar K ℂ → Matrix (Fin 2) (Fin 2) ℂ) (s : AddChar K ℂ) :
      (a : ℂ) • phys F (lift s) = F s := by
    change (a : ℂ) • ((a : ℂ)⁻¹ • F (Function.invFun lift (lift s))) = F s
    rw [Function.leftInverse_invFun hinj s, smul_smul, mul_inv_cancel₀ ha', one_smul]
  have hmodel (d : GaussianCrossedDiagram) (s : AddChar K ℂ) :
      gaussianCrossedTraceKernel d (kernel R) (kernel A) J s =
        (a : ℂ)^4 *
          (finiteCutoffContinuumBornDysonGaussianCrossedTraceKernel d v m μ η g hbar pMax (lift s) +
            finiteSiteGaussianCrossedBlockDefect d v m μ η g hbar pMax
              (phys (kernel R)) (phys (kernel A)) (fun i => phys (J i)) (lift s)) := by
    rw [← finiteSiteGaussianCrossedTraceKernel_eq_model_add_blockDefect,
      ← gaussianCrossed_smul_blocks]
    cases d <;> simp only [gaussianCrossedTraceKernel, ← hneg, hphys]
  change ((g / a : ℝ) : ℂ)^2 / (((Fintype.card (AddChar K ℂ) : ℝ) * a : ℝ) : ℂ) *
    (∑ s, ∑ t, (gaussianCrossedTraceKernel .x (kernel R) (kernel A) J (s - t) +
      gaussianCrossedTraceKernel .psi (kernel R) (kernel A) J (s - t))) = _
  simp_rw [hmodel .x, hmodel .psi]
  simpa only [sum_gaussianCrossedDiagram, mul_add] using
    finiteSiteCrossed_whiteNoise_tracePerArea (fun s t : AddChar K ℂ => s - t)
      (fun s => (Equiv.subLeft s).bijective) g a ha (fun s => ∑ d : GaussianCrossedDiagram,
        finiteCutoffContinuumBornDysonGaussianCrossedTraceKernel d v m μ η g hbar pMax (lift s) +
          finiteSiteGaussianCrossedBlockDefect d v m μ η g hbar pMax
            (phys (kernel R)) (phys (kernel A)) (fun i => phys (J i)) (lift s))


/-- With cutoff, width, and displacement fixed, Cartesian momentum quadrature
of an actual massive-Dirac Born-Dyson Green entry tends to its existing
polar inverse-Fourier block. This limit does not identify the Cartesian
grid with a chosen torus grid or change the disorder or external regulator. -/
theorem tendsto_massiveDiracGreenEntry_cutoffMomentumGrid
    (side : SpectralSide) (v m μ η g hbar pMax : ℝ)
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
  let D := fun k : Fin 2 → ℝ =>
    finiteCutoffContinuumBornDysonDenominator side v m (k 0) (k 1) μ η g hbar pMax
  have hd : Continuous D := by
    unfold D finiteCutoffContinuumBornDysonDenominator
    fun_prop
  have hi : Continuous (fun k => (D k)⁻¹) :=
    hd.inv₀ fun k => finiteCutoffContinuumBornDysonDenominator_ne_zero
      side v m (k 0) (k 1) μ η g hbar pMax hη hg hpMax
  have hx : Continuous (fun k : Fin 2 → ℝ => ((v * k 0 : ℝ) : ℂ)) :=
    Complex.continuous_ofReal.comp (continuous_const.mul (continuous_apply 0))
  have hy : Continuous (fun k : Fin 2 → ℝ => ((v * k 1 : ℝ) : ℂ)) :=
    Complex.continuous_ofReal.comp (continuous_const.mul (continuous_apply 1))
  have hf : Continuous f := by
    simp only [f, finiteCutoffContinuumBornDysonGreenMatrix,
      finiteCutoffContinuumBornDysonScalarCoefficient, finiteCutoffContinuumBornDysonPauliCoefficient,
      InternalSpace.pauliAxisComponent, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    exact (((hi.mul continuous_const).mul continuous_const).add
      ((hi.mul hx).mul continuous_const) |>.add
      ((hi.mul hy).mul continuous_const)).add ((hi.mul continuous_const).mul continuous_const)
  exact tendsto_cutoffMomentumGrid_inverseFourier hbar pMax hpMax f hf r

end

end QuantumTheory.Models.MassiveDirac
