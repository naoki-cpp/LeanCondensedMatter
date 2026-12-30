import LeanCondensedMatter.Math.OperatorAlgebra.FiniteTrace
import LeanCondensedMatter.Transport.Disorder.GaussianCrossed
import LeanCondensedMatter.Models.MassiveDirac.Streda.GaussianCrossed.BlockDefect
import LeanCondensedMatter.Transport.Disorder.FiniteSiteTrace
import LeanCondensedMatter.Transport.Disorder.FiniteSiteFourier
import LeanCondensedMatter.Math.Analysis.Fourier.FiniteCyclic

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

open QuantumTheory.Transport QuantumTheory.Transport.FiniteSiteFourier ContinuousLinearMap FiniteFourier
open scoped BigOperators

noncomputable section

private def quarticFourierCrossingInterior
    {K : Type*} [Fintype K] [DecidableEq K] [AddCommGroup K]
    (X R Y : K → Matrix (Fin 2) (Fin 2) ℂ) : ℂ :=
  let A := fun k => (R k).conjTranspose
  let P := fun s => (characterFiberEmbedding (ι := Fin 2) s).comp (characterFiberEmbedding (ι := Fin 2) s).adjoint
  (∑ s, ∑ t, quarticTwoGreenSiteWord P (matrixMultiplier X) (matrixMultiplier R)
      (matrixMultiplier Y) (matrixMultiplier A) s t s t) -
    ∑ s, ∑ t, (fourBlockTrace P (matrixMultiplier A * matrixMultiplier X * matrixMultiplier R *
        matrixMultiplier Y * matrixMultiplier A) (matrixMultiplier A) (matrixMultiplier A) (matrixMultiplier A) s t s t +
      fourBlockTrace P (matrixMultiplier R * matrixMultiplier Y * matrixMultiplier A * matrixMultiplier X *
        matrixMultiplier R) (matrixMultiplier R) (matrixMultiplier R) (matrixMultiplier R) s t s t)

private theorem quarticFourierCrossingInterior_eq_crossedTrace
    {K : Type*} [Fintype K] [DecidableEq K] [AddCommGroup K]
    (X R Y : K → Matrix (Fin 2) (Fin 2) ℂ)
    (hX : ∀ k, (X k).IsHermitian) (hY : ∀ k, (Y k).IsHermitian) :
    let A := fun k => (R k).conjTranspose
    let J := ![inverseFourierCoeff (fun k => A k * X k * R k), inverseFourierCoeff (fun k => R k * Y k * A k)]
    quarticFourierCrossingInterior X R Y =
      ∑ s, ∑ t, (gaussianCrossedTraceKernel .x (inverseFourierCoeff R) (inverseFourierCoeff A) J (s - t) +
        gaussianCrossedTraceKernel .psi (inverseFourierCoeff R) (inverseFourierCoeff A) J (s - t)) := by
  intro A J
  have hXX : IsSelfAdjoint (matrixMultiplier X) :=
    (star_matrixMultiplier X).trans (congrArg matrixMultiplier (funext hX))
  have hYY : IsSelfAdjoint (matrixMultiplier Y) :=
    (star_matrixMultiplier Y).trans (congrArg matrixMultiplier (funext hY))
  have h := quarticTwoGreenSiteWord_crossing_eq_endpoints_add_gaussianCrossed Finset.univ
    (characterFiberEmbedding (K := K) (ι := Fin 2)) (fun s => (characterFiberEmbedding (ι := Fin 2) s).adjoint)
    (fun _ => by rw [IsSelfAdjoint, star_eq_adjoint, adjoint_comp, adjoint_adjoint])
    (matrixMultiplier X) (matrixMultiplier R) (matrixMultiplier Y) (matrixMultiplier A)
    hXX hYY (star_matrixMultiplier R) (· - ·) (fun s t => (neg_sub s t).symm)
    (inverseFourierCoeff R) (inverseFourierCoeff A) J (characterFiberBlock_matrixMultiplier R) (characterFiberBlock_matrixMultiplier A)
    (fun s t => by
      change _ = inverseFourierCoeff (A * X * R) (s - t)
      simpa only [matrixBlock, map_mul] using characterFiberBlock_matrixMultiplier (A * X * R) s t)
    (fun s t => by
      change _ = inverseFourierCoeff (R * Y * A) (s - t)
      simpa only [matrixBlock, map_mul] using characterFiberBlock_matrixMultiplier (R * Y * A) s t)
  exact sub_eq_iff_eq_add'.mpr h

/-- Per-area opposite-site fourth-order contraction with the two endpoint words
subtracted explicitly. The finite kernels are computed from the supplied
momentum matrices, not assumed equal to the continuum kernels. The lift assigns
odd, injective physical coordinates to separations (e.g. centered representatives
on an odd square torus scaled by the lattice spacing). The zero extension is
evaluated only at lifted sites and their negatives. No approximation of an
integral or claim about the unmixed words is used. The model's Pauli vertices are
dimensionless; the charge-current and Bastin prefactors remain downstream. -/
theorem finiteFourierCrossing_tracePerArea_eq_massiveDirac_model_add_defect
    {K : Type*} [Fintype K] [DecidableEq K] [AddCommGroup K]
    (X R Y : K → Matrix (Fin 2) (Fin 2) ℂ)
    (hX : ∀ k, (X k).IsHermitian) (hY : ∀ k, (Y k).IsHermitian)
    (lift : AddChar K ℂ → (Fin 2 → ℝ)) (hinj : Function.Injective lift)
    (hneg : ∀ s, lift (-s) = -lift s)
    (a v m μ η g hbar pMax : ℝ) [NeZero hbar] (ha : a ≠ 0) :
    let A := fun k => (R k).conjTranspose
    let J := ![inverseFourierCoeff (fun k => A k * X k * R k), inverseFourierCoeff (fun k => R k * Y k * A k)]
    let phys := fun (F : AddChar K ℂ → Matrix (Fin 2) (Fin 2) ℂ) r =>
      ((a : ℂ)⁻¹) • Function.extend lift F 0 r
    let out (d : GaussianCrossedDiagram) (s : AddChar K ℂ) :=
      finiteCutoffContinuumBornDysonGaussianCrossedTraceKernel d v m μ η g hbar pMax (lift s) +
        finiteSiteGaussianCrossedBlockDefect d v m μ η g hbar pMax
          (phys (inverseFourierCoeff R)) (phys (inverseFourierCoeff A)) (fun i => phys (J i)) (lift s)
    ((g / a : ℝ) : ℂ)^2 / (((Fintype.card (AddChar K ℂ) : ℝ) * a : ℝ) : ℂ) *
      quarticFourierCrossingInterior X R Y = (g : ℂ)^2 * ∑ s, (a : ℂ) * ∑ d, out d s := by
  intro A J phys out
  rw [quarticFourierCrossingInterior_eq_crossedTrace X R Y hX hY]
  have ha' : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha
  have hphys (F : AddChar K ℂ → Matrix (Fin 2) (Fin 2) ℂ) (s : AddChar K ℂ) :
      (a : ℂ) • phys F (lift s) = F s := by
    change (a : ℂ) • ((a : ℂ)⁻¹ • Function.extend lift F 0 (lift s)) = F s
    rw [hinj.extend_apply, smul_smul, mul_inv_cancel₀ ha', one_smul]
  have hmodel (d : GaussianCrossedDiagram) (s : AddChar K ℂ) :
      gaussianCrossedTraceKernel d (inverseFourierCoeff R) (inverseFourierCoeff A) J s =
        (a : ℂ)^4 * out d s := by
    dsimp only [out]
    rw [← finiteSiteGaussianCrossedTraceKernel_eq_model_add_blockDefect]
    refine Eq.trans ?_ (congrArg (fun T : Matrix (Fin 2) (Fin 2) ℂ => T 0 1)
      (gaussianCrossedTraceTensor_smul_real d a (phys (inverseFourierCoeff R))
        (phys (inverseFourierCoeff A)) (fun i => phys (J i)) (lift s)))
    cases d <;> simp only [gaussianCrossedTraceKernel, gaussianCrossedTraceTensor,
      gaussianCrossedTraceWord, ← hneg, hphys]
  change _ * (∑ s, ∑ t,
    (gaussianCrossedTraceKernel .x (inverseFourierCoeff R) (inverseFourierCoeff A) J (s - t) +
      gaussianCrossedTraceKernel .psi (inverseFourierCoeff R) (inverseFourierCoeff A) J (s - t))) = _
  simp_rw [hmodel .x, hmodel .psi]
  simpa only [sum_gaussianCrossedDiagram, mul_add] using
    whiteNoise_crossed_tracePerArea (fun s t : AddChar K ℂ => s - t)
      (fun s => (Equiv.subLeft s).bijective) g a ha (fun s => ∑ d, out d s)

end

end QuantumTheory.Models.MassiveDirac
