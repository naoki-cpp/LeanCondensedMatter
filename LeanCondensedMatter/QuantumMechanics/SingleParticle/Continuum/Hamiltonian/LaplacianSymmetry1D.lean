import LeanCondensedMatter.QuantumMechanics.SingleParticle.Continuum.Hamiltonian.Closed1D
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.Analysis.Fourier.LpSpace
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Analysis.InnerProductSpace.LinearPMap

set_option linter.style.header false

/-!
# Green identity and symmetry of the one-dimensional Sobolev Laplacian

The distributional `H²` Laplacian has the expected real Fourier symbol

`-(2π)² |ξ|²`.

We first identify the Fourier transform of the `L²` Laplacian representative almost everywhere,
using uniqueness of locally integrable functions that define the same distribution. Plancherel then
gives the first-derivative Green identity on `H¹ × H²`, from which symmetry follows.
-/

namespace QuantumMechanics
namespace SingleParticle
namespace Continuum

noncomputable section

open MeasureTheory FourierTransform
open scoped ENNReal MeasureTheory InnerProductSpace SchwartzMap Laplacian LineDeriv Real

private def laplacianFourierSymbol1D (x : ℝ) : ℂ :=
  ((-((2 * Real.pi) ^ 2) * ‖x‖ ^ 2 : ℝ) : ℂ)

/-- Fourier-transforming the distributional `H²` Laplacian gives multiplication by the usual
real Laplacian symbol. This statement is still at the tempered-distribution level. -/
theorem fourier_l2ToTemperedDistribution1D_continuumH2Laplacian1D
    (ψ : continuumH2Domain1D) :
    𝓕 (l2ToTemperedDistribution1D (continuumH2Laplacian1D ψ)) =
      (-(2 * Real.pi) ^ 2 : ℂ) •
        TemperedDistribution.smulLeftCLM ℂ (fun x : ℝ => Complex.ofReal (‖x‖ ^ 2))
          (𝓕 (l2ToTemperedDistribution1D (ψ : ContinuumL2Wavefunction1D))) := by
  rw [l2ToTemperedDistribution1D_continuumH2Laplacian1D,
    TemperedDistribution.laplacian_eq_fourierMultiplierCLM,
    TemperedDistribution.fourierMultiplierCLM_apply,
    ← Complex.coe_smul (-(2 * Real.pi) ^ 2),
    FourierTransform.fourier_smul, FourierTransform.fourier_fourierInv_eq]
  push_cast
  rfl

private theorem ae_eq_mul_of_l2ToTemperedDistribution_eq_smulLeft
    (u v : ContinuumL2Wavefunction1D) (g : ℝ → ℂ) (hg : g.HasTemperateGrowth)
    (h : l2ToTemperedDistribution1D u =
      TemperedDistribution.smulLeftCLM ℂ g (l2ToTemperedDistribution1D v)) :
    (fun x => u x) =ᵐ[volume] fun x => g x * v x := by
  have huLoc : LocallyIntegrable (fun x => u x) (volume : Measure ℝ) :=
    (Lp.memLp u).locallyIntegrable (by norm_num)
  have hvLoc : LocallyIntegrable (fun x => v x) (volume : Measure ℝ) :=
    (Lp.memLp v).locallyIntegrable (by norm_num)
  have hgvLoc : LocallyIntegrable (fun x => g x * v x) (volume : Measure ℝ) := by
    rw [← locallyIntegrableOn_univ]
    exact (hvLoc.locallyIntegrableOn Set.univ).continuousOn_mul hg.1.continuous.continuousOn
      (isOpen_univ.isLocallyClosed)
  apply ae_eq_of_integral_contDiff_smul_eq huLoc hgvLoc
  intro test htest hsupp
  let testC : ℝ → ℂ := Complex.ofRealCLM ∘ test
  have htestC_support : HasCompactSupport testC := hsupp.comp_left rfl
  let testS : SchwartzMap ℝ ℂ :=
    htestC_support.toSchwartzMap (Complex.ofRealCLM.contDiff.comp htest)
  calc
    ∫ x, test x • u x = l2ToTemperedDistribution1D u testS := by
      simp [l2ToTemperedDistribution1D, testS, testC]
    _ = TemperedDistribution.smulLeftCLM ℂ g
          (l2ToTemperedDistribution1D v) testS := by rw [h]
    _ = ∫ x, test x • (g x * v x) := by
      rw [TemperedDistribution.smulLeftCLM_apply_apply]
      simp only [l2ToTemperedDistribution1D, MeasureTheory.Lp.toTemperedDistributionCLM_apply,
        MeasureTheory.Lp.toTemperedDistribution_apply]
      apply integral_congr_ae
      filter_upwards with x
      rw [SchwartzMap.smulLeftCLM_apply hg]
      simp [testS, testC, mul_assoc, mul_left_comm]

/-- On `H²`, the Fourier transform of the `L²` Laplacian representative agrees almost everywhere
with multiplication by `-(2π)² |ξ|²`. -/
theorem fourier_continuumH2Laplacian1D_ae
    (ψ : continuumH2Domain1D) :
    (fun x => (𝓕 (continuumH2Laplacian1D ψ) : ContinuumL2Wavefunction1D) x) =ᵐ[volume]
      fun x => laplacianFourierSymbol1D x *
        (𝓕 (ψ : ContinuumL2Wavefunction1D) : ContinuumL2Wavefunction1D) x := by
  apply ae_eq_mul_of_l2ToTemperedDistribution_eq_smulLeft
    (𝓕 (continuumH2Laplacian1D ψ) : ContinuumL2Wavefunction1D)
    (𝓕 (ψ : ContinuumL2Wavefunction1D) : ContinuumL2Wavefunction1D)
    laplacianFourierSymbol1D (by
      unfold laplacianFourierSymbol1D
      fun_prop)
  have hFourier (v : ContinuumL2Wavefunction1D) :
      l2ToTemperedDistribution1D (𝓕 v) = 𝓕 (l2ToTemperedDistribution1D v) := by
    simpa [l2ToTemperedDistribution1D] using
      (MeasureTheory.Lp.fourier_toTemperedDistribution_eq v).symm
  rw [hFourier (continuumH2Laplacian1D ψ),
    hFourier (ψ : ContinuumL2Wavefunction1D),
    fourier_l2ToTemperedDistribution1D_continuumH2Laplacian1D]
  change
    (((-(2 * Real.pi) ^ 2 : ℂ) •
        TemperedDistribution.smulLeftCLM ℂ
          (fun x : ℝ => Complex.ofReal (‖x‖ ^ 2)))
      (𝓕 (l2ToTemperedDistribution1D (ψ : ContinuumL2Wavefunction1D)))) =
      TemperedDistribution.smulLeftCLM ℂ laplacianFourierSymbol1D
        (𝓕 (l2ToTemperedDistribution1D (ψ : ContinuumL2Wavefunction1D)))
  rw [← TemperedDistribution.smulLeftCLM_smul (F := ℂ) (by fun_prop)
    (-(2 * Real.pi) ^ 2 : ℂ)]
  congr 2
  funext x
  simp [laplacianFourierSymbol1D]

/-- On `H¹`, the first weak derivative has Fourier symbol `2π i ξ` almost everywhere. -/
theorem fourier_continuumH1Derivative1D_ae
    (ψ : continuumSobolevDomain1D 1) :
    (fun x => (𝓕 (continuumH1Derivative1D ψ) : ContinuumL2Wavefunction1D) x) =ᵐ[volume]
      fun x => (2 * (Real.pi : ℂ) * Complex.I * (x : ℂ)) *
        (𝓕 (ψ : ContinuumL2Wavefunction1D) : ContinuumL2Wavefunction1D) x := by
  apply ae_eq_mul_of_l2ToTemperedDistribution_eq_smulLeft
    (𝓕 (continuumH1Derivative1D ψ) : ContinuumL2Wavefunction1D)
    (𝓕 (ψ : ContinuumL2Wavefunction1D) : ContinuumL2Wavefunction1D)
    (fun x : ℝ => 2 * (Real.pi : ℂ) * Complex.I * (x : ℂ)) (by fun_prop)
  have hFourier (v : ContinuumL2Wavefunction1D) :
      l2ToTemperedDistribution1D (𝓕 v) = 𝓕 (l2ToTemperedDistribution1D v) := by
    simpa [l2ToTemperedDistribution1D] using
      (MeasureTheory.Lp.fourier_toTemperedDistribution_eq v).symm
  rw [hFourier, hFourier, l2ToTemperedDistribution1D_continuumH1Derivative1D,
    TemperedDistribution.fourier_lineDerivOp_eq]
  have hinner : (fun x : ℝ => (inner ℝ x (1 : ℝ) : ℂ)) = fun x : ℝ => (x : ℂ) := by
    funext x
    simp [RCLike.inner_apply]
  rw [hinner]
  rw [← TemperedDistribution.smulLeftCLM_smul (F := ℂ)
    (g := fun x : ℝ => (x : ℂ)) (by fun_prop) (2 * (Real.pi : ℂ) * Complex.I)]
  rfl

/-- Green's identity on the real line, with no boundary term: the first entry needs only
one weak derivative, while the second lies in the Laplacian domain. -/
theorem continuumH2Laplacian1D_inner_eq_neg_inner_derivative
    (u : continuumSobolevDomain1D 1) (v : continuumH2Domain1D) :
    inner ℂ (u : ContinuumL2Wavefunction1D) (continuumH2Laplacian1D v) =
      -inner ℂ (continuumH1Derivative1D u)
        (continuumH1Derivative1D ⟨v.val, continuumH2Domain1D_le_H1 v.property⟩) := by
  let v₁ : continuumSobolevDomain1D 1 := ⟨v.val, continuumH2Domain1D_le_H1 v.property⟩
  rw [← MeasureTheory.Lp.inner_fourier_eq (u : ContinuumL2Wavefunction1D)
    (continuumH2Laplacian1D v),
    ← MeasureTheory.Lp.inner_fourier_eq (continuumH1Derivative1D u)
      (continuumH1Derivative1D v₁)]
  rw [MeasureTheory.L2.inner_def, MeasureTheory.L2.inner_def, ← integral_neg]
  apply integral_congr_ae
  filter_upwards [fourier_continuumH2Laplacian1D_ae v,
    fourier_continuumH1Derivative1D_ae u, fourier_continuumH1Derivative1D_ae v₁]
    with x hv hu hv₁
  rw [hv, hu, hv₁]
  let z : ℂ := 2 * (Real.pi : ℂ) * Complex.I * (x : ℂ)
  have hz : laplacianFourierSymbol1D x = -(star z * z) := by
    apply Complex.ext
    · simp [laplacianFourierSymbol1D, z, Complex.mul_re, Complex.mul_im,
        Real.norm_eq_abs, sq_abs, pow_two] ; ring
    · simp [laplacianFourierSymbol1D, z, Complex.mul_re, Complex.mul_im]
  change inner ℂ (_ : ℂ) (laplacianFourierSymbol1D x • (_ : ℂ)) =
    -inner ℂ (z • (_ : ℂ)) (z • (_ : ℂ))
  rw [inner_smul_right, inner_smul_left, inner_smul_right, hz]
  ring

/-- Symmetry is the two-domain specialization of Green's identity. -/
theorem continuumH2Laplacian1D_symmetric
    (ψ φ : continuumH2Domain1D) :
    inner ℂ (continuumH2Laplacian1D ψ) (φ : ContinuumL2Wavefunction1D) =
      inner ℂ (ψ : ContinuumL2Wavefunction1D) (continuumH2Laplacian1D φ) := by
  let ψ₁ : continuumSobolevDomain1D 1 := ⟨ψ.val, continuumH2Domain1D_le_H1 ψ.property⟩
  let φ₁ : continuumSobolevDomain1D 1 := ⟨φ.val, continuumH2Domain1D_le_H1 φ.property⟩
  have hψ := continuumH2Laplacian1D_inner_eq_neg_inner_derivative φ₁ ψ
  have hφ := continuumH2Laplacian1D_inner_eq_neg_inner_derivative ψ₁ φ
  change inner ℂ (φ : ContinuumL2Wavefunction1D) (continuumH2Laplacian1D ψ) =
    -inner ℂ (continuumH1Derivative1D φ₁) (continuumH1Derivative1D ψ₁) at hψ
  change inner ℂ (ψ : ContinuumL2Wavefunction1D) (continuumH2Laplacian1D φ) =
    -inner ℂ (continuumH1Derivative1D ψ₁) (continuumH1Derivative1D φ₁) at hφ
  calc
    _ = star (inner ℂ (φ : ContinuumL2Wavefunction1D) (continuumH2Laplacian1D ψ)) :=
      (inner_conj_symm _ _).symm
    _ = -inner ℂ (continuumH1Derivative1D ψ₁) (continuumH1Derivative1D φ₁) := by
      rw [hψ, map_neg, inner_conj_symm]
    _ = _ := hφ.symm

/-- The explicit `H²` Laplacian is a formal adjoint of itself. -/
theorem continuumH2LaplacianPMap1D_isFormalAdjoint :
    continuumH2LaplacianPMap1D.IsFormalAdjoint continuumH2LaplacianPMap1D := by
  intro ψ φ
  change
    inner ℂ (continuumH2Laplacian1D ψ) (φ : ContinuumL2Wavefunction1D) =
      inner ℂ (ψ : ContinuumL2Wavefunction1D) (continuumH2Laplacian1D φ)
  exact continuumH2Laplacian1D_symmetric ψ φ

end
end Continuum
end SingleParticle
end QuantumMechanics
