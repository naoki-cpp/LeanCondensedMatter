import LeanCondensedMatter.QuantumMechanics.SingleParticle.Continuum.Hamiltonian.Closed1D
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.Analysis.Fourier.LpSpace
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.NormNum
import Mathlib.Analysis.InnerProductSpace.LinearPMap

set_option linter.style.header false

/-!
# Green identity and symmetry of the one-dimensional Sobolev Laplacian

The first weak derivative has Fourier symbol `2π i ξ` and is skew-symmetric by Plancherel.
The existing distributional identification of the Laplacian with the iterated weak derivative
then yields Green's identity on `H¹ × H²` and Laplacian symmetry, without a second Fourier
symbol proof.
-/

namespace QuantumMechanics
namespace SingleParticle
namespace Continuum

noncomputable section

open MeasureTheory FourierTransform
open scoped ENNReal MeasureTheory InnerProductSpace SchwartzMap Laplacian LineDeriv Real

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
  have _htu := huLoc.integrable_smul_left_of_hasCompactSupport htest.continuous hsupp
  have _htv := hgvLoc.integrable_smul_left_of_hasCompactSupport htest.continuous hsupp
  let testC : ℝ → ℂ := Complex.ofRealCLM ∘ test
  have htestC_support : HasCompactSupport testC := hsupp.comp_left rfl
  let testS : SchwartzMap ℝ ℂ :=
    htestC_support.toSchwartzMap (Complex.ofRealCLM.contDiff.comp htest)
  have _hu : Integrable (fun x => testS x • u x) := (testS.memLp 2).integrable_mul (Lp.memLp u)
  have _hv : Integrable (fun x => (SchwartzMap.smulLeftCLM ℂ g testS) x • v x) :=
    ((SchwartzMap.smulLeftCLM ℂ g testS).memLp 2).integrable_mul (Lp.memLp v)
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
  change (((2 * (Real.pi : ℂ) * Complex.I) •
    TemperedDistribution.smulLeftCLM ℂ (fun x : ℝ => (x : ℂ)))
    (𝓕 (l2ToTemperedDistribution1D ψ.val))) = _
  rw [← TemperedDistribution.smulLeftCLM_smul (F := ℂ)
    (g := fun x : ℝ => (x : ℂ)) (by fun_prop) (2 * (Real.pi : ℂ) * Complex.I)]
  rfl

/-- The first weak derivative is skew-symmetric on the first Sobolev domain. -/
theorem continuumH1Derivative1D_inner_eq_neg_inner
    (u v : continuumSobolevDomain1D 1) :
    inner ℂ u.val (continuumH1Derivative1D v) =
      -inner ℂ (continuumH1Derivative1D u) v.val := by
  rw [← MeasureTheory.Lp.inner_fourier_eq u.val (continuumH1Derivative1D v),
    ← MeasureTheory.Lp.inner_fourier_eq (continuumH1Derivative1D u) v.val]
  rw [MeasureTheory.L2.inner_def, MeasureTheory.L2.inner_def, ← integral_neg]
  apply integral_congr_ae
  filter_upwards [fourier_continuumH1Derivative1D_ae u,
    fourier_continuumH1Derivative1D_ae v] with x hu hv
  rw [hu, hv]
  let z : ℂ := 2 * (Real.pi : ℂ) * Complex.I * (x : ℂ)
  have hz : star z = -z := by
    apply Complex.ext
    · simp [z, Complex.mul_re, Complex.mul_im]
    · simp [z, Complex.mul_re, Complex.mul_im]
  change inner ℂ (_ : ℂ) (z • (_ : ℂ)) =
    -inner ℂ (z • (_ : ℂ)) (_ : ℂ)
  rw [inner_smul_right, inner_smul_left]
  change z * _ = -(star z * _)
  rw [hz, neg_mul, neg_neg]

/-- Green's identity follows from skew symmetry and the iterated derivative representation
of the Laplacian. The test state needs only one weak derivative. -/
theorem continuumH2Laplacian1D_inner_eq_neg_inner_derivative
    (u : continuumSobolevDomain1D 1) (v : continuumH2Domain1D) :
    inner ℂ (u : ContinuumL2Wavefunction1D) (continuumH2LaplacianPMap1D v) =
      -inner ℂ (continuumH1Derivative1D u)
        (continuumH1Derivative1D ⟨v.val, continuumH2Domain1D_le_H1 v.property⟩) := by
  let w : continuumSobolevDomain1D 1 :=
    ⟨continuumH1Derivative1D ⟨v.val, continuumH2Domain1D_le_H1 v.property⟩,
      continuumH1Derivative1D_mem_H1_of_H2 v⟩
  rw [continuumH2LaplacianPMap1D_apply v w rfl]
  exact continuumH1Derivative1D_inner_eq_neg_inner u w

/-- Symmetry is the two-domain specialization of Green's identity. -/
theorem continuumH2Laplacian1D_symmetric
    (ψ φ : continuumH2Domain1D) :
    inner ℂ (continuumH2LaplacianPMap1D ψ) (φ : ContinuumL2Wavefunction1D) =
      inner ℂ (ψ : ContinuumL2Wavefunction1D) (continuumH2LaplacianPMap1D φ) := by
  let ψ₁ : continuumSobolevDomain1D 1 := ⟨ψ.val, continuumH2Domain1D_le_H1 ψ.property⟩
  let φ₁ : continuumSobolevDomain1D 1 := ⟨φ.val, continuumH2Domain1D_le_H1 φ.property⟩
  have hψ := continuumH2Laplacian1D_inner_eq_neg_inner_derivative φ₁ ψ
  have hφ := continuumH2Laplacian1D_inner_eq_neg_inner_derivative ψ₁ φ
  change inner ℂ (φ : ContinuumL2Wavefunction1D) (continuumH2LaplacianPMap1D ψ) =
    -inner ℂ (continuumH1Derivative1D φ₁) (continuumH1Derivative1D ψ₁) at hψ
  change inner ℂ (ψ : ContinuumL2Wavefunction1D) (continuumH2LaplacianPMap1D φ) =
    -inner ℂ (continuumH1Derivative1D ψ₁) (continuumH1Derivative1D φ₁) at hφ
  calc
    _ = star (inner ℂ (φ : ContinuumL2Wavefunction1D) (continuumH2LaplacianPMap1D ψ)) :=
      (inner_conj_symm _ _).symm
    _ = -inner ℂ (continuumH1Derivative1D ψ₁) (continuumH1Derivative1D φ₁) := by
      rw [hψ, star_neg]
      exact congrArg Neg.neg (inner_conj_symm _ _)
    _ = _ := hφ.symm

/-- The explicit `H²` Laplacian is a formal adjoint of itself. -/
theorem continuumH2LaplacianPMap1D_isFormalAdjoint :
    continuumH2LaplacianPMap1D.IsFormalAdjoint continuumH2LaplacianPMap1D := by
  intro ψ φ
  change
    inner ℂ (continuumH2LaplacianPMap1D ψ) (φ : ContinuumL2Wavefunction1D) =
      inner ℂ (ψ : ContinuumL2Wavefunction1D) (continuumH2LaplacianPMap1D φ)
  exact continuumH2Laplacian1D_symmetric ψ φ

end
end Continuum
end SingleParticle
end QuantumMechanics
