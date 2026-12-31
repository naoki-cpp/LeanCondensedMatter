import LeanCondensedMatter.Math.OperatorTheory.Unbounded.Adjoint
import LeanCondensedMatter.QuantumMechanics.SingleParticle.Continuum.Hamiltonian.Closed1D
import LeanCondensedMatter.QuantumMechanics.SingleParticle.Continuum.Hamiltonian.LaplacianSymmetry1D
import Mathlib.Analysis.Distribution.SchwartzSpace.Deriv
import Mathlib.Analysis.RCLike.Lemmas

set_option linter.style.header false

/-!
# Self-adjointness of the one-dimensional free Laplacian

Self-adjointness follows from the generic partial-operator criterion and reverse adjoint-domain inclusion.
For a vector in the adjoint domain of the `H²` Laplacian, the adjoint relation is tested against
complex-conjugated Schwartz functions. This identifies the adjoint value as the distributional
Laplacian of the original vector. Maximal-domain regularity then forces the vector back into `H²`.
-/

namespace QuantumMechanics
namespace SingleParticle
namespace Continuum

noncomputable section

open MeasureTheory
open scoped ENNReal MeasureTheory InnerProductSpace SchwartzMap Laplacian LineDeriv

/-- Complex conjugation preserves the Schwartz class. -/
private noncomputable def schwartzConj1D (f : SchwartzMap ℝ ℂ) : SchwartzMap ℝ ℂ :=
  f.postcompCLM
    ((RCLike.conjCLE (K := ℂ)).toContinuousLinearMap : ℂ →L[ℝ] ℂ)

private theorem schwartzConj1D_apply (f : SchwartzMap ℝ ℂ) (x : ℝ) :
    schwartzConj1D f x = star (f x) :=
  rfl

private theorem laplacian_schwartzConj1D (f : SchwartzMap ℝ ℂ) :
    Δ (schwartzConj1D f) = schwartzConj1D (Δ f) := by
  ext x
  simp only [SchwartzMap.laplacian_apply, schwartzConj1D_apply]
  change Δ ((RCLike.conjCLE (K := ℂ)) ∘ (f : ℝ → ℂ)) x =
    (RCLike.conjCLE (K := ℂ)) (Δ (f : ℝ → ℂ) x)
  exact congrFun
    (InnerProductSpace.laplacian_CLE_comp_left
      (l := RCLike.conjCLE (K := ℂ)) (f := (f : ℝ → ℂ))) x

/-- On a Schwartz core vector, the explicit `H²` Laplacian is represented by the classical
Schwartz Laplacian. -/
theorem continuumH2Laplacian1D_schwartz_toLp (f : SchwartzMap ℝ ℂ) :
    continuumH2LaplacianPMap1D
        ⟨f.toLp 2 (volume : Measure ℝ), schwartz_toLp_mem_continuumSobolevDomain1D 2 f⟩ =
      (Δ f).toLp 2 (volume : Measure ℝ) := by
  apply l2ToTemperedDistribution1D_injective
  rw [l2ToTemperedDistribution1D_continuumH2Laplacian1D]
  simp [l2ToTemperedDistribution1D]

private theorem l2ToTemperedDistribution1D_apply_eq_inner_schwartzConj1D
    (v : ContinuumL2Wavefunction1D) (f : SchwartzMap ℝ ℂ) :
    l2ToTemperedDistribution1D v f =
      inner ℂ ((schwartzConj1D f).toLp 2 (volume : Measure ℝ)) v := by
  let g := (schwartzConj1D f).toLp 2 (volume : Measure ℝ)
  have heq : (fun x => f x * v x) =ᵐ[volume] (fun x => inner ℂ (g x) (v x)) := by
    filter_upwards [(schwartzConj1D f).coeFn_toLp 2 (volume : Measure ℝ)] with x hx
    simp only [g, hx, schwartzConj1D_apply, RCLike.inner_apply, starRingEnd_apply, star_star,
      mul_comm]
  have hi := MeasureTheory.L2.integrable_inner (𝕜 := ℂ) g v
  have _hm : Integrable (fun x => f x * v x) volume := hi.congr heq.symm
  simp only [l2ToTemperedDistribution1D,
    MeasureTheory.Lp.toTemperedDistributionCLM_apply,
    MeasureTheory.Lp.toTemperedDistribution_apply, smul_eq_mul]
  rw [MeasureTheory.L2.inner_def]
  exact integral_congr_ae heq

/-- Every vector in the adjoint domain of the free `H²` Laplacian already belongs to `H²`. -/
theorem continuumH2LaplacianPMap1D_adjoint_domain_le :
    continuumH2LaplacianPMap1D.adjoint.domain ≤ continuumH2Domain1D := by
  intro u hu
  let uAdj : continuumH2LaplacianPMap1D.adjoint.domain := ⟨u, hu⟩
  let w : ContinuumL2Wavefunction1D := continuumH2LaplacianPMap1D.adjoint uAdj
  refine (mem_continuumH2Domain1D_iff_exists_laplacian u).mpr ⟨w, ?_⟩
  ext1 g
  rw [TemperedDistribution.laplacian_apply_apply,
    l2ToTemperedDistribution1D_apply_eq_inner_schwartzConj1D,
    l2ToTemperedDistribution1D_apply_eq_inner_schwartzConj1D,
    ← laplacian_schwartzConj1D]
  let f := schwartzConj1D g
  let gCore : continuumH2LaplacianPMap1D.domain :=
    ⟨f.toLp 2 (volume : Measure ℝ), schwartz_toLp_mem_continuumSobolevDomain1D 2 f⟩
  have hvalue : continuumH2LaplacianPMap1D gCore = (Δ f).toLp 2 (volume : Measure ℝ) :=
    continuumH2Laplacian1D_schwartz_toLp f
  rw [← hvalue]
  exact ((LinearPMap.adjoint_isFormalAdjoint (T := continuumH2LaplacianPMap1D)
    (continuumSobolevDomain1D_dense 2)).symm gCore uAdj).symm

/-- The free distributional Laplacian on `H²(ℝ)` is self-adjoint on physical `L²(ℝ, ℂ)`. -/
theorem continuumH2LaplacianPMap1D_isSelfAdjoint :
    IsSelfAdjoint continuumH2LaplacianPMap1D := by
  apply (LinearPMap.isSelfAdjoint_iff_adjoint_domain_le_of_isFormalAdjoint
    (A := continuumH2LaplacianPMap1D)
    (continuumSobolevDomain1D_dense 2) continuumH2LaplacianPMap1D_isFormalAdjoint).mpr
  simpa only [continuumH2LaplacianPMap1D_domain] using
    continuumH2LaplacianPMap1D_adjoint_domain_le

end
end Continuum
end SingleParticle
end QuantumMechanics
