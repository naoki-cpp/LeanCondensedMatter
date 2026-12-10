import LeanCondensedMatter.Math.OperatorTheory.Unbounded.Adjoint
import LeanCondensedMatter.QuantumMechanics.SingleParticle.Continuum.Hamiltonian.Closed1D
import LeanCondensedMatter.QuantumMechanics.SingleParticle.Continuum.Hamiltonian.DenseDomain1D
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
    continuumH2Laplacian1D
        ⟨f.toLp 2 (volume : Measure ℝ), schwartz_toLp_mem_continuumH2Domain1D f⟩ =
      (Δ f).toLp 2 (volume : Measure ℝ) := by
  apply l2ToTemperedDistribution1D_injective
  rw [l2ToTemperedDistribution1D_continuumH2Laplacian1D]
  simp [l2ToTemperedDistribution1D]

private theorem integral_mul_eq_inner_schwartzConj1D
    (f : SchwartzMap ℝ ℂ) (v : ContinuumL2Wavefunction1D) :
    (∫ x, f x * v x) =
      inner ℂ ((schwartzConj1D f).toLp 2 (volume : Measure ℝ)) v := by
  rw [MeasureTheory.L2.inner_def]
  apply integral_congr_ae
  filter_upwards [(schwartzConj1D f).coeFn_toLp 2 (volume : Measure ℝ)] with x hx
  rw [hx]
  simp [schwartzConj1D_apply, RCLike.inner_apply, mul_comm]

private theorem l2ToTemperedDistribution1D_apply_eq_inner_schwartzConj1D
    (v : ContinuumL2Wavefunction1D) (f : SchwartzMap ℝ ℂ) :
    l2ToTemperedDistribution1D v f =
      inner ℂ ((schwartzConj1D f).toLp 2 (volume : Measure ℝ)) v := by
  simp only [l2ToTemperedDistribution1D,
    MeasureTheory.Lp.toTemperedDistributionCLM_apply,
    MeasureTheory.Lp.toTemperedDistribution_apply, smul_eq_mul]
  exact integral_mul_eq_inner_schwartzConj1D f v

private theorem distributionalLaplacian_eq_of_schwartz_inner
    (u w : ContinuumL2Wavefunction1D)
    (hcore : ∀ g : SchwartzMap ℝ ℂ,
      inner ℂ ((schwartzConj1D g).toLp 2 (volume : Measure ℝ)) w =
        inner ℂ ((Δ (schwartzConj1D g)).toLp 2 (volume : Measure ℝ)) u) :
    l2ToTemperedDistribution1D w = Δ (l2ToTemperedDistribution1D u) := by
  ext1 g
  rw [TemperedDistribution.laplacian_apply_apply,
    l2ToTemperedDistribution1D_apply_eq_inner_schwartzConj1D,
    l2ToTemperedDistribution1D_apply_eq_inner_schwartzConj1D,
    ← laplacian_schwartzConj1D]
  exact hcore g

/-- Evaluate the adjoint pairing when the value of the original operator is known. -/
private theorem inner_adjoint_eq_of_apply_eq {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (A : H →ₗ.[ℂ] H) (hdense : Dense (A.domain : Set H))
    (u : A.adjoint.domain) (v : A.domain) {w : H} (hw : A v = w) :
    inner ℂ (v : H) (A.adjoint u) = inner ℂ w (u : H) := by
  rw [← hw]
  exact ((LinearPMap.adjoint_isFormalAdjoint (T := A) hdense).symm v u).symm

private theorem adjoint_inner_schwartz
    (u : continuumH2LaplacianPMap1D.adjoint.domain) (g : SchwartzMap ℝ ℂ) :
    inner ℂ ((schwartzConj1D g).toLp 2 (volume : Measure ℝ))
        (continuumH2LaplacianPMap1D.adjoint u) =
      inner ℂ ((Δ (schwartzConj1D g)).toLp 2 (volume : Measure ℝ))
        (u : ContinuumL2Wavefunction1D) := by
  let f := schwartzConj1D g
  let gCore : continuumH2LaplacianPMap1D.domain :=
    ⟨f.toLp 2 (volume : Measure ℝ), schwartz_toLp_mem_continuumH2Domain1D f⟩
  have hvalue : continuumH2LaplacianPMap1D gCore = (Δ f).toLp 2 (volume : Measure ℝ) := by
    change continuumH2Laplacian1D ⟨f.toLp 2 (volume : Measure ℝ),
      schwartz_toLp_mem_continuumH2Domain1D f⟩ = _
    exact continuumH2Laplacian1D_schwartz_toLp f
  exact inner_adjoint_eq_of_apply_eq (H := ContinuumL2Wavefunction1D)
    continuumH2LaplacianPMap1D continuumH2Domain1D_dense u gCore hvalue

/-- Every vector in the adjoint domain of the free `H²` Laplacian already belongs to `H²`. -/
theorem continuumH2LaplacianPMap1D_adjoint_domain_le :
    continuumH2LaplacianPMap1D.adjoint.domain ≤ continuumH2Domain1D := by
  intro u hu
  let uAdj : continuumH2LaplacianPMap1D.adjoint.domain := ⟨u, hu⟩
  let w : ContinuumL2Wavefunction1D := continuumH2LaplacianPMap1D.adjoint uAdj
  have hcore (g : SchwartzMap ℝ ℂ) :
      inner ℂ ((schwartzConj1D g).toLp 2 (volume : Measure ℝ)) w =
        inner ℂ ((Δ (schwartzConj1D g)).toLp 2 (volume : Measure ℝ)) u :=
    adjoint_inner_schwartz uAdj g
  apply continuumMaximalLaplacianDomain1D_le_continuumH2Domain1D
  exact (mem_continuumMaximalLaplacianDomain1D_iff u).mpr
    ⟨w, distributionalLaplacian_eq_of_schwartz_inner u w hcore⟩

/-- The free distributional Laplacian on `H²(ℝ)` is self-adjoint on physical `L²(ℝ, ℂ)`. -/
theorem continuumH2LaplacianPMap1D_isSelfAdjoint :
    IsSelfAdjoint continuumH2LaplacianPMap1D := by
  apply (LinearPMap.isSelfAdjoint_iff_adjoint_domain_le_of_isFormalAdjoint
    (A := continuumH2LaplacianPMap1D)
    continuumH2Domain1D_dense continuumH2LaplacianPMap1D_isFormalAdjoint).mpr
  simpa only [continuumH2LaplacianPMap1D_domain] using
    continuumH2LaplacianPMap1D_adjoint_domain_le

end
end Continuum
end SingleParticle
end QuantumMechanics
