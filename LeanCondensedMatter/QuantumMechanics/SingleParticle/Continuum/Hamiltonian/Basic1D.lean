import LeanCondensedMatter.QuantumMechanics.SingleParticle.Continuum.L2.Multiplication1D
import Mathlib.Analysis.Distribution.Sobolev
import Mathlib.LinearAlgebra.LinearPMap
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FunProp

set_option linter.style.header false

/-!
# Domain-carrying one-dimensional Schrödinger Hamiltonian

Square-integrable wavefunctions are embedded as tempered distributions, and the kinetic domain is
the Bessel-potential Sobolev space `H²`: an `L²` wavefunction belongs to the domain exactly when
its associated tempered distribution has Sobolev regularity two. For the free Hamiltonian see
[Teschl, §7.2, Eq. (7.23)](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe.pdf#page=179).
The domain-density result here concerns the ambient `L²` norm, not the graph norm in Lemma 7.9.

On this domain, the distributional Laplacian has Sobolev order zero and therefore a unique `L²`
representative. Combining the kinetic term with bounded multiplication operators gives the partial
linear Schrödinger operator

`H ψ = -κ Δ ψ + V ψ`

for an essentially bounded potential `V`. The real-potential specialization uses the real
`L∞` multiplication embedding.

This module defines the operator and its domain; closedness, symmetry, self-adjointness, generated
unitary evolution, and pointwise twice-differentiable representatives require additional hypotheses
and are treated separately.
-/

namespace QuantumMechanics
namespace SingleParticle
namespace Continuum

noncomputable section

open MeasureTheory
open scoped ENNReal MeasureTheory SchwartzMap Laplacian LineDeriv

/-- The canonical embedding of `L²(ℝ, ℂ)` wavefunctions into complex-valued tempered
distributions. -/
noncomputable def l2ToTemperedDistribution1D :
    ContinuumL2Wavefunction1D →L[ℂ] 𝓢'(ℝ, ℂ) :=
  MeasureTheory.Lp.toTemperedDistributionCLM ℂ (volume : Measure ℝ) 2

/-- The canonical `L²(ℝ, ℂ) → 𝓢'(ℝ, ℂ)` embedding is injective. -/
theorem l2ToTemperedDistribution1D_injective :
    Function.Injective l2ToTemperedDistribution1D := by
  change Function.Injective
    (MeasureTheory.Lp.toTemperedDistributionCLM ℂ (volume : Measure ℝ) 2)
  apply LinearMap.ker_eq_bot.mp
  exact MeasureTheory.Lp.ker_toTemperedDistributionCLM_eq_bot

/-- Sobolev regularity of an `L²` wavefunction, as a submodule at arbitrary order. -/
noncomputable def continuumSobolevDomain1D (s : ℝ) :
    Submodule ℂ ContinuumL2Wavefunction1D where
  carrier := {ψ |
    TemperedDistribution.MemSobolev s 2 (l2ToTemperedDistribution1D ψ)}
  zero_mem' := by
    change TemperedDistribution.MemSobolev s 2 (l2ToTemperedDistribution1D 0)
    rw [map_zero]
    exact TemperedDistribution.memSobolev_fun_zero ℝ ℂ s 2
  add_mem' := by
    intro ψ φ hψ hφ
    change TemperedDistribution.MemSobolev s 2
      (l2ToTemperedDistribution1D (ψ + φ))
    rw [map_add]
    exact TemperedDistribution.MemSobolev.add hψ hφ
  smul_mem' := by
    intro c ψ hψ
    change TemperedDistribution.MemSobolev s 2
      (l2ToTemperedDistribution1D (c • ψ))
    rw [map_smul]
    exact TemperedDistribution.MemSobolev.smul c hψ

/-- Every Schwartz wavefunction belongs to the physical Sobolev domain at any real order. -/
theorem schwartz_toLp_mem_continuumSobolevDomain1D (s : ℝ) (f : 𝓢(ℝ, ℂ)) :
    f.toLp 2 (volume : Measure ℝ) ∈ continuumSobolevDomain1D s := by
  change TemperedDistribution.MemSobolev s 2 (l2ToTemperedDistribution1D _)
  simpa [l2ToTemperedDistribution1D] using (f.memSobolev (s := s) (p := 2))

/-- The physical Sobolev domain of every real order is dense in the ambient `L²` norm.
This does not assert density in an operator graph norm. -/
theorem continuumSobolevDomain1D_dense (s : ℝ) :
    Dense (continuumSobolevDomain1D s : Set ContinuumL2Wavefunction1D) := by
  apply Dense.mono ?_ (SchwartzMap.denseRange_toLpCLM (E := ℝ) (F := ℂ) (p := 2)
    (μ := (volume : Measure ℝ)) (by simp))
  rintro _ ⟨f, rfl⟩
  exact schwartz_toLp_mem_continuumSobolevDomain1D s f

/-- The natural kinetic domain is the Sobolev submodule of order two. -/
noncomputable def continuumH2Domain1D : Submodule ℂ ContinuumL2Wavefunction1D :=
  continuumSobolevDomain1D 2

@[simp]
theorem mem_continuumH2Domain1D_iff (ψ : ContinuumL2Wavefunction1D) :
    ψ ∈ continuumH2Domain1D ↔
      TemperedDistribution.MemSobolev (2 : ℝ) 2 (l2ToTemperedDistribution1D ψ) :=
  Iff.rfl

/-- Two weak derivatives imply one weak derivative. -/
theorem continuumH2Domain1D_le_H1 :
    continuumH2Domain1D ≤ continuumSobolevDomain1D 1 := by
  intro ψ hψ
  exact TemperedDistribution.MemSobolev.mono (by norm_num : (1 : ℝ) ≤ 2)
    ((mem_continuumH2Domain1D_iff ψ).mp hψ)

private theorem continuumH1Derivative_memSobolev_zero
    (ψ : continuumSobolevDomain1D 1) :
    TemperedDistribution.MemSobolev 0 2
      (∂_{(1 : ℝ)} (l2ToTemperedDistribution1D (ψ : ContinuumL2Wavefunction1D))) := by
  have hψ : TemperedDistribution.MemSobolev 1 2
      (l2ToTemperedDistribution1D (ψ : ContinuumL2Wavefunction1D)) := ψ.property
  simpa using hψ.lineDerivOp (m := (1 : ℝ))

-- Keep the construction of the linear action behind a semireducible definition.
private noncomputable def continuumH1DerivativeAction1D :
    continuumSobolevDomain1D 1 →ₗ[ℂ] ContinuumL2Wavefunction1D :=
  (LinearEquiv.ofInjective l2ToTemperedDistribution1D.toLinearMap
    l2ToTemperedDistribution1D_injective).symm.toLinearMap.comp
    (((LineDeriv.lineDerivOpCLM ℂ 𝓢'(ℝ, ℂ) (1 : ℝ)).toLinearMap.comp
      (l2ToTemperedDistribution1D.toLinearMap.comp (continuumSobolevDomain1D 1).subtype)).codRestrict
        l2ToTemperedDistribution1D.toLinearMap.range (by
          intro ψ
          obtain ⟨φ, hφ⟩ := TemperedDistribution.memSobolev_zero_iff.mp
            (continuumH1Derivative_memSobolev_zero ψ)
          apply LinearMap.mem_range.mpr
          refine ⟨φ, ?_⟩
          change l2ToTemperedDistribution1D φ =
            ∂_{(1 : ℝ)} (l2ToTemperedDistribution1D (ψ : ContinuumL2Wavefunction1D))
          simpa [l2ToTemperedDistribution1D] using hφ.symm))

/-- The first distributional derivative on the Sobolev domain of order one, with its unique
`L²` representative. The derivative along the unit real direction is the spatial derivative. -/
noncomputable abbrev continuumH1Derivative1D :
    ContinuumL2Wavefunction1D →ₗ.[ℂ] ContinuumL2Wavefunction1D where
  domain := continuumSobolevDomain1D 1
  toFun := continuumH1DerivativeAction1D

/-- The derivative represents the distributional derivative, not a selected classical derivative. -/
theorem l2ToTemperedDistribution1D_continuumH1Derivative1D
    (ψ : continuumSobolevDomain1D 1) :
    l2ToTemperedDistribution1D (continuumH1Derivative1D ψ) =
      ∂_{(1 : ℝ)} (l2ToTemperedDistribution1D (ψ : ContinuumL2Wavefunction1D)) := by
  change l2ToTemperedDistribution1D.toLinearMap
    ((LinearEquiv.ofInjective l2ToTemperedDistribution1D.toLinearMap
      l2ToTemperedDistribution1D_injective).symm
      ((((LineDeriv.lineDerivOpCLM ℂ 𝓢'(ℝ, ℂ) (1 : ℝ)).toLinearMap.comp
        (l2ToTemperedDistribution1D.toLinearMap.comp (continuumSobolevDomain1D 1).subtype)).codRestrict
          l2ToTemperedDistribution1D.toLinearMap.range _) ψ)) = _
  rw [LinearEquiv.ofInjective_symm_apply]
  rfl

/-- The spatial product rule for distributions and smooth multipliers, proved by duality
against Schwartz tests. The two growth hypotheses ensure that both multipliers act on
tempered distributions; no classical differentiability of the distribution is required. -/
theorem lineDeriv_smulLeftCLM_one
    (T : 𝓢'(ℝ, ℂ)) (f : ℝ → ℂ)
    (hf : f.HasTemperateGrowth) (hf' : (deriv f).HasTemperateGrowth) :
    ∂_{(1 : ℝ)} (TemperedDistribution.smulLeftCLM ℂ f T) =
      TemperedDistribution.smulLeftCLM ℂ (deriv f) T +
        TemperedDistribution.smulLeftCLM ℂ f (∂_{(1 : ℝ)} T) := by
  ext1 g
  change T (SchwartzMap.smulLeftCLM ℂ f (- ∂_{(1 : ℝ)} g)) =
    T (SchwartzMap.smulLeftCLM ℂ (deriv f) g) +
      T (- ∂_{(1 : ℝ)} (SchwartzMap.smulLeftCLM ℂ f g))
  rw [← map_add]
  apply congrArg T
  ext x
  have hd (u : SchwartzMap ℝ ℂ) :
      (∂_{(1 : ℝ)} u : SchwartzMap ℝ ℂ) x = deriv u x := by
    rw [SchwartzMap.lineDerivOp_apply_eq_fderiv, fderiv_apply_one_eq_deriv]
  have hp : HasDerivAt (fun y : ℝ => f y * g y)
      (deriv f x * g x + f x * deriv g x) x :=
    (hf.1.differentiable (by simp) x).hasDerivAt.mul (SchwartzMap.hasDerivAt g x)
  have hmul : (SchwartzMap.smulLeftCLM ℂ f g : ℝ → ℂ) =
      fun y => f y * g y := by
    funext y
    simpa only [smul_eq_mul] using SchwartzMap.smulLeftCLM_apply_apply hf g y
  have hderiv : deriv (SchwartzMap.smulLeftCLM ℂ f g : ℝ → ℂ) x =
      deriv f x * g x + f x * deriv g x := by
    rw [hmul]
    exact hp.deriv
  simp [SchwartzMap.smulLeftCLM_apply_apply hf,
    SchwartzMap.smulLeftCLM_apply_apply hf', hd, hderiv, smul_eq_mul]

/-- The bounded multiplier on physical `L²` agrees with distributional multiplication
when the multiplier is also smooth with temperate growth. -/
theorem l2ToTemperedDistribution1D_multiplication
    (f : ℝ → ℂ) (hf : f.HasTemperateGrowth)
    (hfLp : MemLp f ∞ (volume : Measure ℝ)) (ψ : ContinuumL2Wavefunction1D) :
    l2ToTemperedDistribution1D (l2MultiplicationOperator1D (hfLp.toLp f) ψ) =
      TemperedDistribution.smulLeftCLM ℂ f (l2ToTemperedDistribution1D ψ) := by
  change (↑((hfLp.toLp f) • ψ : ContinuumL2Wavefunction1D) : 𝓢'(ℝ, ℂ)) =
    TemperedDistribution.smulLeftCLM ℂ f (ψ : 𝓢'(ℝ, ℂ))
  exact MeasureTheory.Lp.toTemperedDistribution_smul_eq hf hfLp ψ

/-- The first weak derivative of an `H²` wavefunction itself belongs to `H¹`. -/
theorem continuumH1Derivative1D_mem_H1_of_H2
    (ψ : continuumH2Domain1D) :
    continuumH1Derivative1D ⟨ψ.val, continuumH2Domain1D_le_H1 ψ.property⟩ ∈
      continuumSobolevDomain1D 1 := by
  change TemperedDistribution.MemSobolev 1 2
    (l2ToTemperedDistribution1D
      (continuumH1Derivative1D ⟨ψ.val, continuumH2Domain1D_le_H1 ψ.property⟩))
  rw [l2ToTemperedDistribution1D_continuumH1Derivative1D]
  have hψ := (mem_continuumH2Domain1D_iff ψ.val).mp ψ.property
  have h := hψ.lineDerivOp (m := (1 : ℝ))
  rw [show (2 : ℝ) - 1 = 1 by norm_num] at h
  exact h

/-- In one real dimension the distributional Laplacian is the iterated unit-direction
derivative. Both sides have the same Fourier multiplier. -/
theorem distribution_laplacian_eq_lineDeriv_one_twice
    (T : 𝓢'(ℝ, ℂ)) :
    Δ T = ∂_{(1 : ℝ)} (∂_{(1 : ℝ)} T) := by
  rw [TemperedDistribution.laplacian_eq_fourierMultiplierCLM,
    TemperedDistribution.lineDeriv_eq_fourierMultiplierCLM,
    TemperedDistribution.lineDeriv_eq_fourierMultiplierCLM,
    map_smul, smul_smul,
    TemperedDistribution.fourierMultiplierCLM_fourierMultiplierCLM_apply (by fun_prop) (by fun_prop)]
  have hsymbol : (fun x : ℝ => (inner ℝ x (1 : ℝ) : ℂ)) *
      (fun x : ℝ => (inner ℝ x (1 : ℝ) : ℂ)) =
      fun x : ℝ => Complex.ofReal (‖x‖ ^ 2) := by
    funext x
    simp [RCLike.inner_apply, Real.norm_eq_abs, pow_two]
  rw [hsymbol]
  have hc : (2 * (Real.pi : ℂ) * Complex.I) *
      (2 * (Real.pi : ℂ) * Complex.I) = ((-((2 * Real.pi) ^ 2) : ℝ) : ℂ) := by
    push_cast
    calc
      _ = (2 * (Real.pi : ℂ)) ^ 2 * (Complex.I * Complex.I) := by ring
      _ = _ := by rw [Complex.I_mul_I]; ring
  rw [← Complex.coe_smul (-((2 * Real.pi) ^ 2)), hc]

/-- The Laplacian is the iterated weak derivative on the explicit `H²` domain.
The regularity layer proves that this domain is exactly the natural product domain.
The reducible structure exposes the domain without unfolding the derivative construction. -/
noncomputable abbrev continuumH2LaplacianPMap1D :
    ContinuumL2Wavefunction1D →ₗ.[ℂ] ContinuumL2Wavefunction1D where
  domain := continuumH2Domain1D
  toFun := continuumH1DerivativeAction1D.comp
    ((continuumH1DerivativeAction1D.comp
      (Submodule.inclusion continuumH2Domain1D_le_H1)).codRestrict
        (continuumSobolevDomain1D 1) continuumH1Derivative1D_mem_H1_of_H2)

@[simp]
theorem continuumH2LaplacianPMap1D_domain :
    continuumH2LaplacianPMap1D.domain = continuumH2Domain1D :=
  rfl

/-- The Laplacian acts by two successive first weak derivatives on its `H²` domain. -/
theorem continuumH2LaplacianPMap1D_apply (ψ : continuumH2Domain1D)
    (χ : continuumSobolevDomain1D 1)
    (hχ : χ.val = continuumH1Derivative1D ⟨ψ.val, continuumH2Domain1D_le_H1 ψ.property⟩) :
    continuumH2LaplacianPMap1D ψ = continuumH1Derivative1D χ := by
  let d : continuumSobolevDomain1D 1 →ₗ[ℂ] ContinuumL2Wavefunction1D :=
    continuumH1DerivativeAction1D
  let i : continuumH2Domain1D →ₗ[ℂ] continuumSobolevDomain1D 1 :=
    Submodule.inclusion continuumH2Domain1D_le_H1
  let r : continuumH2Domain1D →ₗ[ℂ] continuumSobolevDomain1D 1 :=
    (d ∘ₗ i).codRestrict (continuumSobolevDomain1D 1)
      continuumH1Derivative1D_mem_H1_of_H2
  have hr : r ψ = χ := by
    apply Subtype.ext
    calc
      (r ψ : ContinuumL2Wavefunction1D) = (d ∘ₗ i) ψ :=
        LinearMap.codRestrict_apply _ (d ∘ₗ i)
          (h := continuumH1Derivative1D_mem_H1_of_H2) ψ
      _ = d (i ψ) := LinearMap.comp_apply d i ψ
      _ = continuumH1Derivative1D ⟨ψ.val, continuumH2Domain1D_le_H1 ψ.property⟩ :=
        congrArg (fun x : continuumSobolevDomain1D 1 => d x)
          (Submodule.inclusion_apply continuumH2Domain1D_le_H1 ψ)
      _ = χ.val := hχ.symm
  calc
    continuumH2LaplacianPMap1D ψ = (d ∘ₗ r) ψ :=
      LinearPMap.mk_apply continuumH2Domain1D (d ∘ₗ r) ψ
    _ = d (r ψ) := LinearMap.comp_apply d r ψ
    _ = continuumH1Derivative1D χ :=
      congrArg (fun x : continuumSobolevDomain1D 1 => d x) hr

/-- The iterated weak derivative represents the distributional Laplacian. -/
theorem l2ToTemperedDistribution1D_continuumH2Laplacian1D
    (ψ : continuumH2Domain1D) :
    l2ToTemperedDistribution1D (continuumH2LaplacianPMap1D ψ) =
      Δ (l2ToTemperedDistribution1D (ψ : ContinuumL2Wavefunction1D)) := by
  let u : continuumSobolevDomain1D 1 := ⟨ψ.val, continuumH2Domain1D_le_H1 ψ.property⟩
  let v : continuumSobolevDomain1D 1 :=
    ⟨continuumH1Derivative1D u, continuumH1Derivative1D_mem_H1_of_H2 ψ⟩
  rw [continuumH2LaplacianPMap1D_apply ψ v rfl,
    l2ToTemperedDistribution1D_continuumH1Derivative1D v]
  change ∂_{(1 : ℝ)} (l2ToTemperedDistribution1D (continuumH1Derivative1D u)) = _
  rw [l2ToTemperedDistribution1D_continuumH1Derivative1D u,
    distribution_laplacian_eq_lineDeriv_one_twice]

/-- The one-dimensional Schrödinger Hamiltonian as a partial linear map on `L²`, with domain
`H²(ℝ)` and bounded multiplication potential. -/
noncomputable def continuumSchrodingerHamiltonian1D
    (κ : ℝ) (potential : ContinuumLInfMultiplier1D) :
    ContinuumL2Wavefunction1D →ₗ.[ℂ] ContinuumL2Wavefunction1D where
  domain := continuumH2Domain1D
  toFun := -(κ : ℂ) • continuumH2LaplacianPMap1D.toFun +
    (l2MultiplicationOperator1D potential).toLinearMap.comp continuumH2Domain1D.subtype

@[simp]
theorem continuumSchrodingerHamiltonian1D_domain
    (κ : ℝ) (potential : ContinuumLInfMultiplier1D) :
    (continuumSchrodingerHamiltonian1D κ potential).domain = continuumH2Domain1D :=
  rfl

@[simp]
theorem continuumSchrodingerHamiltonian1D_apply
    (κ : ℝ) (potential : ContinuumLInfMultiplier1D)
    (ψ : continuumH2Domain1D) :
    continuumSchrodingerHamiltonian1D κ potential ψ =
      -(κ : ℂ) • continuumH2LaplacianPMap1D ψ +
        l2MultiplicationOperator1D potential (ψ : ContinuumL2Wavefunction1D) :=
  rfl

/-- Real scalar-potential specialization of the domain-carrying Schrödinger Hamiltonian. The
`MemLp ... ∞` hypothesis is the explicit boundedness assumption on the potential. -/
noncomputable def continuumRealPotentialSchrodingerHamiltonian1D
    (κ : ℝ) (potential : ℝ → ℝ)
    (hpotential : MemLp (fun x => (potential x : ℂ)) ∞ (volume : Measure ℝ)) :
    ContinuumL2Wavefunction1D →ₗ.[ℂ] ContinuumL2Wavefunction1D :=
  continuumSchrodingerHamiltonian1D κ (realLInfMultiplier1D potential hpotential)

@[simp]
theorem continuumRealPotentialSchrodingerHamiltonian1D_domain
    (κ : ℝ) (potential : ℝ → ℝ)
    (hpotential : MemLp (fun x => (potential x : ℂ)) ∞ (volume : Measure ℝ)) :
    (continuumRealPotentialSchrodingerHamiltonian1D κ potential hpotential).domain =
      continuumH2Domain1D :=
  rfl

end
end Continuum
end SingleParticle
end QuantumMechanics
