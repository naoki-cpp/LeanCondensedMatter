import LeanCondensedMatter.QuantumMechanics.SingleParticle.Continuum.Hamiltonian.MaximalLaplacian1D
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

set_option linter.style.header false

/-!
# Maximal-Laplacian regularity in one dimension

For the Bessel-potential convention used by Mathlib,

`B₂ = 1 - (2π)⁻² Δ`.

Consequently, an `L²` tempered distribution whose distributional Laplacian also has an `L²`
representative already belongs to `H²`. This closes the regularity gap between the explicit `H²`
domain and the maximal distributional Laplacian domain.
-/

namespace QuantumMechanics
namespace SingleParticle
namespace Continuum

noncomputable section

open MeasureTheory
open scoped ENNReal MeasureTheory SchwartzMap Laplacian LineDeriv Real

private theorem besselPotential_two_eq_sub_laplacian (f : 𝓢'(ℝ, ℂ)) :
    TemperedDistribution.besselPotential ℝ ℂ 2 f =
      f - (((2 * Real.pi) ^ 2 : ℝ)⁻¹) • Δ f := by
  rw [TemperedDistribution.besselPotential,
    TemperedDistribution.laplacian_eq_fourierMultiplierCLM]
  have hpi : (2 * Real.pi : ℝ) ≠ 0 := mul_ne_zero (by norm_num) Real.pi_ne_zero
  have hcoef :
      (((2 * Real.pi) ^ 2 : ℝ)⁻¹) * (-((2 * Real.pi) ^ 2 : ℝ)) = -1 := by
    field_simp [hpi]
  rw [smul_smul, hcoef, neg_one_smul, sub_neg_eq_add]
  have hsymbol :
      (fun x : ℝ => Complex.ofReal ((1 + ‖x‖ ^ 2) ^ ((2 : ℝ) / 2))) =
        (fun _ : ℝ => (1 : ℂ)) +
          (fun x : ℝ => Complex.ofReal (‖x‖ ^ 2)) := by
    funext x
    norm_num
  rw [hsymbol]
  simp only [TemperedDistribution.fourierMultiplierCLM_apply]
  rw [TemperedDistribution.smulLeftCLM_add (F := ℂ)
    (g₁ := fun _ : ℝ => (1 : ℂ))
    (g₂ := fun x : ℝ => Complex.ofReal (‖x‖ ^ 2)) (by fun_prop) (by fun_prop)]
  simp

/-- Maximal first-derivative regularity: an `L²` distribution with an `L²` first
derivative has Sobolev order one. Apply the Bessel operator of order two at order minus
one, using the already established derivative regularity and the Laplacian identity. -/
theorem mem_continuumSobolevDomain1D_one_iff (ψ : ContinuumL2Wavefunction1D) :
    ψ ∈ continuumSobolevDomain1D 1 ↔
      ∃ χ : ContinuumL2Wavefunction1D,
        l2ToTemperedDistribution1D χ = ∂_{(1 : ℝ)} (l2ToTemperedDistribution1D ψ) := by
  constructor
  · intro h
    exact ⟨continuumH1Derivative1D ⟨ψ, h⟩,
      l2ToTemperedDistribution1D_continuumH1Derivative1D ⟨ψ, h⟩⟩
  · rintro ⟨χ, hχ⟩
    have hzero (w : ContinuumL2Wavefunction1D) :
        TemperedDistribution.MemSobolev 0 2 (l2ToTemperedDistribution1D w) :=
      TemperedDistribution.memSobolev_zero_iff.mpr ⟨w, rfl⟩
    have hψ := (hzero ψ).mono (by norm_num : (-1 : ℝ) ≤ 0)
    have hΔ : TemperedDistribution.MemSobolev (-1) 2
        (Δ (l2ToTemperedDistribution1D ψ)) := by
      rw [distribution_laplacian_eq_lineDeriv_one_twice, ← hχ]
      simpa using (hzero χ).lineDerivOp (m := (1 : ℝ))
    have hB : TemperedDistribution.MemSobolev (-1) 2
        (TemperedDistribution.besselPotential ℝ ℂ 2 (l2ToTemperedDistribution1D ψ)) := by
      rw [besselPotential_two_eq_sub_laplacian]
      have h := hΔ.smul ((((2 * Real.pi) ^ 2 : ℝ)⁻¹ : ℝ) : ℂ)
      exact hψ.sub h
    change TemperedDistribution.MemSobolev 1 2 (l2ToTemperedDistribution1D ψ)
    have h := (TemperedDistribution.memSobolev_besselPotential_iff
      (s := (-1 : ℝ)) (r := (2 : ℝ)) (p := 2)
      (f := l2ToTemperedDistribution1D ψ)).mp hB
    rwa [show (2 : ℝ) + (-1) = 1 by norm_num] at h

/-- A bounded smooth multiplier with bounded derivative preserves the first Sobolev domain
and obeys the canonical weak-derivative product rule. -/
theorem continuumH1Derivative1D_multiplication
    (ψ : continuumSobolevDomain1D 1) (f g : ℝ → ℂ)
    (hfg : deriv f = g)
    (hf : f.HasTemperateGrowth) (hg : g.HasTemperateGrowth)
    (hfLp : MemLp f ∞ (volume : Measure ℝ))
    (hgLp : MemLp g ∞ (volume : Measure ℝ)) :
    ∃ h : l2MultiplicationOperator1D (hfLp.toLp f) ψ.val ∈ continuumSobolevDomain1D 1,
      continuumH1Derivative1D ⟨l2MultiplicationOperator1D (hfLp.toLp f) ψ.val, h⟩ =
        l2MultiplicationOperator1D (hgLp.toLp g) ψ.val +
          l2MultiplicationOperator1D (hfLp.toLp f) (continuumH1Derivative1D ψ) := by
  subst g
  let u := l2MultiplicationOperator1D (hfLp.toLp f) ψ.val
  let v := l2MultiplicationOperator1D (hgLp.toLp (deriv f)) ψ.val +
    l2MultiplicationOperator1D (hfLp.toLp f) (continuumH1Derivative1D ψ)
  have h : ∂_{(1 : ℝ)} (l2ToTemperedDistribution1D u) =
      l2ToTemperedDistribution1D v := by
    dsimp only [u, v]
    rw [l2ToTemperedDistribution1D_multiplication f hf hfLp,
      lineDeriv_smulLeftCLM_one _ f hf hg, map_add,
      l2ToTemperedDistribution1D_multiplication (deriv f) hg hgLp,
      l2ToTemperedDistribution1D_multiplication f hf hfLp,
      l2ToTemperedDistribution1D_continuumH1Derivative1D]
  refine ⟨(mem_continuumSobolevDomain1D_one_iff u).mpr ⟨v, h.symm⟩, ?_⟩
  apply l2ToTemperedDistribution1D_injective
  rw [l2ToTemperedDistribution1D_continuumH1Derivative1D]
  exact h

/-- If an `L²` wavefunction has an `L²` distributional Laplacian, then it belongs to `H²`. -/
theorem continuumMaximalLaplacianDomain1D_le_continuumH2Domain1D :
    continuumMaximalLaplacianDomain1D ≤ continuumH2Domain1D := by
  intro ψ hψ
  rw [mem_continuumH2Domain1D_iff]
  obtain ⟨φ, hφ⟩ :=
    (mem_continuumMaximalLaplacianDomain1D_iff ψ).mp hψ
  rw [TemperedDistribution.MemSobolev]
  let c : ℝ := ((2 * Real.pi) ^ 2)⁻¹
  refine ⟨ψ - c • φ, ?_⟩
  change TemperedDistribution.besselPotential ℝ ℂ 2
      (l2ToTemperedDistribution1D ψ) =
    l2ToTemperedDistribution1D (ψ - c • φ)
  rw [besselPotential_two_eq_sub_laplacian, ← hφ, map_sub,
    l2ToTemperedDistribution1D.map_smul_of_tower]

/-- The explicit `H²` domain equals the maximal distributional Laplacian domain. -/
theorem continuumH2Domain1D_eq_continuumMaximalLaplacianDomain1D :
    continuumH2Domain1D = continuumMaximalLaplacianDomain1D :=
  le_antisymm continuumH2Domain1D_le_continuumMaximalLaplacianDomain1D
    continuumMaximalLaplacianDomain1D_le_continuumH2Domain1D

end
end Continuum
end SingleParticle
end QuantumMechanics
