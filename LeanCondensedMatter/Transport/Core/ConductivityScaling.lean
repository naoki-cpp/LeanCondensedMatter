import LeanCondensedMatter.QuantumTheory.PlanckConstant
import LeanCondensedMatter.Transport.Core.ConductivityTensor
import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Basic

set_option linter.style.header false

/-!
# Dimensionless sheet conductivities

The unit is `e²/h`, not the spin-degenerate `2e²/h`; see [Ado et al., Eq. (3)](https://arxiv.org/pdf/1504.03658#page=3)
and [Eq. (22) in units ℏ = 1](https://arxiv.org/pdf/1710.09354#page=5).
The tensor is already physically normalized. No isotropy, reality or scaling law is assumed.
-/

namespace QuantumTheory.Transport
noncomputable section

/-- Rescale an already-normalized sheet conductivity by `h/e²`. Nonzero charge
suffices for this linear map. The physical unit uses positive ℏ. -/
def dimensionlessSheetConductivity (e hbar : ℝ) (_he : e ≠ 0) : ℂ →L[ℂ] ℂ :=
  ((planckConstantFromReduced hbar / e ^ 2 : ℝ) : ℂ) • ContinuousLinearMap.id ℂ ℂ

/-- Extract `σxx` and `(σxy − σyx)/2`, in that order. -/
def ConductivityTensor.dimensionlessPair (e hbar : ℝ) (he : e ≠ 0) (σ : ConductivityTensor (Fin 2)) :
    ℂ × ℂ :=
  ⟨dimensionlessSheetConductivity e hbar he (σ.longitudinal 0),
    dimensionlessSheetConductivity e hbar he (σ.hallComponent 0 1)⟩

/-- For planar isotropic transport the normalized pair is the first row in sheet units. -/
theorem ConductivityTensor.dimensionlessPair_eq_of_isPlanarIsotropic
    (e hbar : ℝ) (he : e ≠ 0) (σ : ConductivityTensor (Fin 2)) (h : σ.IsPlanarIsotropic) :
    σ.dimensionlessPair e hbar he =
      (dimensionlessSheetConductivity e hbar he (σ.component 0 0),
       dimensionlessSheetConductivity e hbar he (σ.component 0 1)) := by
  simp only [ConductivityTensor.dimensionlessPair, ConductivityTensor.longitudinal,
    ConductivityTensor.hallComponent_zero_one_eq_of_isPlanarIsotropic σ h]

/-- Convergence of the longitudinal and both transverse entries suffices for convergence
in sheet units, including for anisotropic tensors. -/
theorem ConductivityTensor.tendsto_dimensionlessPair
    {α : Type*} {l : Filter α} (e hbar : ℝ) (he : e ≠ 0)
    {σ : α → ConductivityTensor (Fin 2)} {τ : ConductivityTensor (Fin 2)}
    (hxx : Filter.Tendsto (fun a => (σ a).component 0 0) l (nhds (τ.component 0 0)))
    (hxy : Filter.Tendsto (fun a => (σ a).component 0 1) l (nhds (τ.component 0 1)))
    (hyx : Filter.Tendsto (fun a => (σ a).component 1 0) l (nhds (τ.component 1 0))) :
    Filter.Tendsto (fun a => (σ a).dimensionlessPair e hbar he) l
      (nhds (τ.dimensionlessPair e hbar he)) := by
  have h := (dimensionlessSheetConductivity e hbar he).continuous
  exact ((h.tendsto _).comp hxx).prodMk_nhds
    ((h.tendsto _).comp ((hxy.sub hyx).div_const (2 : ℂ)))

end
end QuantumTheory.Transport
