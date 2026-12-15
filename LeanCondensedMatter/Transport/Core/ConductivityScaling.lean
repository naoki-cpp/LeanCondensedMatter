import LeanCondensedMatter.QuantumTheory.PlanckConstant
import LeanCondensedMatter.Transport.Core.ConductivityTensor

set_option linter.style.header false

/-!
# Dimensionless sheet conductivities

The unit is `e²/h`, not the spin-degenerate `2e²/h`; see [Ado et al., Eq. (3)](https://arxiv.org/pdf/1504.03658#page=3)
and [Eq. (22) in units ℏ = 1](https://arxiv.org/pdf/1710.09354#page=5).
The tensor is already physically normalized. No isotropy, reality or scaling law is assumed.
-/

namespace QuantumTheory.Transport
noncomputable section

/-- Sheet conductivity in units of `e²/h` for nonzero charge and positive ℏ. -/
def dimensionlessSheetConductivity (e hbar : ℝ) (σ : ℂ) : ℂ :=
  ((planckConstantFromReduced hbar / e ^ 2 : ℝ) : ℂ) * σ

/-- Dimensionless longitudinal and antisymmetric Hall coordinates. -/
structure DimensionlessConductivityPair where
  /-- Longitudinal sheet conductivity in units of `e²/h`. -/
  sxx : ℂ
  /-- Antisymmetric Hall projection in units of `e²/h`. -/
  sxy : ℂ

/-- Extract `σxx` and `(σxy − σyx)/2`, not the unprojected off-diagonal entry. -/
def ConductivityTensor.dimensionlessPair (e hbar : ℝ) (σ : ConductivityTensor (Fin 2)) :
    DimensionlessConductivityPair :=
  ⟨dimensionlessSheetConductivity e hbar (σ.longitudinal 0),
    dimensionlessSheetConductivity e hbar (σ.hallComponent 0 1)⟩

/-- Relative scattering width, independent of any spectral regulator or specific lifetime. -/
def relativeScatteringWidth (γ referenceEnergy : ℝ) : ℝ := γ / referenceEnergy

/-- A positive reference energy preserves the sign test for the scattering width. -/
theorem relativeScatteringWidth_pos_iff {γ referenceEnergy : ℝ} (h : 0 < referenceEnergy) :
    0 < relativeScatteringWidth γ referenceEnergy ↔ 0 < γ :=
  div_pos_iff_of_pos_right h

end
end QuantumTheory.Transport
