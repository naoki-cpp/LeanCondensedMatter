import LeanCondensedMatter.Transport.Analysis.ContinuumMeasure
import LeanCondensedMatter.QuantumTheory.PlanckConstant
import LeanCondensedMatter.Models.MassiveDirac.Model.Berry.Occupation
import Mathlib.Topology.Algebra.Order.Field

set_option linter.style.header false

/-!
# Metallic intrinsic Hall conductivity for the massive Dirac cone

The canonical finite-cutoff Berry weight is the zero-temperature occupation-derived response
proved upstream. In the benchmark regime `|m| ≤ εF ≤ Λ`, including the massless endpoint, it
reduces to

```text
C(εF, Λ) = m / (2 εF) - m / (2 Λ).
```

Here we prove that this cutoff-dependent weight tends to `m / (2 εF)` as `Λ → +∞` and attach the
physical-momentum Berry/Kubo normalization. For

```text
C = (1 / 2π) ∫ d²p Ω(p),
```

the physical-momentum measure `d²p/(2πℏ)²` and the clean Berry-response coefficient `-e²ℏ`
combine to `-e²/h`, with `h = 2πℏ`. The resulting metallic benchmark is

```text
σxy^int = -(e² / 2h) * m / εF.
```

This matches the intrinsic term of Ado et al. (arXiv:1504.03658), Eq. (12a), in the metallic
regime. The signed single-cone weight is not a lattice Chern number; no ultraviolet completion
is specified here.

The algebraic normalization identities are stated for the totalized real-field operations; physical
uses may separately impose nonzero `ℏ` and Fermi energy. This file does not identify a finite
regularized Středa calculation with the continuum limit.
-/

namespace QuantumTheory.Models.MassiveDirac

noncomputable section

open Filter QuantumTheory.Transport

/-- Metallic occupied-state Berry weight after removing the continuum ultraviolet cutoff. -/
def metallicBerryWeightUV (m εF : ℝ) : ℝ :=
  m / (2 * εF)

/-- The canonical zero-temperature occupation-derived finite-cutoff Berry weight converges to the
metallic continuum weight, including the massless endpoint. -/
theorem tendsto_zeroTemperatureOccupiedBerryWeightCutoff_atTop (m εF : ℝ)
    (hmF : |m| ≤ εF) :
    Tendsto (zeroTemperatureOccupiedBerryWeightCutoff m εF) atTop
      (nhds (metallicBerryWeightUV m εF)) := by
  have hUV : Tendsto (fun Λ : ℝ => m / (2 * Λ)) atTop (nhds 0) :=
    (tendsto_id.const_mul_atTop (by norm_num : (0 : ℝ) < 2)).const_div_atTop m
  refine Tendsto.congr' ?_ (show Tendsto (fun Λ => metallicBerryWeightUV m εF - m / (2 * Λ))
    atTop (nhds (metallicBerryWeightUV m εF)) by simpa using tendsto_const_nhds.sub hUV)
  filter_upwards [eventually_ge_atTop εF] with Λ hFΛ
  exact (zeroTemperatureOccupiedBerryWeightCutoff_eq m εF Λ hmF hFΛ).symm

/-- Berry/Kubo Hall prefactor written directly in the physical-momentum convention.

The factor `2π` converts the dimensionless Berry weight `C = (1/2π) ∫ d²p Ω` back to the full
momentum integral. -/
def intrinsicHallPrefactorFromMomentumMeasure (e hbar : ℝ) : ℝ :=
  -(e ^ 2) * hbar * (2 * Real.pi) * momentumMeasurePrefactor hbar

/-- The physical-momentum measure normalization reduces the Berry/Kubo prefactor to `-e²/h` as an
identity of totalized real-field expressions. -/
theorem intrinsicHallPrefactorFromMomentumMeasure_eq (e hbar : ℝ) :
    intrinsicHallPrefactorFromMomentumMeasure e hbar =
      -(e ^ 2 / planckConstantFromReduced hbar) := by
  by_cases hhbar : hbar = 0
  · simp [intrinsicHallPrefactorFromMomentumMeasure, momentumMeasurePrefactor,
      planckConstantFromReduced, hhbar]
  · unfold intrinsicHallPrefactorFromMomentumMeasure momentumMeasurePrefactor planckConstantFromReduced
    field_simp [hhbar, Real.pi_ne_zero]

/-- Finite-cutoff intrinsic Hall conductivity obtained from the canonical zero-temperature
occupation-derived Berry weight. -/
def intrinsicHallConductivityCutoff (e hbar m εF Λ : ℝ) : ℝ :=
  intrinsicHallPrefactorFromMomentumMeasure e hbar *
    zeroTemperatureOccupiedBerryWeightCutoff m εF Λ

/-- Clean metallic intrinsic Hall conductivity after the UV cutoff is removed. -/
def intrinsicHallConductivity (e hbar m εF : ℝ) : ℝ :=
  intrinsicHallPrefactorFromMomentumMeasure e hbar * metallicBerryWeightUV m εF

/-- The occupation-derived finite-cutoff Hall conductivity converges to the clean metallic intrinsic
response, including the massless endpoint. -/
theorem tendsto_intrinsicHallConductivityCutoff_atTop (e hbar m εF : ℝ)
    (hmF : |m| ≤ εF) :
    Tendsto (intrinsicHallConductivityCutoff e hbar m εF) atTop
      (nhds (intrinsicHallConductivity e hbar m εF)) := by
  unfold intrinsicHallConductivityCutoff intrinsicHallConductivity
  exact tendsto_const_nhds.mul
    (tendsto_zeroTemperatureOccupiedBerryWeightCutoff_atTop m εF hmF)

/-- Massive-Dirac intrinsic AHE closed form,
`σxy^int = -(e²/2h) (m/εF)`, stated for the totalized real-field operations. -/
theorem intrinsicHallConductivity_eq_massiveDirac (e hbar m εF : ℝ) :
    intrinsicHallConductivity e hbar m εF =
      -(e ^ 2 / (2 * planckConstantFromReduced hbar)) * (m / εF) := by
  rw [intrinsicHallConductivity, intrinsicHallPrefactorFromMomentumMeasure_eq]
  simp only [metallicBerryWeightUV, div_eq_mul_inv, mul_inv_rev]
  ring

end

end QuantumTheory.Models.MassiveDirac
