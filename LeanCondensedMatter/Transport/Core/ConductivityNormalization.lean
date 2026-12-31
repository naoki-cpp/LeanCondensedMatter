import Mathlib.Basic.Real.Basic
import Mathlib.Basic.Complex.Basic
import Mathlib.Tactic.NormNum

set_option linter.style.header false

/-!
# Positive physical volume and finite-volume conductivity normalization

This module owns the positive finite physical volume datum and the representation-independent
conversion from a total-current response to a finite-volume electric-field conductivity.
For the source convention

```text
A(t) ∝ exp (η t) exp (-i ω t),
```

the corresponding complex electric-field amplitude is

```text
E(t) = -∂ₜ A(t) = (-η + iω) A(t).
```

The conversion depends only on the positive physical volume and the driving/switching rates. It is
independent of Hilbert-space dimension, particle statistics, Hamiltonian, current realization, and
spectral representation. Concrete fermionic directional conductivities remain downstream.

No zero-switching, DC, infinite-volume, or gauge-equivalence limit is taken here.
-/

namespace QuantumTheory
namespace Transport

/-- A positive finite physical volume, independent of the response or model carrying it. -/
structure PositiveVolume where
  /-- Physical volume of the finite sample. -/
  volume : ℝ
  volume_pos : 0 < volume

/-- For `A(t) ∝ exp (ηt) exp (-iωt)`, the electric-field amplitude is
`(-η + iω) A(t)`. -/
def adiabaticElectricFieldFactor (ω η : ℝ) : ℂ :=
  -(η : ℂ) + Complex.I * (ω : ℂ)

/-- The electric-field factor vanishes exactly at zero frequency and zero switching. -/
theorem adiabaticElectricFieldFactor_eq_zero_iff (ω η : ℝ) :
    adiabaticElectricFieldFactor ω η = 0 ↔ ω = 0 ∧ η = 0 := by
  simp [adiabaticElectricFieldFactor, Complex.ext_iff, and_comm]

/-- The volume times the electric-field amplitude is nonzero on the conversion domain. -/
theorem volume_mul_adiabaticElectricFieldFactor_ne_zero
    (volume : PositiveVolume) (ω η : ℝ) (hrate : ω ≠ 0 ∨ η ≠ 0) :
    (volume.volume : ℂ) * adiabaticElectricFieldFactor ω η ≠ 0 :=
  mul_ne_zero (Complex.ofReal_ne_zero.mpr volume.volume_pos.ne')
    (mt (adiabaticElectricFieldFactor_eq_zero_iff ω η).mp (not_and_or.mpr hrate))

/-- Convert a total-current response to an electric-field response per unit volume.
At zero frequency and zero switching the electric-field amplitude vanishes, so
the conversion is defined only when at least one rate is nonzero. -/
noncomputable def finiteVolumeConductivityNormalization
    (volume : PositiveVolume) (ω η : ℝ) (hrate : ω ≠ 0 ∨ η ≠ 0) : ℂ :=
  have _hne := volume_mul_adiabaticElectricFieldFactor_ne_zero volume ω η hrate
  ((volume.volume : ℂ) * adiabaticElectricFieldFactor ω η)⁻¹

/-- Normalization preserves nonzero response amplitudes. -/
theorem finiteVolumeConductivityNormalization_ne_zero
    (volume : PositiveVolume) (ω η : ℝ) (hrate : ω ≠ 0 ∨ η ≠ 0) :
    finiteVolumeConductivityNormalization volume ω η hrate ≠ 0 :=
  inv_ne_zero (volume_mul_adiabaticElectricFieldFactor_ne_zero volume ω η hrate)

/-- Convert a total-current response coefficient with respect to vector potential into an
intensive electric-field conductivity. -/
noncomputable def finiteVolumeConductivityFromVectorPotential
    (volume : PositiveVolume) (ω η : ℝ) (hrate : ω ≠ 0 ∨ η ≠ 0) (response : ℂ) : ℂ :=
  response * finiteVolumeConductivityNormalization volume ω η hrate

/-- A response carrying the electric-field factor reduces to its coefficient per volume.
The conversion must be nonsingular; signs belong to the supplied coefficient. -/
theorem finiteVolumeConductivityNormalization_cancel_factor
    (volume : PositiveVolume) (ω η : ℝ) (hrate : ω ≠ 0 ∨ η ≠ 0) (response : ℂ) :
    (adiabaticElectricFieldFactor ω η * response) *
      finiteVolumeConductivityNormalization volume ω η hrate = response / (volume.volume : ℂ) := by
  have _hne := volume_mul_adiabaticElectricFieldFactor_ne_zero volume ω η hrate
  have hz := mt (adiabaticElectricFieldFactor_eq_zero_iff ω η).mp (not_and_or.mpr hrate)
  rw [finiteVolumeConductivityNormalization, ← div_eq_mul_inv,
    mul_comm (adiabaticElectricFieldFactor ω η), mul_div_mul_right _ _ hz]

end Transport
end QuantumTheory
