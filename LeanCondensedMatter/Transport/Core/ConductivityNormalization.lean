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

/-- Combined conversion from total-current/vector-potential response to
current-density/electric-field response. -/
noncomputable def finiteVolumeConductivityNormalization
    (volume : PositiveVolume) (ω η : ℝ) : ℂ :=
  (((volume.volume : ℂ) * adiabaticElectricFieldFactor ω η))⁻¹

/-- The electric-field factor vanishes exactly at zero frequency and zero switching. -/
theorem adiabaticElectricFieldFactor_eq_zero_iff (ω η : ℝ) :
    adiabaticElectricFieldFactor ω η = 0 ↔ ω = 0 ∧ η = 0 := by
  simp [adiabaticElectricFieldFactor, Complex.ext_iff, and_comm]

/-- Totalization makes the normalization zero precisely at singular conversion, not at a DC limit. -/
theorem finiteVolumeConductivityNormalization_eq_zero_iff (volume : PositiveVolume) (ω η : ℝ) :
    finiteVolumeConductivityNormalization volume ω η = 0 ↔ ω = 0 ∧ η = 0 := by
  simp [finiteVolumeConductivityNormalization, volume.volume_pos.ne',
    adiabaticElectricFieldFactor_eq_zero_iff]

/-- Convert a total-current response coefficient with respect to vector potential into an
intensive electric-field conductivity. -/
noncomputable def finiteVolumeConductivityFromVectorPotential
    (volume : PositiveVolume) (ω η : ℝ) (response : ℂ) : ℂ :=
  response * finiteVolumeConductivityNormalization volume ω η

/-- If a response carries minus the electric-field conversion factor, that
factor cancels exactly, leaving the signed intensive susceptibility.
In particular this is the normalization of a displacement-derivative
response at nonzero complex driving rate. -/
theorem finiteVolumeConductivityFromVectorPotential_neg_factor
    (volume : PositiveVolume) (ω η : ℝ) (hrate : ω ≠ 0 ∨ η ≠ 0)
    (χ : ℂ) :
    finiteVolumeConductivityFromVectorPotential volume ω η
      (-adiabaticElectricFieldFactor ω η * χ) =
        -χ / (volume.volume : ℂ) := by
  have hz := mt (adiabaticElectricFieldFactor_eq_zero_iff ω η).mp (not_and_or.mpr hrate)
  rw [finiteVolumeConductivityFromVectorPotential, finiteVolumeConductivityNormalization,
    ← div_eq_mul_inv, mul_comm _ χ, ← neg_mul_eq_mul_neg, ← neg_mul, mul_div_mul_right _ _ hz]

end Transport
end QuantumTheory
