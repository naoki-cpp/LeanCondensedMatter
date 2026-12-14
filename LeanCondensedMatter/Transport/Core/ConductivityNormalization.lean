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

/-- The finite-volume normalization denominator is nonzero whenever the driving frequency and
switching rate are not both zero. -/
theorem finiteVolumeConductivityDenominator_ne_zero
    (volume : PositiveVolume) (ω η : ℝ) (hrate : ω ≠ 0 ∨ η ≠ 0) :
    (volume.volume : ℂ) * adiabaticElectricFieldFactor ω η ≠ 0 := by
  apply mul_ne_zero
  · exact_mod_cast ne_of_gt volume.volume_pos
  · intro hz
    have h : η = 0 ∧ ω = 0 := by simpa [adiabaticElectricFieldFactor, Complex.ext_iff] using hz
    exact hrate.elim (· h.2) (· h.1)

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
  have hz := (mul_ne_zero_iff.mp
    (finiteVolumeConductivityDenominator_ne_zero volume ω η hrate)).2
  rw [finiteVolumeConductivityFromVectorPotential, finiteVolumeConductivityNormalization,
    ← div_eq_mul_inv, mul_comm _ χ, ← neg_mul_eq_mul_neg, ← neg_mul, mul_div_mul_right _ _ hz]

/-- At zero frequency, the electric-field normalization keeps the finite switching rate and volume
explicit. -/
theorem finiteVolumeConductivityNormalization_zero_frequency
    (convention : PositiveVolume) (eta : ℝ) :
    finiteVolumeConductivityNormalization convention 0 eta =
      (((convention.volume : ℂ) * (-(eta : ℂ))))⁻¹ := by
  simp [finiteVolumeConductivityNormalization, adiabaticElectricFieldFactor]

end Transport
end QuantumTheory
