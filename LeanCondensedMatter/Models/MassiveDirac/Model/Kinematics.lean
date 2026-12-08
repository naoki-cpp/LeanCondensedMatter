import LeanCondensedMatter.QuantumTheory.GroupVelocity
import LeanCondensedMatter.Math.Analysis.Fourier.AngularHarmonics
import LeanCondensedMatter.Models.MassiveDirac.Model.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

set_option linter.style.header false

/-!
# Radial kinematics of the two-dimensional massive Dirac model

This file owns radial dispersion facts shared by longitudinal response and the Bastin radial-energy
bridge.  These facts depend only on the clean massive-Dirac spectrum; occupation and transport
relaxation enter downstream.

For

```text
E(p) = sqrt(v^2 p^2 + m^2),
```

the radial derivative away from a zero-energy degeneracy is

```text
dE/dp = v^2 p / E(p).
```

For an isotropic Fermi circle, projecting the radial group velocity onto the `x` axis gives a
`cos θ` factor.  Its full-angle mean square is derived below rather than inserted as an unexplained
factor of `1/2`.
-/

namespace QuantumTheory.Models.MassiveDirac

noncomputable section

/-- The massive-Dirac dispersion polynomial is radial in polar momentum coordinates. -/
@[simp] theorem energySq_polar (v m p θ : ℝ) :
    energySq v m (p * Real.cos θ) (p * Real.sin θ) = energySq v m p 0 := by
  unfold energySq
  have htrig : Real.cos θ ^ 2 + Real.sin θ ^ 2 = 1 := by
    rw [add_comm]
    exact Real.sin_sq_add_cos_sq θ
  calc
    v ^ 2 * ((p * Real.cos θ) ^ 2 + (p * Real.sin θ) ^ 2) + m ^ 2 =
        v ^ 2 * p ^ 2 * (Real.cos θ ^ 2 + Real.sin θ ^ 2) + m ^ 2 := by ring
    _ = v ^ 2 * p ^ 2 + m ^ 2 := by rw [htrig]; ring
    _ = v ^ 2 * (p ^ 2 + 0 ^ 2) + m ^ 2 := by ring

/-- The positive massive-Dirac energy is radial in polar momentum coordinates. -/
@[simp] theorem energy_polar_eq_radial (v m p θ : ℝ) :
    energy v m (p * Real.cos θ) (p * Real.sin θ) = energy v m p 0 := by
  unfold energy
  rw [energySq_polar]

/-- Radial derivative of the positive massive-Dirac energy. -/
def radialEnergyDerivative (v m p : ℝ) : ℝ :=
  v ^ 2 * p / energy v m p 0

/-- The positive radial massive-Dirac dispersion has derivative `v² p / E` for nonzero mass. -/
theorem hasDerivAt_energy_radial
    (v m p : ℝ) (hm : m ≠ 0) :
    HasDerivAt (fun q : ℝ => energy v m q 0) (radialEnergyDerivative v m p) p := by
  have hpow : HasDerivAt (fun q : ℝ => q ^ 2) (2 * p) p := by
    simpa using (hasDerivAt_pow 2 p)
  have hmul :
      HasDerivAt (fun q : ℝ => v ^ 2 * q ^ 2) (v ^ 2 * (2 * p)) p := by
    exact HasDerivAt.const_mul (v ^ 2) hpow
  have hpoly :
      HasDerivAt (fun q : ℝ => energySq v m q 0) (v ^ 2 * (2 * p)) p := by
    simpa [energySq] using hmul.add_const (m ^ 2)
  have hmSq : 0 < m ^ 2 := sq_pos_of_ne_zero hm
  have hsq_ne : energySq v m p 0 ≠ 0 := by
    unfold energySq
    positivity
  have hsqrt := hpoly.sqrt hsq_ne
  unfold radialEnergyDerivative energy
  convert hsqrt using 1
  field_simp [ne_of_gt (energy_pos_of_mass_ne_zero v m p 0 hm)]

/-- The explicit radial slope is the general physical-momentum group velocity
along the one-dimensional radial coordinate, away from the massive Dirac degeneracy. -/
theorem radialEnergyDerivative_eq_groupVelocityAlong
    (v m p : ℝ) (hm : m ≠ 0) :
    radialEnergyDerivative v m p =
      groupVelocityAlong (fun q : ℝ => energy v m q 0) p 1 := by
  symm
  apply groupVelocityAlong_eq_of_hasDerivAt
  have hline : HasDerivAt (fun t : ℝ => p + t) 1 0 :=
    (hasDerivAt_id (0 : ℝ)).const_add p
  have h := (hasDerivAt_energy_radial v m p hm).comp_of_eq 0 hline (by simp)
  simpa only [Function.comp_apply, smul_eq_mul, mul_one] using h

/-- The radial energy derivative is continuous for nonzero mass. -/
theorem continuous_radialEnergyDerivative
    (v m : ℝ) (hm : m ≠ 0) :
    Continuous (radialEnergyDerivative v m) := by
  unfold radialEnergyDerivative
  have hE : Continuous (fun p : ℝ => energy v m p 0) := by
    unfold energy energySq
    fun_prop
  exact (continuous_const.mul continuous_id).div hE
    (fun p => ne_of_gt (energy_pos_of_mass_ne_zero v m p 0 hm))

/-- Full-angle mean square of the projected radial group velocity. -/
def isotropicMeanSquareRadialGroupVelocityX (v m p : ℝ) : ℝ :=
  AngularHarmonics.circleMean (fun θ => (radialEnergyDerivative v m p * Real.cos θ) ^ 2)

/-- The two-dimensional isotropic mean is one half of the squared radial velocity,
by the model-independent quadratic cosine moment. -/
theorem isotropicMeanSquareRadialGroupVelocityX_eq
    (v m p : ℝ) :
    isotropicMeanSquareRadialGroupVelocityX v m p =
      radialEnergyDerivative v m p ^ 2 / 2 := by
  simpa only [isotropicMeanSquareRadialGroupVelocityX, mul_pow, zero_mul, zero_add] using
    AngularHarmonics.circleMean_quadraticCosine 0 0 (radialEnergyDerivative v m p ^ 2)

end

end QuantumTheory.Models.MassiveDirac
