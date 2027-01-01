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
-/

namespace QuantumTheory.Models.MassiveDirac

noncomputable section

/-- Equal squared momentum lengths give equal dispersion, including at the cone tip. -/
theorem energySq_eq_of_sq_add_sq_eq (v m : ℝ) {x y u w : ℝ}
    (h : x ^ 2 + y ^ 2 = u ^ 2 + w ^ 2) :
    energySq v m x y = energySq v m u w := by
  rw [energySq, energySq, h]

/-- The massive-Dirac dispersion polynomial is radial in polar momentum coordinates. -/
@[simp] theorem energySq_polar (v m p θ : ℝ) :
    energySq v m (p * Real.cos θ) (p * Real.sin θ) = energySq v m p 0 := by
  apply energySq_eq_of_sq_add_sq_eq
  simp [mul_pow, ← mul_add, Real.cos_sq_add_sin_sq]

/-- The positive massive-Dirac energy is radial in polar momentum coordinates. -/
@[simp] theorem energy_polar_eq_radial (v m p θ : ℝ) :
    energy v m (p * Real.cos θ) (p * Real.sin θ) = energy v m p 0 := by
  unfold energy
  rw [energySq_polar]

/-- Radial derivative away from zero energy. At the cone tip use the symmetric
slope, zero by evenness. The ordinary derivative theorem below requires nonzero energy. -/
def radialEnergyDerivative (v m p : ℝ) : ℝ :=
  if energy v m p 0 = 0 then 0 else v ^ 2 * p / energy v m p 0

theorem radialEnergyDerivative_eq {v m p : ℝ} (h : energy v m p 0 ≠ 0) :
    radialEnergyDerivative v m p = v ^ 2 * p / energy v m p 0 :=
  ite_eq_right h

/-- At positive radial momentum a dispersing cone has positive group velocity,
including at zero mass. On the Fermi circle this is the velocity in
[Ado et al., Eq. (17)](https://arxiv.org/pdf/1710.09354#page=4) in their units. -/
theorem radialEnergyDerivative_pos {v p : ℝ} (m : ℝ) (hv : v ≠ 0) (hp : 0 < p) :
    0 < radialEnergyDerivative v m p := by
  have hE : 0 < energy v m p 0 := Real.sqrt_pos.mpr (add_pos_of_pos_of_nonneg
    (mul_pos (sq_pos_of_ne_zero hv) (add_pos_of_pos_of_nonneg (sq_pos_of_pos hp) (sq_nonneg _)))
    (sq_nonneg _))
  rw [radialEnergyDerivative_eq hE.ne']
  exact div_pos (mul_pos (sq_pos_of_ne_zero hv) hp) hE

/-- The radial derivative is valid at any nonzero energy, without assuming a global mass gap. -/
theorem hasDerivAt_energy_radial (v m p : ℝ) (hE : energy v m p 0 ≠ 0) :
    HasDerivAt (fun q : ℝ => energy v m q 0) (radialEnergyDerivative v m p) p := by
  have hpoly : HasDerivAt (fun q : ℝ => energySq v m q 0) (v ^ 2 * (2 * p)) p := by
    simpa [energySq] using ((hasDerivAt_pow 2 p).const_mul (v ^ 2)).add_const (m ^ 2)
  have hsq : energySq v m p 0 ≠ 0 := by rw [← energy_sq]; exact pow_ne_zero _ hE
  change Real.sqrt (energySq v m p 0) ≠ 0 at hE
  rw [radialEnergyDerivative_eq hE]
  unfold energy
  convert hpoly.sqrt hsq using 1
  field_simp [hE]

/-- The radial energy derivative is continuous for nonzero mass. -/
theorem continuous_radialEnergyDerivative
    (v m : ℝ) (hm : m ≠ 0) :
    Continuous (radialEnergyDerivative v m) := by
  have hn (p : ℝ) : energy v m p 0 ≠ 0 := (energy_pos_of_mass_ne_zero v m p 0 hm).ne'
  rw [show radialEnergyDerivative v m = fun p => v ^ 2 * p / energy v m p 0 from
    funext fun p => radialEnergyDerivative_eq (hn p)]
  have hE : Continuous (fun p : ℝ => energy v m p 0) := by
    unfold energy energySq
    fun_prop
  exact (continuous_const.mul continuous_id).div hE
    (fun p => ne_of_gt (energy_pos_of_mass_ne_zero v m p 0 hm))

end

end QuantumTheory.Models.MassiveDirac
