import LeanCondensedMatter.Transport.Analysis.ContinuumMeasure
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

set_option linter.style.header false

/-!
# Radial state count and density of states

An isotropic momentum ball in dimension d has state count C p^d for a supplied
normalization C (the unit-ball volume times the momentum-measure prefactor).
On a regular increasing dispersion branch the energy derivative is the
corresponding radial density-of-states factor C d p^(d-1)/|dE/dp|.
The two-dimensional physical-momentum convention is a specialization.

The geometric state-count formula and the inverse-branch derivative are supplied
inputs; this module does not establish the volume of a general Euclidean ball,
a global inverse, a coarea theorem, or a count for disconnected occupied regions.
-/

namespace QuantumTheory.Transport

noncomputable section

/-- State count for a radial ball with supplied normalized unit-ball volume. -/
def radialStateCount (d : ℕ) (coefficient radius : ℝ) : ℝ :=
  coefficient * radius ^ d

/-- Density-of-states factor of a single regular radial shell.
Physical use assumes a positive dimension and radius and nonzero slope. -/
def radialDensityOfStates (d : ℕ) (coefficient radius slope : ℝ) : ℝ :=
  coefficient * ((d : ℝ) * radius ^ (d - 1) / |slope|)

/-- The radial DOS is positive for positive geometric factors and nonzero slope. -/
theorem radialDensityOfStates_pos (d : ℕ) (coefficient radius slope : ℝ)
    (hd : 0 < d) (hcoefficient : 0 < coefficient)
    (hradius : 0 < radius) (hslope : slope ≠ 0) :
    0 < radialDensityOfStates d coefficient radius slope :=
  mul_pos hcoefficient
    (div_pos (mul_pos (Nat.cast_pos.mpr hd) (pow_pos hradius _))
      (abs_pos.mpr hslope))

/-- On an increasing inverse branch the DOS is the energy derivative of the
normalized radial state count, in arbitrary natural dimension. -/
theorem hasDerivAt_radialStateCount_of_inverseSlope
    (d : ℕ) (coefficient μ slope : ℝ) (radius : ℝ → ℝ) (hslope : 0 < slope)
    (hradius : HasDerivAt radius slope⁻¹ μ) :
    HasDerivAt (fun E => radialStateCount d coefficient (radius E))
      (radialDensityOfStates d coefficient (radius μ) slope) μ := by
  have h : HasDerivAt (fun E => coefficient * radius E ^ d)
      (coefficient * ((d : ℝ) * radius μ ^ (d - 1) * slope⁻¹)) μ :=
    (hradius.pow d).const_mul coefficient
  have heq : coefficient * ((d : ℝ) * radius μ ^ (d - 1) * slope⁻¹) =
      radialDensityOfStates d coefficient (radius μ) slope := by
    rw [radialDensityOfStates, abs_of_pos hslope, div_eq_mul_inv]
  rw [heq] at h
  exact h

/-! ## Two-dimensional physical momentum -/

/-- State count per unit area inside a momentum disk, for one continuum band. -/
def radialStateCount2D (hbar radius : ℝ) : ℝ :=
  radialStateCount 2 (momentumMeasurePrefactor hbar * Real.pi) radius

/-- Single regular Fermi-circle DOS in the two-dimensional continuum convention. -/
def radialDensityOfStates2D (hbar radius slope : ℝ) : ℝ :=
  radialDensityOfStates 2 (momentumMeasurePrefactor hbar * Real.pi) radius slope

/-- Explicit Fermi-circle Jacobian in the physical-momentum convention. -/
theorem radialDensityOfStates2D_eq (hbar radius slope : ℝ) :
    radialDensityOfStates2D hbar radius slope =
      momentumMeasurePrefactor hbar * (2 * Real.pi * radius / |slope|) := by
  norm_num [radialDensityOfStates2D, radialDensityOfStates, div_eq_mul_inv]
  ring

/-- A regular Fermi circle has positive density-of-states factor. -/
theorem radialDensityOfStates2D_pos (hbar radius slope : ℝ)
    (hhbar : hbar ≠ 0) (hradius : 0 < radius) (hslope : slope ≠ 0) :
    0 < radialDensityOfStates2D hbar radius slope :=
  radialDensityOfStates_pos 2 _ radius slope (by norm_num)
    (mul_pos (momentumMeasurePrefactor_pos hbar hhbar) Real.pi_pos) hradius hslope

/-- The disk state-count derivative is the dimension-two specialization. -/
theorem hasDerivAt_radialStateCount2D_of_inverseSlope
    (hbar μ slope : ℝ) (radius : ℝ → ℝ) (hslope : 0 < slope)
    (hradius : HasDerivAt radius slope⁻¹ μ) :
    HasDerivAt (fun E => radialStateCount2D hbar (radius E))
      (radialDensityOfStates2D hbar (radius μ) slope) μ :=
  hasDerivAt_radialStateCount_of_inverseSlope 2 (momentumMeasurePrefactor hbar * Real.pi)
    μ slope radius hslope hradius

end

end QuantumTheory.Transport
