import LeanCondensedMatter.Transport.Analysis.ContinuumMeasure
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

set_option linter.style.header false

/-!
# Radial state count and density of states in two dimensions

For a single isotropic continuum band in physical momentum, the disk of radius p
has normalized state count π p²/(2πℏ)². On a regular increasing dispersion branch
its energy derivative is the Fermi-circle Jacobian 2π p/((2πℏ)² |dE/dp|).
The formulas use an explicitly supplied radius and radial energy slope.
They do not establish a global inverse, a coarea theorem for arbitrary surfaces,
or a state count for multiple disconnected occupied regions.
-/

namespace QuantumTheory.Transport

noncomputable section

/-- State count per unit area inside a momentum disk, for one continuum band. -/
def radialStateCount2D (hbar radius : ℝ) : ℝ :=
  (momentumMeasurePrefactor hbar * Real.pi) * radius ^ 2

/-- Single regular Fermi-circle density-of-states factor in physical momentum.
The expression is total; its physical interpretation requires a positive radius
and nonzero radial slope. -/
def radialDensityOfStates2D (hbar radius slope : ℝ) : ℝ :=
  momentumMeasurePrefactor hbar * (2 * Real.pi * radius / |slope|)

/-- A regular Fermi circle has positive density-of-states factor. -/
theorem radialDensityOfStates2D_pos (hbar radius slope : ℝ)
    (hhbar : hbar ≠ 0) (hradius : 0 < radius) (hslope : slope ≠ 0) :
    0 < radialDensityOfStates2D hbar radius slope :=
  mul_pos (momentumMeasurePrefactor_pos hbar hhbar)
    (div_pos (mul_pos (mul_pos (by norm_num) Real.pi_pos) hradius)
      (abs_pos.mpr hslope))

/-- For an increasing radial branch, the DOS is the energy derivative of the
disk state count when the local inverse radius has the reciprocal slope.
The inverse-branch differentiability is an explicit hypothesis. -/
theorem hasDerivAt_radialStateCount2D_of_inverseSlope
    (hbar μ slope : ℝ) (radius : ℝ → ℝ) (hslope : 0 < slope)
    (hradius : HasDerivAt radius slope⁻¹ μ) :
    HasDerivAt (fun E => radialStateCount2D hbar (radius E))
      (radialDensityOfStates2D hbar (radius μ) slope) μ := by
  have h : HasDerivAt
      (fun E => (momentumMeasurePrefactor hbar * Real.pi) * radius E ^ 2)
      ((momentumMeasurePrefactor hbar * Real.pi) * (2 * radius μ * slope⁻¹)) μ := by
    simpa using (hradius.pow 2).const_mul (momentumMeasurePrefactor hbar * Real.pi)
  have heq : (momentumMeasurePrefactor hbar * Real.pi) *
      (2 * radius μ * slope⁻¹) = radialDensityOfStates2D hbar (radius μ) slope := by
    unfold radialDensityOfStates2D
    rw [abs_of_pos hslope, div_eq_mul_inv]
    ring
  rw [heq] at h
  exact h

end

end QuantumTheory.Transport
