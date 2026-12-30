import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Mul

set_option linter.style.header false

/-!
# Radial state count and density of states

An isotropic momentum ball in dimension d has state count C p^d for a supplied
normalization C (the unit-ball volume times the momentum-measure prefactor).
On a regular increasing dispersion branch the energy derivative is the
corresponding radial density-of-states factor C d p^(d-1)/|dE/dp|.
The normalization and local inverse derivative are supplied, not computed.
This is one shell, not a rule for counting all solutions of a nonmonotone dispersion.
For the two circles of a Rashba annulus see
[Cappelluti, Grimaldi and Marsiglio, Eqs. (4), (6)](https://arxiv.org/pdf/cond-mat/0612107#page=2).
-/

namespace QuantumTheory.Transport

noncomputable section

/-- State count for a radial ball with supplied normalized unit-ball volume. -/
def radialStateCount (d : ℕ) (coefficient radius : ℝ) : ℝ :=
  coefficient * radius ^ d

/-- Density-of-states factor of a single regular radial shell.
Physical use assumes a positive dimension and radius and nonzero slope. -/
def radialDensityOfStates (d : ℕ) (coefficient radius slope : ℝ)
    (_hd : 0 < d) (_hslope : slope ≠ 0) : ℝ :=
  coefficient * ((d : ℝ) * radius ^ (d - 1) / |slope|)

/-- The radial DOS is positive for positive geometric factors and nonzero slope. -/
theorem radialDensityOfStates_pos (d : ℕ) (coefficient radius slope : ℝ)
    (hd : 0 < d) (hcoefficient : 0 < coefficient)
    (hradius : 0 < radius) (hslope : slope ≠ 0) :
    0 < radialDensityOfStates d coefficient radius slope hd hslope :=
  mul_pos hcoefficient
    (div_pos (mul_pos (Nat.cast_pos.mpr hd) (pow_pos hradius _))
      (abs_pos.mpr hslope))

/-- On an increasing inverse branch the DOS is the energy derivative of the
normalized radial state count, in arbitrary natural dimension. -/
theorem hasDerivAt_radialStateCount_of_inverseSlope
    (d : ℕ) (hd : 0 < d) (coefficient μ slope : ℝ) (radius : ℝ → ℝ) (hslope : 0 < slope)
    (hradius : HasDerivAt radius slope⁻¹ μ) :
    HasDerivAt (fun E => radialStateCount d coefficient (radius E))
      (radialDensityOfStates d coefficient (radius μ) slope hd hslope.ne') μ := by
  rw [radialDensityOfStates, abs_of_pos hslope, div_eq_mul_inv]
  exact (hradius.pow d).const_mul coefficient

end

end QuantumTheory.Transport
