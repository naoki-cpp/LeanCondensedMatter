import LeanCondensedMatter.Models.OrbitalRelaxation.Finite
import LeanCondensedMatter.Math.Geometry.SphericalMoments
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

set_option linter.style.header false

/-!
# Orbital fourth-moment cubature and physical spherical averages

Generic continuous spherical-coordinate integrals and fourth moments are proved in
`Geometry.SphericalMoments`. The general even-quartic formula evaluates
the continuous double-commutator average. The finite cubature evaluation gives
the same orbital relaxation rate for this integrand.
-/

namespace QuantumTheory.Models.OrbitalRelaxation

open SphericalMoments

private theorem continuous_orbitalDoubleCommutator (axis : Fin 3) (c₁ c₂ : ℝ) :
    Continuous (orbitalDoubleCommutator axis c₁ c₂) := by
  rw [show orbitalDoubleCommutator axis c₁ c₂ = orbitalPolynomial axis c₁ c₂ from
    funext (orbitalDoubleCommutator_eq_polynomial axis c₁ c₂)]
  unfold orbitalPolynomial
  fun_prop

/-- The exact matrix double commutator has the physical spherical-coordinate
fourth moment, without replacing the continuous angular integral by a cubature
assumption. -/
theorem sphericalAverage_orbitalDoubleCommutator (axis : Fin 3)
    (c₁ c₂ r : ℝ) :
    sphericalAverage r (orbitalDoubleCommutator axis c₁ c₂)
      (.of_continuous (continuous_orbitalDoubleCommutator axis c₁ c₂)) =
      (2 * r ^ 4 / 15) * (2 * c₁ ^ 2 + 3 * c₂ ^ 2) := by
  -- Index each mixed coefficient by the axis absent from its monomial.
  let pureCoeff (i : Fin 3) := if i = axis then 0 else c₁ ^ 2
  let mixedCoeff (i : Fin 3) :=
    if i = axis then 4 * c₂ ^ 2 - 2 * c₁ ^ 2 else c₂ ^ 2
  convert sphericalAverage_evenQuarticPolynomial r
    (pureCoeff 0) (pureCoeff 1) (pureCoeff 2)
    (mixedCoeff 2) (mixedCoeff 1) (mixedCoeff 0) using 1
  · apply sphericalAverage_congr
    intro k
    rw [orbitalDoubleCommutator_eq_polynomial]
    fin_cases axis <;> simp [orbitalPolynomial, evenQuarticPolynomial, pureCoeff, mixedCoeff] <;> ring
  · fin_cases axis <;> simp [pureCoeff, mixedCoeff] <;> ring

/-- The finite-model rate equals the continuous spherical-coordinate average of its
exact matrix double commutator. The finite cubature is exact for this quartic integrand;
the second-order kinetic closure remains a separate physical assumption. -/
theorem orbitalRate_eq_sphericalAverage (axis : Fin 3)
    (ℏ τ₂ c₁ c₂ r : ℝ) [_hbar_ne : NeZero ℏ] :
    orbitalRate axis ℏ τ₂ c₁ c₂ r =
      τ₂ / ℏ ^ 2 * sphericalAverage r
        (orbitalDoubleCommutator axis c₁ c₂)
        (.of_continuous (continuous_orbitalDoubleCommutator axis c₁ c₂)) := by
  rw [orbitalRate, evenQuarticCubature_orbitalDoubleCommutator,
    sphericalAverage_orbitalDoubleCommutator]

end QuantumTheory.Models.OrbitalRelaxation
