import LeanCondensedMatter.Math.Geometry.FiniteAngularKernel
import LeanCondensedMatter.Models.OrbitalRelaxation.KineticClosure
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

set_option linter.style.header false

/-!
# A concrete dot-product scattering kernel on six Cartesian directions

This finite angular-scattering benchmark uses the six unit directions
`±e₁, ±e₂, ±e₃`, indexed by axis and sign, with transition weights `W(p · q)`.
These are the regular octahedron nodes (Hardin–Sloane, *Spherical Designs*, N = 6).
Their dot products are in `{-1, 0, 1}`. Exact finite sums establish the
zeroth-, first-, and second-moment equations of `AngularKernelMoments`
*without assuming* those equations.

The gain-minus-loss operator acts by `-I₂` on nonzero quadrupole modes.
The loss rate `I₂` is a finite Legendre-weighted angular sum.
This is a discrete cubic grid, not the continuous SO(3)-invariant
sphere integral. In particular the off-diagonal quadrupoles vanish
identically on this grid, while the diagonal quadrupoles are nonzero.
The stationary kinetic closure remains a separate physical hypothesis.
-/

namespace QuantumTheory.Models.OrbitalRelaxation

open FiniteAngularKernel

open scoped BigOperators

/-- Degree-two Legendre polynomial on the cosine of the scattering angle. -/
noncomputable def legendreP2 (μ : ℝ) : ℝ := (3 * μ ^ 2 - 1) / 2

private theorem octahedral_sum_kernel (W : ℝ → ℝ) (p : Fin 3 × Fin 2) :
    ∑ q, W (signedAxisCosine p q) = W 1 + W (-1) + 4 * W 0 := by
  simpa only [Fintype.card_fin, Nat.cast_ofNat, show (2 : ℝ) * 3 - 2 = 4 by norm_num]
    using signedAxis_total_moment W p

/-- The octahedral dot-product kernel automatically satisfies the moments
needed for first and diagonal second angular modes. Only the three sampled
values of `W` need to be nonnegative. -/
noncomputable def octahedralMoments (W : ℝ → ℝ)
    (hplus : 0 ≤ W 1) (hminus : 0 ≤ W (-1)) (horth : 0 ≤ W 0) :
    AngularKernelMoments (Fin 3 × Fin 2) where
  direction := signedAxisDirection
  unit_direction := signedAxis_unit
  kernel p q := W (signedAxisCosine p q)
  kernel_nonneg := by
    intro p q
    simp only [signedAxisCosine_eq]
    split_ifs <;> assumption
  totalRate := W 1 + W (-1) + 4 * W 0
  firstCoefficient := W 1 - W (-1)
  secondCoefficient := W 1 + W (-1) - 2 * W 0
  total_moment := octahedral_sum_kernel W
  first_moment := signedAxis_first_moment W
  second_moment := by
    intro p i j
    rw [show (W 1 + W (-1) + 4 * W 0 - (W 1 + W (-1) - 2 * W 0)) / 3 = 2 * W 0 by ring]
    exact signedAxis_second_moment W p i j

/-- The momentum loss rate `I₁` (collision eigenvalue `-I₁`), derived
from the scattering kernel at backward and orthogonal scattering angles. -/
theorem octahedral_momentumRate (W : ℝ → ℝ)
    (hplus : 0 ≤ W 1) (hminus : 0 ≤ W (-1)) (horth : 0 ≤ W 0) :
    (octahedralMoments W hplus hminus horth).momentumRate =
      2 * W (-1) + 4 * W 0 := by
  simp [AngularKernelMoments.momentumRate, octahedralMoments]
  ring

/-- The quadrupole loss rate `I₂` depends only on the orthogonal
scattering channel in this six-direction model. -/
theorem octahedral_degreeTwoRate (W : ℝ → ℝ)
    (hplus : 0 ≤ W 1) (hminus : 0 ≤ W (-1)) (horth : 0 ≤ W 0) :
    (octahedralMoments W hplus hminus horth).degreeTwoRate =
      6 * W 0 := by
  simp [AngularKernelMoments.degreeTwoRate, octahedralMoments]
  ring

/-- The quadrupole loss rate is exactly the Legendre-weighted
angular loss sum. This does not identify the finite sum with a continuous
angular integral over the sphere. -/
theorem octahedral_degreeTwoRate_eq_legendre (W : ℝ → ℝ)
    (hplus : 0 ≤ W 1) (hminus : 0 ≤ W (-1)) (horth : 0 ≤ W 0)
    (p : Fin 3 × Fin 2) :
    (octahedralMoments W hplus hminus horth).degreeTwoRate =
      ∑ q : Fin 3 × Fin 2, W (signedAxisCosine p q) *
        (1 - legendreP2 (signedAxisCosine p q)) := by
  rw [octahedral_degreeTwoRate, octahedral_sum_kernel (fun μ => W μ * (1 - legendreP2 μ)) p]
  norm_num [legendreP2]
  ring

/-- The finite transport-weighted sum equals the momentum loss rate `I₁`. -/
theorem octahedral_momentumRate_eq_transport (W : ℝ → ℝ)
    (hplus : 0 ≤ W 1) (hminus : 0 ≤ W (-1)) (horth : 0 ≤ W 0)
    (p : Fin 3 × Fin 2) :
    (octahedralMoments W hplus hminus horth).momentumRate =
      ∑ q : Fin 3 × Fin 2, W (signedAxisCosine p q) * (1 - signedAxisCosine p q) := by
  rw [octahedral_momentumRate, octahedral_sum_kernel (fun μ => W μ * (1 - μ)) p]
  norm_num
  ring

/-- On the signed axes, precisely the diagonal Cartesian quadrupoles are visible. -/
theorem octahedral_quadrupole_nonzero_iff (i j : Fin 3) :
    (∃ p : Fin 3 × Fin 2, quadrupoleMode signedAxisDirection i j p ≠ 0) ↔ i = j := by
  constructor
  · rintro ⟨⟨a, s⟩, h⟩
    by_contra hij
    by_cases hi : a = i
    · subst a
      simp [quadrupoleMode, signedAxisDirection, hij] at h
    · simp [quadrupoleMode, signedAxisDirection, hi, hij] at h
  · rintro rfl
    exact ⟨(i, 0), by norm_num [quadrupoleMode, signedAxisDirection]⟩

/-- Strictly positive orthogonal scattering gives a positive quadrupole
relaxation rate, hence a finite positive `τ₂ = (6 W(0))⁻¹`. -/
theorem octahedral_degreeTwoRate_pos (W : ℝ → ℝ)
    (hplus : 0 ≤ W 1) (hminus : 0 ≤ W (-1)) (horth : 0 < W 0) :
    0 < (octahedralMoments W hplus hminus (le_of_lt horth)).degreeTwoRate := by
  rw [octahedral_degreeTwoRate]
  positivity

/-- With the collision moments constructed from `W`, the conditional
quasistationary kinetics uses the mode time `τ₂ = (6 W(0))⁻¹`.
The closure hypothesis itself is not derived from this scattering kernel. -/
theorem octahedral_polarization_eq_exp (W : ℝ → ℝ)
    (hplus : 0 ≤ W 1) (hminus : 0 ≤ W (-1)) (horth : 0 ≤ W 0)
    {axis i : Fin 3} {ℏ c₁ c₂ r : ℝ}
    (closure : QuasistationaryOrbitalKineticClosure
      (octahedralMoments W hplus hminus horth) axis i i ℏ c₁ c₂ r)
    (t : ℝ) :
    closure.polarization t =
      closure.polarization 0 *
        Real.exp (-(orbitalRate axis ℏ ((6 * W 0)⁻¹) c₁ c₂ r * t)) := by
  rw [closure.polarization_eq_exp, octahedral_degreeTwoRate]

end QuantumTheory.Models.OrbitalRelaxation
