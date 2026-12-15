import LeanCondensedMatter.QuantumMechanics.AngularMomentum.CartesianOrbital
import LeanCondensedMatter.Math.LinearAlgebra.Matrix.CartesianProjectors
import Mathlib.Tactic.Module
import Mathlib.Basic.Real.Basic
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

set_option linter.style.header false

/-!
# A finite orbital-relaxation benchmark

The real Cartesian `p_x,p_y,p_z` representation makes the orbital Hamiltonian
real symmetric. Its angular-momentum generators are `i` times real skew
matrices. This file computes the exact matrix double commutator and an explicit
fourth-moment cubature. The kinetic closure and the identification of the
cubature with continuous spherical integration are separate physical and
analytic steps.

Model provenance: J. Sohn, J. M. Lee, and H.-W. Lee, Phys. Rev. Lett. 132,
246301 (2024), Eq. (2) and supplemental Sec. I.A. We use the unordered-pair
convention for the off-diagonal anticommutator, which reproduces supplemental
Eqs. (15)-(16).
-/

namespace QuantumTheory.Models.OrbitalRelaxation

open scoped Matrix

/-- Real matrices in the Cartesian three-orbital basis. -/
abbrev OrbitalMatrix := Matrix (Fin 3) (Fin 3) ℝ

/-- Orbital-momentum part of the centrosymmetric spin-1 Hamiltonian.
The scalar kinetic term is omitted because it drops out of commutators.
The off-diagonal entries encode one anticommutator per unordered pair. -/
def orbitalHamiltonian (c₁ c₂ : ℝ) (k : Fin 3 → ℝ) : OrbitalMatrix :=
  !![c₁ * (k 1 ^ 2 + k 2 ^ 2), -c₂ * k 0 * k 1, -c₂ * k 0 * k 2;
     -c₂ * k 0 * k 1, c₁ * (k 0 ^ 2 + k 2 ^ 2), -c₂ * k 1 * k 2;
     -c₂ * k 0 * k 2, -c₂ * k 1 * k 2, c₁ * (k 0 ^ 2 + k 1 ^ 2)]

theorem orbitalHamiltonian_transpose (c₁ c₂ : ℝ) (k : Fin 3 → ℝ) :
    (orbitalHamiltonian c₁ c₂ k).transpose = orbitalHamiltonian c₁ c₂ k := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

theorem orbitalHamiltonian_neg (c₁ c₂ : ℝ) (k : Fin 3 → ℝ) :
    orbitalHamiltonian c₁ c₂ (-k) = orbitalHamiltonian c₁ c₂ k := by
  simp [orbitalHamiltonian]

/-- Quartic double-commutator coefficient for the selected Cartesian
orbital polarization. The two transverse indices are taken cyclically;
the coefficients retain the crystal anisotropy of `orbitalHamiltonian`. -/
def orbitalPolynomial (axis : Fin 3) (c₁ c₂ : ℝ) (k : Fin 3 → ℝ) : ℝ :=
  let a := k (axis + 1)
  let b := k (axis + 2)
  let d := k axis
  c₁ ^ 2 * (a ^ 2 - b ^ 2) ^ 2 +
    c₂ ^ 2 * (4 * a ^ 2 * b ^ 2 + a ^ 2 * d ^ 2 + b ^ 2 * d ^ 2)

/-- Exact matrix double-commutator coefficient for any Cartesian
polarization axis. The minus sign accounts for the physical generator
being `i G`, whereas `Matrix.cartesianRotationGenerator` is real and skew. -/
noncomputable def orbitalDoubleCommutator (axis : Fin 3) (c₁ c₂ : ℝ)
    (k : Fin 3 → ℝ) : ℝ :=
  let H := orbitalHamiltonian c₁ c₂ k
  let G := Matrix.cartesianRotationGenerator (R := ℝ) axis
  (-Matrix.trace ((H * (H * G - G * H) - (H * G - G * H) * H) * G)) / 2

theorem orbitalDoubleCommutator_eq_polynomial (axis : Fin 3) (c₁ c₂ : ℝ)
    (k : Fin 3 → ℝ) :
    orbitalDoubleCommutator axis c₁ c₂ k = orbitalPolynomial axis c₁ c₂ k := by
  fin_cases axis <;>
    simp [orbitalDoubleCommutator, orbitalHamiltonian, Matrix.cartesianRotationGenerator,
      LinearMap.toMatrix'_apply, cross_apply, Matrix.mul_apply, Matrix.vecMul, dotProduct,
      orbitalPolynomial, Matrix.trace, Fin.sum_univ_three] <;> ring

/-- Exact fourth-moment cubature for coordinate-even homogeneous quartics.
It reproduces the `kᵢ⁴` and `kᵢ²kⱼ²` moments of the normalized uniform
sphere measure, but is not asserted to integrate arbitrary functions on
the sphere. -/
noncomputable def evenQuarticCubature (r : ℝ) (f : (Fin 3 → ℝ) → ℝ) : ℝ :=
  (2 / 15 : ℝ) * (f ![r, 0, 0] + f ![0, r, 0] + f ![0, 0, r]) +
    (1 / 15 : ℝ) * f ![r, r, r]

theorem evenQuarticCubature_coordinate_four (i : Fin 3) (r : ℝ) :
    evenQuarticCubature r (fun k => k i ^ 4) = r ^ 4 / 5 := by
  fin_cases i <;> simp [evenQuarticCubature] <;> ring

theorem evenQuarticCubature_coordinate_sq_mul_coordinate_sq
    (i j : Fin 3) (hij : i ≠ j) (r : ℝ) :
    evenQuarticCubature r (fun k => k i ^ 2 * k j ^ 2) = r ^ 4 / 15 := by
  fin_cases i <;> fin_cases j <;>
    simp_all [evenQuarticCubature] <;> ring

/-- The angular mean of the orbital double-commutator polynomial is the
same for every Cartesian polarization axis, despite the anisotropic
momentum dependence before averaging. -/
theorem evenQuarticCubature_orbitalPolynomial (axis : Fin 3)
    (c₁ c₂ r : ℝ) :
    evenQuarticCubature r (orbitalPolynomial axis c₁ c₂) =
      (2 * r ^ 4 / 15) * (2 * c₁ ^ 2 + 3 * c₂ ^ 2) := by
  fin_cases axis <;>
    simp [evenQuarticCubature, orbitalPolynomial] <;> ring

theorem evenQuarticCubature_orbitalDoubleCommutator (axis : Fin 3)
    (c₁ c₂ r : ℝ) :
    evenQuarticCubature r (orbitalDoubleCommutator axis c₁ c₂) =
      (2 * r ^ 4 / 15) * (2 * c₁ ^ 2 + 3 * c₂ ^ 2) := by
  simpa only [evenQuarticCubature, orbitalDoubleCommutator_eq_polynomial] using
    evenQuarticCubature_orbitalPolynomial axis c₁ c₂ r

/-- Conditional orbital relaxation rate for any Cartesian polarization
axis, given the degree-two scattering time and second-order kinetic
closure. Cubic symmetry gives a common rate for all three axes;
this does not claim full rotational invariance of the Hamiltonian. -/
noncomputable def orbitalRate (axis : Fin 3) (ℏ τ₂ c₁ c₂ r : ℝ) : ℝ :=
  τ₂ / ℏ ^ 2 * evenQuarticCubature r
    (orbitalDoubleCommutator axis c₁ c₂)

theorem orbitalRate_eq (axis : Fin 3) (ℏ τ₂ c₁ c₂ r : ℝ) :
    orbitalRate axis ℏ τ₂ c₁ c₂ r =
      (2 * r ^ 4 / (15 * ℏ ^ 2)) * (2 * c₁ ^ 2 + 3 * c₂ ^ 2) * τ₂ := by
  rw [orbitalRate, evenQuarticCubature_orbitalDoubleCommutator]
  ring

theorem orbitalRate_nonneg (axis : Fin 3) (ℏ τ₂ c₁ c₂ r : ℝ)
    (hτ₂ : 0 ≤ τ₂) :
    0 ≤ orbitalRate axis ℏ τ₂ c₁ c₂ r := by
  rw [orbitalRate_eq]
  positivity

/-- Angular loss-rate ratio `I₂ / I₁` for the degree-two and momentum modes.
For positive rates this model represents the dimensionless `γₒ` of Sohn,
Lee & Lee, Eq. (4), by `τₘ / τ₂`, not by an orbital relaxation rate.
Zero rates use total division and do not define finite scattering times. -/
noncomputable def angularRateRatio (I₁ I₂ : ℝ) : ℝ := I₂ / I₁

/-! ## Assumed spherical t₂g realization -/

open CartesianProjectors

/-- The transverse numerator coincides with the supplied spherical orbital matrix. -/
theorem transverse_eq_orbitalHamiltonian (k : Fin 3 → ℝ) :
    transverse k = orbitalHamiltonian 1 1 k := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [transverse, dotProduct, Matrix.vecMulVec_apply,
      Fin.sum_univ_three, orbitalHamiltonian, pow_two] <;> ring

/-- Assumed spherical `t₂g` matrix Hamiltonian, with `t` the kinetic
coefficient and `r` the band-splitting parameter. -/
def t2gHamiltonian (t r : ℝ) (k : Fin 3 → ℝ) : OrbitalMatrix :=
  (t * (k ⬝ᵥ k)) • (1 : OrbitalMatrix) + r • transverse k

theorem t2gHamiltonian_spectral_decomposition (t r : ℝ) (k : Fin 3 → ℝ) :
    (k ⬝ᵥ k) • t2gHamiltonian t r k =
      (t * (k ⬝ᵥ k)) • Matrix.vecMulVec k k +
      ((t + r) * (k ⬝ᵥ k)) • transverse k := by
  unfold t2gHamiltonian transverse
  module

end QuantumTheory.Models.OrbitalRelaxation
