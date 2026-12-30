import LeanCondensedMatter.Math.Geometry.AngularKernel
import LeanCondensedMatter.Models.OrbitalRelaxation.KineticClosure
import LeanCondensedMatter.Models.OrbitalRelaxation.MicroscopicReduction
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
The matrix feedback is centered only on a special coupling locus, not by cubic
symmetry alone. The stationary kinetic closure remains a separate physical hypothesis.
-/

namespace QuantumTheory.Models.OrbitalRelaxation

open AngularKernel

open scoped BigOperators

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
    have _hr : 0 < 6 * W 0 := by
      simpa only [octahedral_degreeTwoRate] using closure.degreeTwoRate_pos
    closure.polarization t =
      closure.polarization 0 *
        Real.exp (-(orbitalRate axis ℏ ((6 * W 0)⁻¹) c₁ c₂ r
          (_hbar_ne := ⟨closure.hbar_pos.ne'⟩) * t)) := by
  intro hr
  have _hdegree := closure.degreeTwoRate_pos
  rw [closure.polarization_eq_exp, octahedral_degreeTwoRate]

/-! ## Centering and size of the microscopic feedback -/

private theorem signedAxisHamiltonian (W : ℝ → ℝ)
    (hp : 0 ≤ W 1) (hm : 0 ≤ W (-1)) (ho : 0 ≤ W 0)
    (c₁ c₂ r : ℝ) (a : Fin 3) (s : Fin 2) :
    fixedRadiusOrbitalHamiltonian (octahedralMoments W hp hm ho) c₁ c₂ r (a, s) =
      Matrix.diagonal (fun i => if a = i then 0 else ((c₁ * r ^ 2 : ℝ) : ℂ)) := by
  ext i j
  change ((orbitalHamiltonian c₁ c₂ (fun k => r * signedAxisDirection (a, s) k) i j : ℝ) : ℂ) = _
  fin_cases a <;> fin_cases i <;> fin_cases j <;> fin_cases s <;>
    norm_num [orbitalHamiltonian, signedAxisDirection, Matrix.diagonal_apply]

private theorem neg_precession_twice_diag (ℏ : ℝ) [_hbar_ne : NeZero ℏ] (D : Fin 3 → ℂ)
    (X : ComplexOrbitalMatrix) (i j : Fin 3) :
    -(orbitalPrecession ℏ (Matrix.diagonal D) (orbitalPrecession ℏ (Matrix.diagonal D) X) i j) =
      ((D i - D j) / (ℏ : ℂ)) ^ 2 * X i j := by
  simp only [orbitalPrecession, Matrix.smul_apply, smul_eq_mul, Matrix.sub_apply,
    Matrix.diagonal_mul, Matrix.mul_diagonal, mul_inv_rev, Complex.inv_I]
  ring_nf
  simp [Complex.I_sq]

private theorem octahedralFeedback_apply (W : ℝ → ℝ)
    (hp : 0 ≤ W 1) (hm : 0 ≤ W (-1)) (ho : 0 ≤ W 0)
    (axis : Fin 3) (ℏ c₁ c₂ r : ℝ) [_hbar_ne : NeZero ℏ] (a : Fin 3) (s : Fin 2) :
    shellFeedbackProbe (octahedralMoments W hp hm ho) axis ℏ c₁ c₂ r (a, s) =
      ((if a = axis then 0 else (c₁ * r ^ 2 / ℏ) ^ 2) - orbitalRate axis ℏ 1 c₁ c₂ r) •
        cartesianAngularMomentum 1 axis := by
  ext i j
  simp only [shellFeedbackProbe, orbitalDipolePrecessionProbe, signedAxisHamiltonian,
    Matrix.sub_apply, Matrix.neg_apply, Matrix.smul_apply, Complex.real_smul,
    neg_precession_twice_diag, Complex.ofReal_sub, sub_mul]
  congr 1
  fin_cases axis <;> fin_cases a <;> fin_cases i <;> fin_cases j <;>
    norm_num [cartesianAngularMomentum_eq, Matrix.cartesianRotationGenerator,
      LinearMap.toMatrix'_apply, cross_apply] <;> ring

/-- The six axial nodes resolve diagonal quadrupoles but miss the mixed fourth
moments. Their *matrix* residual sum is proportional to the dipole, with a
coefficient measuring the mismatch of the two squared orbital couplings. -/
theorem octahedral_sum_shellFeedbackProbe (W : ℝ → ℝ)
    (hp : 0 ≤ W 1) (hm : 0 ≤ W (-1)) (ho : 0 ≤ W 0)
    (axis : Fin 3) (ℏ c₁ c₂ r : ℝ) [_hbar_ne : NeZero ℏ] :
    ∑ p, shellFeedbackProbe (octahedralMoments W hp hm ho) axis ℏ c₁ c₂ r p =
      (12 * r ^ 4 / (5 * ℏ ^ 2) * (c₁ ^ 2 - c₂ ^ 2)) • cartesianAngularMomentum 1 axis := by
  rw [Fintype.sum_prod_type]
  simp_rw [octahedralFeedback_apply, ← Finset.sum_smul]
  apply congrArg (fun s : ℝ => s • cartesianAngularMomentum 1 axis)
  fin_cases axis <;> norm_num [Fin.sum_univ_three, Fin.sum_univ_two, orbitalRate_eq,
    div_eq_mul_inv] <;> ring

/-- For nonzero radius and Planck scale, the six-axis centering criterion is
exact. In particular a pure off-diagonal coupling is invisible on these nodes. -/
theorem octahedral_sum_shellFeedbackProbe_eq_zero_iff (W : ℝ → ℝ)
    (hp : 0 ≤ W 1) (hm : 0 ≤ W (-1)) (ho : 0 ≤ W 0)
    (axis : Fin 3) {ℏ r : ℝ} (hℏ : ℏ ≠ 0) (hr : r ≠ 0) (c₁ c₂ : ℝ) :
    (∑ p, shellFeedbackProbe (octahedralMoments W hp hm ho) axis ℏ c₁ c₂ r p
      (_hbar_ne := ⟨hℏ⟩)) = 0 ↔
      c₁ ^ 2 = c₂ ^ 2 := by
  letI : NeZero ℏ := ⟨hℏ⟩
  have hL : cartesianAngularMomentum 1 axis ≠ 0 := by
    intro h
    have he := congrArg (fun M : ComplexOrbitalMatrix => M (axis + 1) (axis + 2)) h
    fin_cases axis <;> norm_num [cartesianAngularMomentum_eq, Matrix.cartesianRotationGenerator,
      LinearMap.toMatrix'_apply, cross_apply] at he
  rw [octahedral_sum_shellFeedbackProbe, smul_eq_zero, or_iff_left hL, mul_eq_zero,
    or_iff_right (by positivity : 12 * r ^ 4 / (5 * ℏ ^ 2) ≠ 0), sub_eq_zero]

private theorem dipole_sq_norm (axis : Fin 3) (s : ℝ) :
    ∑ i, ∑ j, Complex.normSq ((s • cartesianAngularMomentum 1 axis) i j) = 2 * s ^ 2 := by
  fin_cases axis <;> norm_num [Fin.sum_univ_three, cartesianAngularMomentum_eq,
    Matrix.cartesianRotationGenerator, LinearMap.toMatrix'_apply, cross_apply,
    Complex.real_smul, Complex.normSq_mul, Complex.normSq_ofReal, pow_two] <;> ring

/-- On the isotropic-square locus the six-node matrix centering hypothesis of
`shellMoments_twoMode_error_sq_le_energy_drop` holds and its probe budget is
exactly six times the squared coupling, not an assumed residual bound. -/
theorem octahedral_centered_feedback_energy (W : ℝ → ℝ)
    (hp : 0 ≤ W 1) (hm : 0 ≤ W (-1)) (ho : 0 ≤ W 0)
    (axis : Fin 3) (ℏ c₁ c₂ r : ℝ) [_hbar_ne : NeZero ℏ] (hc : c₁ ^ 2 = c₂ ^ 2) :
    let B := shellFeedbackProbe (octahedralMoments W hp hm ho) axis ℏ c₁ c₂ r
    (∑ p, B p) = 0 ∧ orbitalKineticEnergy B = 6 * (orbitalRate axis ℏ 1 c₁ c₂ r) ^ 2 := by
  dsimp only
  constructor
  · rw [octahedral_sum_shellFeedbackProbe, hc, sub_self, mul_zero, zero_smul]
  · rw [orbitalKineticEnergy, Fintype.sum_prod_type]
    simp_rw [octahedralFeedback_apply, dipole_sq_norm]
    have h (a : Fin 3) : orbitalRate a ℏ 1 c₁ c₂ r = (2 / 3 : ℝ) * (c₁ * r ^ 2 / ℏ) ^ 2 := by
      rw [orbitalRate_eq, ← hc]
      ring
    fin_cases axis <;> norm_num [h, Fin.sum_univ_three, Fin.sum_univ_two] <;> ring

end QuantumTheory.Models.OrbitalRelaxation
