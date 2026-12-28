import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Tactic.Ring

set_option linter.style.header false

/-!
# Single-particle damping convention

A pole with damping half-width Γ uses the single-particle rate 2Γ/ℏ and its reciprocal
lifetime. These scalar conventions are independent of the Hamiltonian, impurity model,
and transport relaxation time. They do not identify an arbitrary self-energy with a
physical exponential decay or establish Fermi's golden rule.

The rate requires nonzero ℏ. A finite reciprocal lifetime also requires nonzero damping.
A physical finite lifetime requires positive ℏ and positive damping.
-/

namespace QuantumTheory

noncomputable section

/-- Single-particle probability-decay rate for a pole half-width, not the transport rate.
For Γ = ℏ/(2τ_q) see Das Sarma–Hwang, arXiv:1403.4256, p. 13 (discussion of Fig. 11). -/
def scatteringRateOfDamping (hbar damping : ℝ) (_hhbar : hbar ≠ 0) : ℝ := 2 * damping / hbar

/-- Reciprocal single-particle rate; interpreted as a finite lifetime for positive inputs. -/
def lifetimeOfDamping (hbar damping : ℝ) (hhbar : hbar ≠ 0) (_hdamping : damping ≠ 0) : ℝ :=
  (scatteringRateOfDamping hbar damping hhbar)⁻¹

theorem lifetimeOfDamping_ne_zero (hbar damping : ℝ) (hhbar : hbar ≠ 0) (hdamping : damping ≠ 0) :
    lifetimeOfDamping hbar damping hhbar hdamping ≠ 0 :=
  inv_ne_zero (div_ne_zero (mul_ne_zero two_ne_zero hdamping) hhbar)

theorem scatteringRateOfDamping_pos_iff {hbar damping : ℝ} (hhbar : 0 < hbar) :
    0 < scatteringRateOfDamping hbar damping hhbar.ne' ↔ 0 < damping :=
  (div_pos_iff_of_pos_right hhbar).trans (mul_pos_iff_of_pos_left zero_lt_two)

theorem lifetimeOfDamping_pos_iff {hbar damping : ℝ} (hhbar : 0 < hbar) (hdamping : damping ≠ 0) :
    0 < lifetimeOfDamping hbar damping hhbar.ne' hdamping ↔ 0 < damping :=
  inv_pos.trans (scatteringRateOfDamping_pos_iff hhbar)

/-- The pole half-width is half of ℏ times the corresponding probability-decay rate. -/
theorem damping_eq_half_hbar_mul_rate (hbar damping : ℝ) (hhbar : hbar ≠ 0) :
    damping = (hbar / 2) * scatteringRateOfDamping hbar damping hhbar := by
  rw [scatteringRateOfDamping, div_mul_div_cancel₀' hhbar, mul_div_cancel_left₀ _ two_ne_zero]

/-- Recover the pole half-width from a finite, nonzero lifetime. -/
theorem damping_eq_hbar_div_two_lifetime (hbar damping : ℝ) (hhbar : hbar ≠ 0) (hdamping : damping ≠ 0) :
    damping = hbar / (2 * lifetimeOfDamping hbar damping hhbar hdamping) := by
  have _ht := lifetimeOfDamping_ne_zero hbar damping hhbar hdamping
  rw [div_mul_eq_div_div, div_eq_mul_inv (hbar / 2), lifetimeOfDamping, inv_inv]
  exact damping_eq_half_hbar_mul_rate hbar damping hhbar

/-- For the scalar damped-pole ansatz, squaring the amplitude doubles the exponent.
This proves the rate convention for that ansatz, not exponential decay for a general Hamiltonian. -/
theorem norm_exp_dampedPole_sq (hbar energy damping time : ℝ) (hhbar : hbar ≠ 0) :
    ‖Complex.exp (-((damping * time / hbar : ℝ) : ℂ) -
        Complex.I * ((energy * time / hbar : ℝ) : ℂ))‖ ^ 2 =
      Real.exp (-scatteringRateOfDamping hbar damping hhbar * time) := by
  rw [Complex.norm_exp]
  simp only [Complex.sub_re, Complex.neg_re, Complex.ofReal_re, Complex.I_mul_re,
    Complex.ofReal_im, neg_zero, sub_zero, pow_two, ← Real.exp_add]
  congr 1
  unfold scatteringRateOfDamping
  ring

end
end QuantumTheory
