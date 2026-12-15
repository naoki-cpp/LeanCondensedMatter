import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Tactic.Ring

set_option linter.style.header false

/-!
# Single-particle damping convention

A pole with damping half-width Γ uses the single-particle rate 2Γ/ℏ and its reciprocal
lifetime. These scalar conventions are independent of the Hamiltonian, impurity model,
and transport relaxation time. They do not identify an arbitrary self-energy with a
physical exponential decay or establish Fermi's golden rule.

The functions are total: inverse zero is zero in Lean, not an infinite lifetime.
A physical finite lifetime requires positive ℏ and positive damping.
-/

namespace QuantumTheory

noncomputable section

/-- Single-particle probability-decay rate for a pole half-width, not the transport rate.
For Γ = ℏ/(2τ_q) see Das Sarma–Hwang, arXiv:1403.4256, p. 13 (discussion of Fig. 11). -/
def scatteringRateOfDamping (hbar damping : ℝ) : ℝ := 2 * damping / hbar

/-- Reciprocal single-particle rate; interpreted as a finite lifetime for positive inputs. -/
def lifetimeOfDamping (hbar damping : ℝ) : ℝ := (scatteringRateOfDamping hbar damping)⁻¹

theorem scatteringRateOfDamping_pos_iff {hbar damping : ℝ} (hhbar : 0 < hbar) :
    0 < scatteringRateOfDamping hbar damping ↔ 0 < damping :=
  (div_pos_iff_of_pos_right hhbar).trans (mul_pos_iff_of_pos_left zero_lt_two)

theorem lifetimeOfDamping_pos_iff {hbar damping : ℝ} (hhbar : 0 < hbar) :
    0 < lifetimeOfDamping hbar damping ↔ 0 < damping :=
  inv_pos.trans (scatteringRateOfDamping_pos_iff hhbar)

/-- The pole half-width is half of ℏ times the corresponding probability-decay rate. -/
theorem damping_eq_half_hbar_mul_rate (hbar damping : ℝ) (hhbar : hbar ≠ 0) :
    damping = (hbar / 2) * scatteringRateOfDamping hbar damping := by
  rw [scatteringRateOfDamping, div_mul_div_cancel₀' hhbar, mul_div_cancel_left₀ _ two_ne_zero]

/-- Equivalent lifetime convention, stated without model-specific nonvanishing assumptions. -/
theorem damping_eq_hbar_div_two_lifetime (hbar damping : ℝ) (hhbar : hbar ≠ 0) :
    damping = hbar / (2 * lifetimeOfDamping hbar damping) := by
  rw [div_mul_eq_div_div, lifetimeOfDamping, div_inv_eq_mul]
  exact damping_eq_half_hbar_mul_rate hbar damping hhbar

/-- For the scalar damped-pole ansatz, squaring the amplitude doubles the exponent.
This proves the rate convention for that ansatz, not exponential decay for a general Hamiltonian. -/
theorem norm_exp_dampedPole_sq (hbar energy damping time : ℝ) :
    ‖Complex.exp (-((damping * time / hbar : ℝ) : ℂ) -
        Complex.I * ((energy * time / hbar : ℝ) : ℂ))‖ ^ 2 =
      Real.exp (-scatteringRateOfDamping hbar damping * time) := by
  rw [Complex.norm_exp]
  simp only [Complex.sub_re, Complex.neg_re, Complex.ofReal_re, Complex.I_mul_re,
    Complex.ofReal_im, neg_zero, sub_zero, pow_two, ← Real.exp_add]
  congr 1
  unfold scatteringRateOfDamping
  ring

end
end QuantumTheory
