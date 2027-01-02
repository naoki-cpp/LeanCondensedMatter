import LeanCondensedMatter.Math.Analysis.SimplePoleFinitePart
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

set_option linter.style.header false

/-!
# Finite-interval integrals of complex exponential modes

The integral from zero to `t` of a mode with zero exponent is the oriented length `t`.
For a weighted mode whose phase returns to one, the finite part of the quotient and
the constant mode are evaluated separately. The latter contributes `a * t` exactly
when both the real exponent and the frequency vanish.
-/

/-- Integrate a complex exponential from zero, retaining the length of the
oriented interval at the removable singularity of the exponential quotient. -/
theorem integral_exp_mul_complex_zero_left (z : ℂ) (t : ℝ) :
    (∫ s in (0 : ℝ)..t, Complex.exp (z * (s : ℂ))) =
      if z = 0 then (t : ℂ) else (Complex.exp (z * (t : ℂ)) - 1) / z := by
  by_cases hz : z = 0
  · rw [ite_eq_left hz]
    simp [hz, intervalIntegral.integral_const, Complex.real_smul]
  · simpa [hz] using (integral_exp_mul_complex (a := 0) (b := t) hz)

/-- For a periodic imaginary phase, a weighted exponential mode has a regular
difference quotient and an interval-length term only at the simultaneous zero
real exponent and zero frequency. The forward weight determines the latter. -/
theorem integral_const_mul_periodic_complex_exp_mode (t ν d : ℝ) (a b : ℂ)
    (hphase : Complex.exp (Complex.I * (ν : ℂ) * (t : ℂ)) = 1)
    (hab : a * (Complex.exp ((d : ℂ) * (t : ℂ)) - 1) = b) :
    (∫ s in (0 : ℝ)..t, a *
      Complex.exp (((d : ℂ) + Complex.I * (ν : ℂ)) * (s : ℂ))) =
      Complex.simplePoleFinitePart b ((d : ℂ) + Complex.I * (ν : ℂ)) +
        (if ν = 0 then (t : ℂ) else 0) * (if d = 0 then a else 0) := by
  rw [intervalIntegral.integral_const_mul, integral_exp_mul_complex_zero_left]
  have hz : (d : ℂ) + Complex.I * (ν : ℂ) = 0 ↔ d = 0 ∧ ν = 0 := by
    simp [Complex.ext_iff]
  by_cases hd : d = 0
  · have hb : b = 0 := by simpa [hd] using hab.symm
    rw [hb, Complex.simplePoleFinitePart_zero, zero_add, ite_eq_left hd]
    by_cases hν : ν = 0
    · rw [ite_eq_left (hz.mpr ⟨hd, hν⟩), ite_eq_left hν, mul_comm]
    · have hn := mt hz.mp (fun h => hν h.2)
      rw [ite_eq_right hn, ite_eq_right hν, zero_mul,
        add_mul, Complex.exp_add, hphase, mul_one, ← mul_div_assoc, hab, hb, zero_div]
  · have hn := mt hz.mp (fun h => hd h.1)
    rw [Complex.simplePoleFinitePart_eq_div _ _ hn, ite_eq_right hn, ite_eq_right hd, mul_zero, add_zero,
      add_mul, Complex.exp_add, hphase, mul_one, ← mul_div_assoc, hab]
