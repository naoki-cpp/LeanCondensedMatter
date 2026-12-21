import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

set_option linter.style.header false

/-! # Finite-interval integrals of complex exponential modes -/

/-- Integrate a complex exponential from zero, retaining the length of the
oriented interval at the removable singularity of the exponential quotient. -/
theorem integral_exp_mul_complex_zero_left (z : ℂ) (t : ℝ) :
    (∫ s in (0 : ℝ)..t, Complex.exp (z * (s : ℂ))) =
      (Complex.exp (z * (t : ℂ)) - 1) / z + (if z = 0 then (t : ℂ) else 0) := by
  by_cases hz : z = 0
  · simp [hz, intervalIntegral.integral_const, Complex.real_smul]
  · simpa [hz] using (integral_exp_mul_complex (a := 0) (b := t) hz)

/-- For a periodic imaginary phase, a weighted exponential mode has a regular
difference quotient and an interval-length term only at the simultaneous zero
real exponent and zero frequency. The forward weight determines the latter. -/
theorem integral_const_mul_periodic_complex_exp_mode (t ν d : ℝ) (a b : ℂ)
    (hphase : Complex.exp (Complex.I * (ν : ℂ) * (t : ℂ)) = 1)
    (hab : a * (Complex.exp ((d : ℂ) * (t : ℂ)) - 1) = b) :
    (∫ s in (0 : ℝ)..t, a *
      Complex.exp (((d : ℂ) + Complex.I * (ν : ℂ)) * (s : ℂ))) =
      b / ((d : ℂ) + Complex.I * (ν : ℂ)) +
        (if ν = 0 then (t : ℂ) else 0) * (if d = 0 then a else 0) := by
  rw [intervalIntegral.integral_const_mul, integral_exp_mul_complex_zero_left,
    add_mul, Complex.exp_add, hphase, mul_one, mul_add, ← mul_div_assoc, hab]
  have hz : (d : ℂ) + Complex.I * (ν : ℂ) = 0 ↔ d = 0 ∧ ν = 0 := by
    simp [Complex.ext_iff]
  rw [hz]
  by_cases hν : ν = 0 <;> by_cases hd : d = 0 <;> simp [hν, hd, mul_comm]
