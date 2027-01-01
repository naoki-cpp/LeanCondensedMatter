import Mathlib.RingTheory.PowerSeries.Log

set_option linter.style.header false

/-!
# Normalization and logarithmic derivative of formal power series

For a power series with nonzero constant coefficient, multiplication by its inverse produces a
series with constant coefficient `1`. Mathlib's `PowerSeries.logOf` is the authoritative formal
logarithm. For a normalized series, the formal logarithmic derivative satisfies the usual product
identity.
-/

namespace PowerSeries

section ConstantCoeff

variable {R : Type*} [Field R]

/-- Normalize a power series by the inverse of its nonzero constant coefficient. -/
noncomputable def normalizeByConstantCoeff {Z : PowerSeries R}
    (_hZ : constantCoeff Z ≠ 0) : PowerSeries R :=
  C (constantCoeff Z)⁻¹ * Z

/-- A power series normalized by a nonzero constant coefficient has constant coefficient `1`. -/
theorem constantCoeff_normalizeByConstantCoeff {Z : PowerSeries R}
    (hZ : constantCoeff Z ≠ 0) :
    constantCoeff (normalizeByConstantCoeff hZ) = 1 := by
  rw [normalizeByConstantCoeff, map_mul, constantCoeff_C, inv_mul_cancel₀ hZ]

/-- Dividing by a normalized series preserves the constant coefficient. -/
theorem constantCoeff_mul_inv_normalizeByConstantCoeff (A : PowerSeries R) {Z : PowerSeries R}
    (hZ : constantCoeff Z ≠ 0) :
    constantCoeff (A * (normalizeByConstantCoeff hZ)⁻¹) = constantCoeff A := by
  have _hne : constantCoeff (normalizeByConstantCoeff hZ) ≠ 0 := by
    rw [constantCoeff_normalizeByConstantCoeff hZ]
    exact one_ne_zero
  rw [map_mul, constantCoeff_inv, constantCoeff_normalizeByConstantCoeff, inv_one, mul_one]

/-- A numerator expressed in free-state-normalized units has the same
quotient as the unnormalized numerator divided by the original series. -/
theorem mul_inv_normalizeByConstantCoeff {Z D T : PowerSeries R}
    (hZ : constantCoeff Z ≠ 0) (hT : C (constantCoeff Z) * D = T) :
    D * (normalizeByConstantCoeff hZ)⁻¹ = T * Z⁻¹ := by
  apply (eq_mul_inv_iff_mul_eq hZ).2
  have hnorm : constantCoeff (normalizeByConstantCoeff hZ) ≠ 0 := by
    rw [constantCoeff_normalizeByConstantCoeff hZ]
    exact one_ne_zero
  have hD : (D * (normalizeByConstantCoeff hZ)⁻¹) * normalizeByConstantCoeff hZ = D := by
    rw [mul_assoc, PowerSeries.inv_mul_cancel _ hnorm, mul_one]
  have hscale : C (constantCoeff Z) * normalizeByConstantCoeff hZ = Z := by
    rw [normalizeByConstantCoeff, ← mul_assoc, ← map_mul, mul_inv_cancel₀ hZ, map_one, one_mul]
  calc
    _ = (D * (normalizeByConstantCoeff hZ)⁻¹) *
        (C (constantCoeff Z) * normalizeByConstantCoeff hZ) := by rw [hscale]
    _ = C (constantCoeff Z) *
        ((D * (normalizeByConstantCoeff hZ)⁻¹) * normalizeByConstantCoeff hZ) := by ac_rfl
    _ = T := by rw [hD, hT]

end ConstantCoeff

section LogDerivative

variable {R : Type*} [CommRing R] [Algebra ℚ R]

/-- Logarithmic derivative identity for a normalized power series over a rational algebra. -/
theorem derivative_logOf_mul {Z : PowerSeries R}
    (hZ : PowerSeries.constantCoeff Z = 1) :
    d⁄dX (PowerSeries.logOf Z) * Z = d⁄dX Z := by
  have hsub : PowerSeries.HasSubst (Z - 1) :=
    PowerSeries.HasSubst.of_constantCoeff_zero' (by
      rw [(constantCoeff (R := R)).map_sub, constantCoeff_one, hZ, sub_self])
  have hgeom := congrArg (fun f : PowerSeries R => f.subst (Z - 1))
    derivative_log_mul_one_add_X
  have hone : (1 : PowerSeries R).subst (Z - 1) = 1 := by
    rw [show (1 : PowerSeries R) = PowerSeries.C 1 by rfl, PowerSeries.subst_C]
    rfl
  rw [PowerSeries.subst_mul hsub, PowerSeries.subst_add hsub,
    PowerSeries.subst_X hsub, hone, add_comm (1 : PowerSeries R) (Z - 1),
    sub_add_cancel] at hgeom
  rw [PowerSeries.logOf_eq, PowerSeries.derivative_subst hsub,
    (derivative (R := R)).map_sub, derivative_one, sub_zero,
    mul_right_comm _ _ Z, hgeom, one_mul]

/-- The order-one coefficient of the formal logarithm of a normalized series is unchanged. -/
theorem coeff_one_logOf {Z : PowerSeries R} (hZ : constantCoeff Z = 1) :
    coeff 1 (logOf Z) = coeff 1 Z := by
  have h := congrArg (fun f : PowerSeries R => constantCoeff f) (derivative_logOf_mul hZ)
  change constantCoeff (d⁄dX (logOf Z) * Z) = constantCoeff (d⁄dX Z) at h
  rw [map_mul, hZ, mul_one] at h
  simpa only [← coeff_zero_eq_constantCoeff_apply, coeff_derivative, Nat.zero_add,
    Nat.cast_zero, zero_add, mul_one] using h

end LogDerivative

end PowerSeries
