import Mathlib.Basic.NNReal.Defs
import Mathlib.Algebra.Order.Ring.Abs

set_option linter.style.header false

/-!
# Fixed-cutoff metallic Born-Dyson transport domain

This module packages the common parameter domain used by the fixed-cutoff, positive-disorder
zero-broadening boundary theorems.  It deliberately contains neither conductivity normalization
data such as the electric charge nor result-specific regularity conditions such as the real Born
renormalization bound or the ladder determinant hypothesis.
-/

namespace QuantumTheory.Models.MassiveDirac

open scoped NNReal

noncomputable section

/-- Common fixed-cutoff metallic domain for Born-Dyson zero-broadening transport boundaries. -/
structure FixedCutoffMetallicBornRegime where
  /-- Dirac velocity parameter. -/
  v : ℝ
  /-- Massive-Dirac gap/mass parameter. -/
  m : ℝ
  /-- Probe/Fermi energy at which the response is evaluated. -/
  probeEnergy : ℝ
  /-- Positive scalar-disorder strength. -/
  disorderStrength : ℝ
  /-- Reduced Planck constant used by the transport formulas. -/
  hbar : ℝ
  /-- Ultraviolet radial momentum cutoff. -/
  pMax : ℝ≥0
  /-- The momentum-measure normalization is nonzero. -/
  hbar_ne_zero : hbar ≠ 0
  /-- The fixed-disorder boundary is taken at positive scalar disorder strength. -/
  disorder_pos : 0 < disorderStrength
  /-- The probe energy lies in the metallic shell. -/
  metallic : |m| < probeEnergy
  /-- The cutoff contains the metallic shell. -/
  cutoff_shell : probeEnergy ^ 2 - m ^ 2 < v ^ 2 * (pMax : ℝ) ^ 2

/-- Both factors are nonzero when their squared product exceeds a positive value. -/
theorem ne_zero_of_pos_lt_sq_mul_sq {v P a : ℝ} (ha : 0 < a)
    (h : a < v ^ 2 * P ^ 2) : v ≠ 0 ∧ P ≠ 0 := by
  have hp := ha.trans h
  constructor
  · rintro rfl
    simp at hp
  · rintro rfl
    simp at hp

/-- A metallic shell strictly inside the radial cutoff forces nonzero velocity. -/
theorem velocity_ne_zero_of_cutoff {v m E P : ℝ} (hmetal : |m| < E)
    (hcut : E ^ 2 - m ^ 2 < v ^ 2 * P ^ 2) : v ≠ 0 :=
  (ne_zero_of_pos_lt_sq_mul_sq
    (sub_pos.mpr (sq_lt_sq.mpr (hmetal.trans_le (le_abs_self E)))) hcut).1

instance (r : FixedCutoffMetallicBornRegime) : NeZero r.v :=
  ⟨velocity_ne_zero_of_cutoff r.metallic r.cutoff_shell⟩

instance (r : FixedCutoffMetallicBornRegime) : NeZero r.hbar := ⟨r.hbar_ne_zero⟩

end

end QuantumTheory.Models.MassiveDirac
