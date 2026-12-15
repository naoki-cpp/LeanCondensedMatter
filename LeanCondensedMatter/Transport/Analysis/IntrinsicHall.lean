import LeanCondensedMatter.QuantumTheory.PlanckConstant
import LeanCondensedMatter.Transport.Analysis.ContinuumMeasure
import Mathlib.Tactic.FieldSimp

set_option linter.style.header false

/-!
# Intrinsic Hall normalization in two dimensions

For charge `e` and `p = ℏk`, [Sinitsyn et al., Eq. (32)](https://arxiv.org/pdf/cond-mat/0608682#page=6)
gives the xy sign. In physical momentum the coefficient is `−e²ℏ` with measure `d²p/(2πℏ)²`.
-/

namespace QuantumTheory.Transport

/-- Multiplier of the occupied Berry weight `C = ∫ Ω_xy(p) d²p / (2π)`, not necessarily integral. -/
noncomputable def intrinsicHallPrefactor (e hbar : ℝ) : ℝ :=
  -(e ^ 2) * hbar * fullAngleMomentumMeasurePrefactor hbar

/-- The coefficient is `−e²/h`. At `ℏ = 0` this is only a totalized field identity. -/
theorem intrinsicHallPrefactor_eq (e hbar : ℝ) :
    intrinsicHallPrefactor e hbar = -(e ^ 2 / planckConstantFromReduced hbar) := by
  unfold intrinsicHallPrefactor fullAngleMomentumMeasurePrefactor momentumMeasurePrefactor
    planckConstantFromReduced
  by_cases hhbar : hbar = 0
  · simp [hhbar]
  · field_simp [hhbar, Real.pi_ne_zero]

end QuantumTheory.Transport
