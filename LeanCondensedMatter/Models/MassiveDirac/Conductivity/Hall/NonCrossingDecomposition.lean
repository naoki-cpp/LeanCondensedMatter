import LeanCondensedMatter.QuantumTheory.PlanckConstant
import LeanCondensedMatter.Models.MassiveDirac.Conductivity.Hall.NonCrossing
import LeanCondensedMatter.Models.MassiveDirac.Conductivity.Hall.Intrinsic.Conductivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

set_option linter.style.header false

/-!
# Non-crossing Hall decomposition benchmark

This module records the closed-form decomposition of the completed massive-Dirac non-crossing Hall
benchmark into the three terms of Ado et al., EPL 111, 37004 (2015), Eqs. (3), (12a–c).
The occupation-derived `intrinsicHallConductivity_eq_massiveDirac` gives Eq. (12a):
`−(e²/2h)(m/ε)`. Comparing with the metallic limit requires `|m| < ε` and `ℏ > 0`.

These are theorem-level benchmark identities only. In particular, this file does not introduce
primitive side-jump or skew-scattering definitions and does not classify an upstream ladder term by
mechanism name. Those identifications require separate provenance theorems from the concrete
non-crossing derivation.
-/

namespace QuantumTheory.Models.MassiveDirac

noncomputable section

/-- The completed non-crossing Hall benchmark equals the sum of the three closed expressions in
Ado et al., Eq. (12a-c). This is an algebraic regression target; it does not by itself identify the
second and third terms with particular upstream ladder contributions. -/
theorem nonCrossingHallConductivity_eq_ado_eq12_sum
    (e hbar m probeEnergy : ℝ) (hhbar : hbar ≠ 0) (hprobe : probeEnergy ≠ 0) :
    nonCrossingHallConductivity e hbar m probeEnergy =
      intrinsicHallConductivity e hbar m probeEnergy +
        (-(e ^ 2 / planckConstantFromReduced hbar) *
          (2 * m * (probeEnergy ^ 2 - m ^ 2) /
            (probeEnergy * (probeEnergy ^ 2 + 3 * m ^ 2)))) +
        (-(e ^ 2 / planckConstantFromReduced hbar) *
          (3 * m * (probeEnergy ^ 2 - m ^ 2) ^ 2 /
            (2 * probeEnergy * (probeEnergy ^ 2 + 3 * m ^ 2) ^ 2))) := by
  have hden : probeEnergy ^ 2 + 3 * m ^ 2 ≠ 0 := by positivity
  rw [intrinsicHallConductivity_eq_massiveDirac]
  unfold nonCrossingHallConductivity planckConstantFromReduced
  field_simp [hhbar, hprobe, hden, Real.pi_ne_zero]
  ring

end

end QuantumTheory.Models.MassiveDirac
