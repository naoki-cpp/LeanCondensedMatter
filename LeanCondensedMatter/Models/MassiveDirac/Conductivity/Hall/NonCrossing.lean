import LeanCondensedMatter.Models.MassiveDirac.Conductivity.FiniteBroadeningBornLadderZeroBroadening
import LeanCondensedMatter.Models.MassiveDirac.Conductivity.Hall.FiniteBroadeningBornLadderProjection
import LeanCondensedMatter.Models.MassiveDirac.Conductivity.Hall.Intrinsic.Conductivity
import LeanCondensedMatter.QuantumTheory.PlanckConstant
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

set_option linter.style.header false

/-!
# Non-crossing Hall benchmark for the massive Dirac model

This module owns the standard non-crossing massive-Dirac Hall conductivity benchmark of Ado et al.,
EPL 111, 37004 (2015), Eq. (3), and identifies the sequential zero-broadening then weak-disorder
Hall projection with that closed form. It also proves the algebraic decomposition into the three
non-crossing terms in [Eqs. (12a–c)](https://arxiv.org/pdf/1504.03658#page=4).
The physical comparison assumes `|m| < ε` and `ℏ > 0`.

Tensor completion, the antisymmetric Hall projection, and the conductivity-level weak-disorder limit
remain in `FiniteBroadeningBornLadderProjection`; this module only attaches the external benchmark
normalization `h = 2πℏ` to that result. Neither this decomposition nor the projection classifies
individual microscopic ladder terms or includes the crossed `X/Ψ` contribution.
-/

namespace QuantumTheory.Models.MassiveDirac

noncomputable section

open Filter

theorem hallDenominator_ne_zero {m E : ℝ} (hm : |m| < E) :
    E ^ 2 + 3 * m ^ 2 ≠ 0 := by
  have hE := (abs_nonneg m).trans_lt hm
  positivity

/-- Standard non-crossing massive-Dirac Hall conductivity of Ado et al., EPL 111, 37004 (2015),
Eq. (3), written with `h = 2πℏ`. -/
def nonCrossingHallConductivity (e hbar m probeEnergy : ℝ)
    (_hhbar : hbar ≠ 0) (_hd : probeEnergy ^ 2 + 3 * m ^ 2 ≠ 0) : ℝ :=
  -(4 * e ^ 2 / planckConstantFromReduced hbar) *
    (probeEnergy * m * (probeEnergy ^ 2 + m ^ 2) /
      (probeEnergy ^ 2 + 3 * m ^ 2) ^ 2)

/-- The completed non-crossing Hall benchmark equals the sum of the three closed expressions in
Ado et al., Eq. (12a-c). This is an algebraic regression target; it does not by itself identify the
second and third terms with particular upstream ladder contributions. -/
theorem nonCrossingHallConductivity_eq_ado_eq12_sum
    (e hbar m probeEnergy : ℝ) (hhbar : hbar ≠ 0) (hprobe : probeEnergy ≠ 0) :
    nonCrossingHallConductivity e hbar m probeEnergy hhbar (by positivity) =
      intrinsicHallConductivity e hbar m probeEnergy hhbar +
        (-(e ^ 2 / planckConstantFromReduced hbar) *
          (2 * m * (probeEnergy ^ 2 - m ^ 2) /
            (probeEnergy * (probeEnergy ^ 2 + 3 * m ^ 2)))) +
        (-(e ^ 2 / planckConstantFromReduced hbar) *
          (3 * m * (probeEnergy ^ 2 - m ^ 2) ^ 2 /
            (2 * probeEnergy * (probeEnergy ^ 2 + 3 * m ^ 2) ^ 2))) := by
  have hden : probeEnergy ^ 2 + 3 * m ^ 2 ≠ 0 := by positivity
  rw [intrinsicHallConductivity_eq_massiveDirac _ _ _ _ hhbar hprobe]
  unfold nonCrossingHallConductivity planckConstantFromReduced
  field_simp [hhbar, hprobe, hden, Real.pi_ne_zero]
  ring

namespace FiniteCutoffBornDyson.Hall.ZeroBroadeningWeakDisorder

open QuantumTheory.Transport

/-- The sequential zero-broadening then weak-disorder Hall projection reproduces the Ado
non-crossing conductivity formula. -/
theorem tendsto_hallComponent_nonCrossing
    (e v m probeEnergy hbar pMax : ℝ)
    (hhbar : 0 < hbar)
    (hmetal : |m| < probeEnergy)
    (hcutoff : probeEnergy ^ 2 - m ^ 2 < v ^ 2 * pMax ^ 2) :
    letI : NeZero hbar := ⟨hhbar.ne'⟩
    Tendsto
      (fun W : Set.Ioi (0 : ℝ) =>
        (surfaceBoundary e v m probeEnergy W.1 hbar pMax (show 0 < W.1 from W.2).ne').hallComponent 0 1)
      (Filter.comap Subtype.val (nhdsWithin 0 (Set.Ioi 0)))
      (nhds (((nonCrossingHallConductivity e hbar m probeEnergy hhbar.ne' (hallDenominator_ne_zero hmetal) : ℝ) : ℂ))) := by
  letI : NeZero hbar := ⟨hhbar.ne'⟩
  have h :=
    tendsto_hallComponent
      e v m probeEnergy hbar pMax hhbar hmetal hcutoff
  have hprobe : 0 < probeEnergy := lt_of_le_of_lt (abs_nonneg m) hmetal
  have hden : probeEnergy ^ 2 + 3 * m ^ 2 ≠ 0 := by
    nlinarith [sq_pos_of_ne_zero (ne_of_gt hprobe), sq_nonneg m]
  have htarget :
      (((-2 * e ^ 2 * probeEnergy * m * (probeEnergy ^ 2 + m ^ 2) /
        (Real.pi * hbar * (probeEnergy ^ 2 + 3 * m ^ 2) ^ 2) : ℝ) : ℂ)) =
      (((nonCrossingHallConductivity e hbar m probeEnergy hhbar.ne' (hallDenominator_ne_zero hmetal) : ℝ) : ℂ)) := by
    norm_cast
    unfold nonCrossingHallConductivity planckConstantFromReduced
    field_simp [ne_of_gt hhbar, hden, Real.pi_ne_zero]
    norm_num
    ring
  rw [htarget] at h
  exact h

end FiniteCutoffBornDyson.Hall.ZeroBroadeningWeakDisorder

end

end QuantumTheory.Models.MassiveDirac
