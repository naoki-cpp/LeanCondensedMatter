import LeanCondensedMatter.Transport.Analysis.ContinuumMeasure
import LeanCondensedMatter.Models.MassiveDirac.Conductivity.FiniteBroadeningBornLadderZeroBroadening
import LeanCondensedMatter.Models.MassiveDirac.Conductivity.Longitudinal.Drude
import LeanCondensedMatter.Models.MassiveDirac.Streda.BornLadder.ZeroBroadeningWeakDisorder
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

set_option linter.style.header false

/-!
# Weak-disorder limit of the scaled zero-broadening longitudinal conductivity

This module attaches the existing physical Bastin/Středa normalization to the upstream scaled
zero-broadening momentum-integral limit. The resulting finite coefficient is then identified with
the already-established microscopic Born-RTA benchmark.

The limit is sequential: `η → 0⁺` has already been taken at fixed positive disorder before the
separate `W → 0⁺` limit below. No ultraviolet, thermodynamic, SCBA/Ward, or crossed-diagram limit is
introduced.
-/

namespace QuantumTheory.Models.MassiveDirac

noncomputable section

open Filter QuantumTheory.Transport

namespace FiniteCutoffBornDyson.Longitudinal.ZeroBroadeningWeakDisorder

/-- The disorder-scaled fixed-cutoff zero-broadening Born-Dyson longitudinal conductivity tends to
the finite Drude coefficient. -/
theorem tendsto_disorder_mul_conductivity
    (e v m probeEnergy hbar pMax : ℝ)
    (hhbar : 0 < hbar)
    (hmetal : |m| < probeEnergy)
    (hcutoff : probeEnergy ^ 2 - m ^ 2 < v ^ 2 * pMax ^ 2) :
    letI : NeZero hbar := ⟨hhbar.ne'⟩
    Tendsto
      (fun W : Set.Ioi (0 : ℝ) =>
        (W.1 : ℂ) *
          (surfaceBoundary e v m probeEnergy W.1 hbar pMax (show 0 < W.1 from W.2).ne').component 0 0)
      (Filter.comap Subtype.val (nhdsWithin 0 (Set.Ioi 0)))
      (nhds
        (((e ^ 2 * hbar * v ^ 2 * (probeEnergy ^ 2 - m ^ 2) /
          (Real.pi * (probeEnergy ^ 2 + 3 * m ^ 2)) : ℝ) : ℂ))) := by
  letI : NeZero hbar := ⟨hhbar.ne'⟩
  have hvelocity : v ≠ 0 := velocity_ne_zero_of_cutoff hmetal hcutoff
  letI : NeZero v := ⟨hvelocity⟩
  have hhbarNe : hbar ≠ 0 := ne_of_gt hhbar
  have hmomentum :=
    tendsto_disorder_mul_momentum_integral
      e v m probeEnergy hbar pMax hmetal hcutoff
  have hprobe : 0 < probeEnergy := lt_of_le_of_lt (abs_nonneg m) hmetal
  have hden : probeEnergy ^ 2 + 3 * m ^ 2 ≠ 0 := by
    nlinarith [sq_pos_of_ne_zero (ne_of_gt hprobe), sq_nonneg m]
  have _hd : ((Real.pi * (probeEnergy ^ 2 + m ^ 2 * 3) : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (by positivity)
  have htarget :
      (((bastinStredaConductivityNormalization hbar (momentumMeasurePrefactor hbar) : ℝ) : ℂ)) *
          (2 * ((((-e : ℝ) : ℂ)) * (((v : ℝ) : ℂ))) ^ 2 *
            (((momentumMeasurePrefactor hbar : ℝ) : ℂ))⁻¹ *
            (((probeEnergy ^ 2 - m ^ 2) /
              (probeEnergy ^ 2 + 3 * m ^ 2) : ℝ) : ℂ)) =
        (((e ^ 2 * hbar * v ^ 2 * (probeEnergy ^ 2 - m ^ 2) /
          (Real.pi * (probeEnergy ^ 2 + 3 * m ^ 2)) : ℝ) : ℂ)) := by
    unfold bastinStredaConductivityNormalization
      bastinStredaTraceConductivityPrefactor
      momentumMeasurePrefactor
    push_cast
    field_simp [hhbarNe, hden, Real.pi_ne_zero]
  have hnormalized :=
    hmomentum.const_mul (((bastinStredaConductivityNormalization hbar (momentumMeasurePrefactor hbar) : ℝ) : ℂ))
  rw [htarget] at hnormalized
  simpa [surfaceBoundary, mul_assoc, mul_left_comm, mul_comm] using hnormalized

/-- The scaled Born-Dyson conductivity converges directly to the microscopic Born-RTA scaled
benchmark evaluated at any positive reference disorder strength. -/
theorem tendsto_disorder_mul_conductivity_born_rta
    (e v m probeEnergy hbar pMax referenceDisorderStrength : ℝ)
    (hhbar : 0 < hbar)
    (hdisorder : 0 < referenceDisorderStrength)
    (hmetal : |m| < probeEnergy)
    (hcutoff : probeEnergy ^ 2 - m ^ 2 < v ^ 2 * pMax ^ 2) :
    letI : NeZero hbar := ⟨hhbar.ne'⟩
    have hvelocity : v ≠ 0 := velocity_ne_zero_of_cutoff hmetal hcutoff
    Tendsto
      (fun W : Set.Ioi (0 : ℝ) =>
        (W.1 : ℂ) *
          (surfaceBoundary e v m probeEnergy W.1 hbar pMax (show 0 < W.1 from W.2).ne').component 0 0)
      (Filter.comap Subtype.val (nhdsWithin 0 (Set.Ioi 0)))
      (nhds
        (((referenceDisorderStrength *
          zeroTemperatureRelaxationTimeLongitudinalConductivity
            e hbar v m probeEnergy hvelocity hmetal
            (continuumBornUpperBandPositiveTransportLifetime
              v m probeEnergy referenceDisorderStrength hbar
              hvelocity hhbar hdisorder hmetal) : ℝ) : ℂ))) := by
  letI : NeZero hbar := ⟨hhbar.ne'⟩
  intro hvelocity
  rw [disorderStrength_mul_zeroTemperatureRelaxationTimeLongitudinalConductivity_bornTransportLifetime_eq
    e hbar v m probeEnergy referenceDisorderStrength hvelocity hhbar hdisorder hmetal]
  exact
    tendsto_disorder_mul_conductivity
      e v m probeEnergy hbar pMax hhbar hmetal hcutoff

end FiniteCutoffBornDyson.Longitudinal.ZeroBroadeningWeakDisorder

end

end QuantumTheory.Models.MassiveDirac
