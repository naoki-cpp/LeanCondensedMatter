import LeanCondensedMatter.Models.MassiveDirac.Bastin.Interband
import LeanCondensedMatter.QuantumTheory.TwoBand
import LeanCondensedMatter.Transport.Streda.InterbandPole
import Mathlib.Tactic.Ring

set_option linter.style.header false

/-!
# Fixed-window interband Bastin-pair extraction in the massive Dirac model

The target-centered regular-factor integral is shared by the pair factorization and radial
estimates. The concrete ordered band pair is identified with the generic isolated interband Bastin
pole, whose fixed-window zero-broadening limit is provided by `Transport.Streda.InterbandPole`.

The result remains pointwise in momentum. No momentum integration or momentum-limit interchange is
performed here.
-/

namespace QuantumTheory.Models.MassiveDirac

noncomputable section

open QuantumTheory.Transport QuantumTheory.TwoBand

open Filter QuantumTheory.Transport

/-- Lorentzian-weighted target-centered integral of the regular interband spectator/current factor. -/
noncomputable def targetCenteredInterbandSpectatorCurrentPoleIntegral
    (band : TwoBand) (e v m px py radius broadening : ℝ) : ℂ :=
  ∫ offset in -radius..radius,
    (Lorentzian.spectralKernel offset broadening : ℂ) *
      targetCenteredInterbandSpectatorCurrentFactor
        band e v m px py (offset, broadening)

/-- Fixed target-centered energy-window integral of the interband Bastin Hall pair whose source is
the opposite band and whose target is `band`. -/
noncomputable def targetCenteredInterbandBastinPairIntegral
    (band : TwoBand) (e v m px py radius broadening : ℝ) : ℂ :=
  ∫ offset in -radius..radius,
    bastinBandPairContribution 0 1 (oppositeBand band) band e v m px py
      (bandEnergy band v m px py + offset) broadening

/-- For nonzero broadening, the integrated opposite-source Bastin pair is exactly `-2 i` times the
regular-factor pole integral. -/
theorem targetCenteredInterbandBastinPairIntegral_eq_neg_two_i_mul_poleIntegral
    (band : TwoBand) (e v m px py radius broadening : ℝ)
    (hbroadening : broadening ≠ 0) :
    targetCenteredInterbandBastinPairIntegral
        band e v m px py radius broadening =
      (-2 * Complex.I) *
        targetCenteredInterbandSpectatorCurrentPoleIntegral
          band e v m px py radius broadening := by
  simpa only [targetCenteredInterbandBastinPairIntegral,
    targetCenteredInterbandSpectatorCurrentPoleIntegral, bastinBandPairContribution,
    targetCenteredInterbandSpectatorCurrentFactor, interbandEnergyGap, one_mul] using
    (integral_weighted_scalarBastinBandPairContribution_targetCentered
      (bandEnergy (oppositeBand band) v m px py) (bandEnergy band v m px py)
      radius broadening (currentBandBlockTrace 0 1 (oppositeBand band) band e v m px py)
      (currentBandBlockTrace 1 0 (oppositeBand band) band e v m px py)
      (fun _ => 1) hbroadening)

/-- At nonzero broadening, the concrete massive-Dirac pair integral is the generic isolated
interband Bastin pole integral. -/
theorem targetCenteredInterbandBastinPairIntegral_eq_interbandBastinPoleIntegral
    (band : TwoBand) (e v m px py radius broadening : ℝ)
    (hbroadening : broadening ≠ 0) :
    targetCenteredInterbandBastinPairIntegral
        band e v m px py radius broadening =
      interbandBastinPoleIntegral
        (interbandEnergyGap band v m px py)
        (currentBandBlockTrace 0 1 (oppositeBand band) band e v m px py)
        (currentBandBlockTrace 1 0 (oppositeBand band) band e v m px py)
        radius broadening := by
  rw [targetCenteredInterbandBastinPairIntegral_eq_neg_two_i_mul_poleIntegral
    band e v m px py radius broadening hbroadening]
  simp only [interbandBastinPoleIntegral, targetCenteredInterbandSpectatorCurrentPoleIntegral,
    interbandPoleRegularFactorIntegral,
    targetCenteredInterbandSpectatorCurrentFactor]

end

end QuantumTheory.Models.MassiveDirac
