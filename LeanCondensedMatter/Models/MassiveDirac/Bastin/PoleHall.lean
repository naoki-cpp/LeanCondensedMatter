import LeanCondensedMatter.Models.MassiveDirac.Bastin.Interband
import LeanCondensedMatter.QuantumTheory.TwoBand
import LeanCondensedMatter.Transport.Streda.InterbandPole

set_option linter.style.header false

/-!
# Hall-direction target-centered massive-Dirac Bastin pole factor

The interband spectator consists of the opposite-band resolvent squares and ordered current
blocks. Its Hall specialization in target-centered energy coordinates is identified with the
generic interband-pole regular factor.

Regularity of the generic factor away from the shifted interband gap is already available through
`Transport.Streda.InterbandPole` without a model-specific continuity wrapper.
-/

namespace QuantumTheory.Models.MassiveDirac

noncomputable section

open QuantumTheory.Transport QuantumTheory.TwoBand

/-- The regular current factor multiplying the target-band Lorentzian pole in an interband Bastin
pair for an ordered current-direction pair `(μ,ν)`. The source band is fixed to the opposite band. -/
noncomputable def interbandSpectatorCurrentFactor
    (μ ν : Fin 2) (band : TwoBand) (e v m px py probeEnergy broadening : ℝ) : ℂ :=
  let r := scalarResolventCoefficient
    (retardedSpectralParameter probeEnergy broadening)
    (bandEnergy (oppositeBand band) v m px py)
  let a := scalarResolventCoefficient
    (advancedSpectralParameter probeEnergy broadening)
    (bandEnergy (oppositeBand band) v m px py)
  r ^ 2 * currentBandBlockTrace μ ν (oppositeBand band) band e v m px py -
    a ^ 2 * currentBandBlockTrace ν μ (oppositeBand band) band e v m px py

/-- The regular Hall interband spectator/current factor written in target-centered coordinates
`(offset, broadening)`. -/
noncomputable def targetCenteredInterbandSpectatorCurrentFactor
    (band : TwoBand) (e v m px py : ℝ) (offsetBroadening : ℝ × ℝ) : ℂ :=
  interbandSpectatorCurrentFactor 0 1 band e v m px py
    (bandEnergy band v m px py + offsetBroadening.1) offsetBroadening.2

/-- The model-specific target-centered spectator is exactly the generic isolated interband-pole
regular factor with the massive-Dirac gap and ordered Hall current blocks supplied. -/
theorem targetCenteredInterbandSpectatorCurrentFactor_eq_interbandPoleRegularFactor
    (band : TwoBand) (e v m px py : ℝ) (p : ℝ × ℝ) :
    targetCenteredInterbandSpectatorCurrentFactor band e v m px py p =
      interbandPoleRegularFactor
        (interbandEnergyGap band v m px py)
        (currentBandBlockTrace 0 1 (oppositeBand band) band e v m px py)
        (currentBandBlockTrace 1 0 (oppositeBand band) band e v m px py)
        p := by
  unfold targetCenteredInterbandSpectatorCurrentFactor
    interbandSpectatorCurrentFactor interbandPoleRegularFactor
  dsimp
  simp only [retardedSpectralParameter, advancedSpectralParameter,
    scalarResolventCoefficient_targetCentered, interbandEnergyGap]

end

end QuantumTheory.Models.MassiveDirac
