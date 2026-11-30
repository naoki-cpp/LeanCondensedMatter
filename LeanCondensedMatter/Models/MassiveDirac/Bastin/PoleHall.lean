import LeanCondensedMatter.Models.MassiveDirac.Bastin.Interband
import LeanCondensedMatter.QuantumTheory.TwoBand
import LeanCondensedMatter.Transport.Streda.InterbandPole

set_option linter.style.header false

/-!
# Hall-direction target-centered massive-Dirac Bastin pole factor

The interband spectator consists of the opposite-band resolvent squares and ordered current
blocks. Its Hall specialization uses the generic interband-pole regular factor directly
in target-centered energy coordinates.

Regularity of the generic factor away from the shifted interband gap is already available through
`Transport.Streda.InterbandPole` without a model-specific continuity wrapper.
-/

namespace QuantumTheory.Models.MassiveDirac

noncomputable section

open QuantumTheory.Transport QuantumTheory.TwoBand

/-- The regular Hall interband spectator/current factor written in target-centered coordinates
`(offset, broadening)`. -/
noncomputable def targetCenteredInterbandSpectatorCurrentFactor
    (band : TwoBand) (e v m px py : ℝ) (offsetBroadening : ℝ × ℝ) : ℂ :=
  interbandPoleRegularFactor
    (interbandEnergyGap band v m px py)
    (currentBandBlockTrace 0 1 (oppositeBand band) band e v m px py)
    (currentBandBlockTrace 1 0 (oppositeBand band) band e v m px py)
    offsetBroadening

end

end QuantumTheory.Models.MassiveDirac
