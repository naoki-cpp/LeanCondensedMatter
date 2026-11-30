import LeanCondensedMatter.Models.MassiveDirac.Bastin.Bands
import LeanCondensedMatter.QuantumTheory.TwoBand
import Mathlib.Topology.Algebra.GroupWithZero

set_option linter.style.header false

/-!
# Pointwise zero-broadening boundary for the massive-Dirac Bastin kernel

The finite-broadening Bastin decomposition is not allowed to be turned into the clean Hall response
by a pointwise substitution `η = 0`.  Away from the discrete band energies, the retarded and
advanced scalar resolvent coefficients approach the same real-energy resolvent, so their spectral
difference vanishes.  Consequently every fixed-energy band block, and hence the complete
projector-expanded Bastin trace, tends pointwise to zero as the broadening tends to zero.

This is the expected distributional boundary: the nonzero clean Hall response is recovered only
after the energy kernel is paired with an occupation and integrated before the zero-broadening
limit.  The present file deliberately proves only the pointwise statement.  It does not interchange
an energy integral with a limit and it does not introduce a delta-distribution identity.
-/

namespace QuantumTheory.Models.MassiveDirac

open QuantumTheory.TwoBand

noncomputable section

open Filter QuantumTheory.Transport

/-- Away from the Dirac degeneracy and away from both band energies, the full projector-expanded
Bastin trace tends pointwise to zero as `η → 0`. -/
theorem tendsto_projectorBastinTraceIntegrand_zero
    (e v m px py probeEnergy : ℝ)
    (hE : energy v m px py ≠ 0)
    (hlower : probeEnergy ≠ bandEnergy .lower v m px py)
    (hupper : probeEnergy ≠ bandEnergy .upper v m px py) :
    Tendsto
      (fun broadening : ℝ =>
        projectorBastinTraceIntegrand e v m px py probeEnergy broadening)
      (nhds 0) (nhds 0) := by
  have havoid (band : TwoBand) : probeEnergy ≠ bandEnergy band v m px py := by
    cases band <;> assumption
  have hsum : Tendsto
      (fun broadening : ℝ =>
        ∑ source : TwoBand, ∑ target : TwoBand,
          bastinBandPairContribution 0 1 source target e v m px py probeEnergy broadening)
      (nhds 0) (nhds 0) := by
    simpa only [bastinBandPairContribution, Finset.sum_const_zero] using
      (tendsto_finsetSum Finset.univ (fun (source : TwoBand) _ =>
        tendsto_finsetSum Finset.univ (fun (target : TwoBand) _ =>
          tendsto_scalarBastinBandPairContribution_zero
            (bandEnergy source v m px py) (bandEnergy target v m px py) probeEnergy
            (currentBandBlockTrace 0 1 source target e v m px py)
            (currentBandBlockTrace 1 0 source target e v m px py)
            (havoid source) (havoid target))))
  refine hsum.congr' ?_
  filter_upwards with broadening
  exact (projectorBastinTraceIntegrand_eq_band_sum
    e v m px py probeEnergy broadening hE).symm

end

end QuantumTheory.Models.MassiveDirac
