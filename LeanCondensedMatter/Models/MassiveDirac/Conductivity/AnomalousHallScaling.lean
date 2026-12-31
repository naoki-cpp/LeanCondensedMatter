import LeanCondensedMatter.Transport.Core.ConductivityScaling
import LeanCondensedMatter.Models.MassiveDirac.Conductivity.FiniteBroadeningBornLadder
import LeanCondensedMatter.Models.MassiveDirac.Conductivity.FiniteBroadeningBornLadderZeroBroadening
import LeanCondensedMatter.Models.MassiveDirac.Conductivity.FiniteBroadeningBornLadderLongitudinalWeakDisorder
import LeanCondensedMatter.Models.MassiveDirac.Conductivity.Hall.NonCrossing
import LeanCondensedMatter.Models.MassiveDirac.TransportDomain

set_option linter.style.header false

/-!
# Normalized longitudinal/Hall pair for massive-Dirac AHE scaling

The tensor already contains the trace and momentum normalization. The dimensionless
coordinates in units of e²/h are its xx component and antisymmetric Hall projection.
Planar isotropy identifies the latter with the ordered xy component here.
The dispersion is the pure cone, not the fixed-p_z scalar-quadratic model
of Onoda, Sugimoto and Nagaosa ([Eq. (2)](https://arxiv.org/pdf/cond-mat/0605580#page=2)).

The fixed-cutoff regime assumes ℏ ≠ 0. Only the weak-disorder result requires ℏ > 0.
At fixed W > 0, taking η → 0⁺ requires the renormalization bound and nonzero ladder
determinant below. As W → 0⁺ on this boundary, W sxx tends to the normalized Drude
coefficient and sxy tends to the non-crossing term
[Ado et al., Eq. (3)](https://arxiv.org/pdf/1504.03658#page=3).
The crossed contribution and a joint limit in η and W are outside this result.
-/

namespace QuantumTheory.Models.MassiveDirac

noncomputable section

open Filter QuantumTheory.Transport

namespace FixedCutoffMetallicBornRegime

variable (p : FixedCutoffMetallicBornRegime) (e : ℝ) (he : e ≠ 0)

/-- At fixed positive disorder the two normalized coordinates converge as η → 0⁺. -/
theorem tendsto_zeroBroadening
    (hrenorm : finiteCutoffContinuumBornBoundaryRealRenormalization
      p.v p.m p.probeEnergy p.disorderStrength p.hbar p.pMax < 1)
    (hdet : finiteCutoffContinuumBornDysonLadderDeterminantZeroBroadeningBoundary
      p.v p.m p.probeEnergy p.disorderStrength p.hbar p.pMax ≠ 0) :
    Tendsto (fun η : Set.Ioi (0 : ℝ) =>
      ConductivityTensor.dimensionlessPair e p.hbar he
        (FiniteCutoffBornDyson.surfaceTensor e p.v p.m p.probeEnergy η.1 p.disorderStrength
          p.hbar p.pMax (show 0 < η.1 from η.2).ne' p.disorder_pos.le p.cutoff_nonneg))
      atBot (nhds (ConductivityTensor.dimensionlessPair e p.hbar he
        (FiniteCutoffBornDyson.surfaceBoundary e p.v p.m p.probeEnergy p.disorderStrength
          p.hbar p.pMax p.disorder_pos.ne'))) := by
  have entry (i j : Fin 2) :=
    FiniteCutoffBornDyson.tendsto_surfaceTensor_component i j e p hrenorm hdet
  apply ConductivityTensor.tendsto_dimensionlessPair
  · exact entry 0 0
  · exact entry 0 1
  · exact entry 1 0

/-- On the zero-width boundary, W scales only the longitudinal coordinate.
The limits are the Drude coefficient and the non-crossing Hall response in sheet units. -/
theorem tendsto_weakDisorder (hhbar : 0 < p.hbar) :
    let b := fun W : Set.Ioi (0 : ℝ) =>
      ConductivityTensor.dimensionlessPair e p.hbar he
        (FiniteCutoffBornDyson.surfaceBoundary e p.v p.m p.probeEnergy W.1 p.hbar p.pMax
          (show 0 < W.1 from W.2).ne')
    let unit := dimensionlessSheetConductivity e p.hbar he
    Tendsto (fun W : Set.Ioi (0 : ℝ) => ((W.1 : ℂ) * (b W).1, (b W).2))
      (Filter.comap Subtype.val (nhdsWithin 0 (Set.Ioi 0)))
      (nhds (unit ((e ^ 2 * p.hbar * p.v ^ 2 * (p.probeEnergy ^ 2 - p.m ^ 2) /
          (Real.pi * (p.probeEnergy ^ 2 + 3 * p.m ^ 2)) : ℝ) : ℂ),
        unit (nonCrossingHallConductivity e p.hbar p.m p.probeEnergy
          p.hbar_ne_zero (hallDenominator_ne_zero p.metallic) : ℂ))) := by
  intro b unit
  have hxx := FiniteCutoffBornDyson.Longitudinal.ZeroBroadeningWeakDisorder.tendsto_disorder_mul_conductivity
    e p.v p.m p.probeEnergy p.hbar p.pMax p.velocity_ne_zero hhbar p.metallic p.cutoff_shell
  have hxy := FiniteCutoffBornDyson.Hall.ZeroBroadeningWeakDisorder.tendsto_hallComponent_nonCrossing
    e p.v p.m p.probeEnergy p.hbar p.pMax p.velocity_ne_zero hhbar p.metallic p.cutoff_shell
  have scale (w z : ℂ) : unit (w * z) = w * unit z := map_smul unit w z
  have scaled := (unit.continuous.tendsto _).comp hxx
  simp only [Function.comp_def, scale] at scaled
  exact scaled.prodMk_nhds ((unit.continuous.tendsto _).comp hxy)

end FixedCutoffMetallicBornRegime
end

end QuantumTheory.Models.MassiveDirac
