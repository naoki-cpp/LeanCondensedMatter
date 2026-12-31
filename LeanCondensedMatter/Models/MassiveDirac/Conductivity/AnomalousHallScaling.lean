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

At fixed W > 0, taking η → 0⁺ requires the renormalization bound and nonzero ladder
determinant below. As W → 0⁺ on this boundary, W sxx tends to the normalized Drude
coefficient and sxy tends to the non-crossing term
[Ado et al., Eq. (3)](https://arxiv.org/pdf/1504.03658#page=3).
The crossed contribution and a joint limit in η and W are outside this result.
-/

namespace QuantumTheory.Models.MassiveDirac

noncomputable section

open Filter QuantumTheory.Transport

/-- Anomalous Hall scaling at a metallic Fermi energy (`probeEnergy`).
The fixed-cutoff Born regime supplies the shell and disorder conditions;
normalization in units of `e²/h` additionally requires nonzero charge and positive ℏ. -/
structure AheScalingParameters extends FixedCutoffMetallicBornRegime where
  /-- Electric charge in the sheet conductance unit `e²/h`. -/
  e : ℝ
  charge_ne_zero : e ≠ 0
  hbar_pos : 0 < hbar
  hbar_ne_zero := hbar_pos.ne'

namespace AheScalingParameters

variable (p : AheScalingParameters)

/-- Normalized response at spectral width η and the fixed disorder strength in p. -/
def finiteBroadeningPair (η : Set.Ioi (0 : ℝ)) : DimensionlessConductivityPair :=
  ConductivityTensor.dimensionlessPair p.e p.hbar p.charge_ne_zero
    (FiniteCutoffBornDyson.surfaceTensor
      p.e p.v p.m p.probeEnergy η.1 p.disorderStrength p.hbar p.pMax
        (show 0 < η.1 from η.2).ne' p.disorder_pos.le p.cutoff_nonneg)

/-- Normalized zero-width boundary at nonzero disorder strength W. -/
def zeroBroadeningPairAtDisorder (W : ℝ) (hW : W ≠ 0) : DimensionlessConductivityPair :=
  ConductivityTensor.dimensionlessPair p.e p.hbar p.charge_ne_zero
    (FiniteCutoffBornDyson.surfaceBoundary
      p.e p.v p.m p.probeEnergy W p.hbar p.pMax hW)

/-- The longitudinal coordinate is the normalized xx entry. -/
@[simp] theorem finiteBroadeningPair_sxx (η : Set.Ioi (0 : ℝ)) :
    (p.finiteBroadeningPair η).sxx = dimensionlessSheetConductivity p.e p.hbar p.charge_ne_zero
      ((FiniteCutoffBornDyson.surfaceTensor
        p.e p.v p.m p.probeEnergy η.1 p.disorderStrength p.hbar p.pMax
        (show 0 < η.1 from η.2).ne' p.disorder_pos.le p.cutoff_nonneg).component 0 0) := rfl

/-- Planar isotropy identifies the Hall projection with ordered xy. -/
theorem finiteBroadeningPair_sxy (η : Set.Ioi (0 : ℝ)) :
    (p.finiteBroadeningPair η).sxy = dimensionlessSheetConductivity p.e p.hbar p.charge_ne_zero
      ((FiniteCutoffBornDyson.surfaceTensor
        p.e p.v p.m p.probeEnergy η.1 p.disorderStrength p.hbar p.pMax
        (show 0 < η.1 from η.2).ne' p.disorder_pos.le p.cutoff_nonneg).component 0 1) := by
  unfold finiteBroadeningPair ConductivityTensor.dimensionlessPair
  rw [ConductivityTensor.hallComponent_zero_one_eq_of_isPlanarIsotropic
    _ (FiniteCutoffBornDyson.surfaceTensor_isPlanarIsotropic
      p.e p.v p.m p.probeEnergy η.1 p.disorderStrength p.hbar p.pMax
        (show 0 < η.1 from η.2).ne' p.disorder_pos.le p.cutoff_nonneg)]

/-- The longitudinal boundary is the normalized xx entry at W. -/
@[simp] theorem zeroBroadeningPairAtDisorder_sxx (W : ℝ) (hW : W ≠ 0) :
    (p.zeroBroadeningPairAtDisorder W hW).sxx = dimensionlessSheetConductivity p.e p.hbar p.charge_ne_zero
      ((FiniteCutoffBornDyson.surfaceBoundary
        p.e p.v p.m p.probeEnergy W p.hbar p.pMax hW).component 0 0) := rfl

/-- The Hall boundary has the same xy orientation as the finite-width response. -/
theorem zeroBroadeningPairAtDisorder_sxy (W : ℝ) (hW : W ≠ 0) :
    (p.zeroBroadeningPairAtDisorder W hW).sxy = dimensionlessSheetConductivity p.e p.hbar p.charge_ne_zero
      ((FiniteCutoffBornDyson.surfaceBoundary
        p.e p.v p.m p.probeEnergy W p.hbar p.pMax hW).component 0 1) := by
  unfold zeroBroadeningPairAtDisorder ConductivityTensor.dimensionlessPair
  rw [ConductivityTensor.hallComponent_zero_one_eq_of_isPlanarIsotropic
    _ (by constructor <;> simp [FiniteCutoffBornDyson.surfaceBoundary])]

/-- At fixed positive disorder the two normalized coordinates converge as η → 0⁺. -/
theorem tendsto_zeroBroadening
    (hrenorm : finiteCutoffContinuumBornBoundaryRealRenormalization
      p.v p.m p.probeEnergy p.disorderStrength p.hbar p.pMax < 1)
    (hdet : finiteCutoffContinuumBornDysonLadderDeterminantZeroBroadeningBoundary
      p.v p.m p.probeEnergy p.disorderStrength p.hbar p.pMax ≠ 0) :
    let b := p.zeroBroadeningPairAtDisorder p.disorderStrength p.disorder_pos.ne'
    Tendsto (fun η => ((p.finiteBroadeningPair η).sxx, (p.finiteBroadeningPair η).sxy))
      atBot (nhds (b.sxx, b.sxy)) := by
  dsimp only
  have entry (j : Fin 2) := ((dimensionlessSheetConductivity p.e p.hbar p.charge_ne_zero).continuous.tendsto _).comp
    (FiniteCutoffBornDyson.tendsto_surfaceTensor_component
      0 j p.e p.toFixedCutoffMetallicBornRegime hrenorm hdet)
  simp only [finiteBroadeningPair_sxy, zeroBroadeningPairAtDisorder_sxy]
  exact (entry 0).prodMk_nhds (entry 1)

/-- On the zero-width boundary, W scales only the longitudinal coordinate.
The limits are the Drude coefficient and the non-crossing Hall response in sheet units. -/
theorem tendsto_weakDisorder :
    let b := fun W : Set.Ioi (0 : ℝ) =>
      p.zeroBroadeningPairAtDisorder W.1 (show 0 < W.1 from W.2).ne'
    let unit := dimensionlessSheetConductivity p.e p.hbar p.charge_ne_zero
    Tendsto (fun W : Set.Ioi (0 : ℝ) => ((W.1 : ℂ) * (b W).sxx, (b W).sxy))
      (Filter.comap Subtype.val (nhdsWithin 0 (Set.Ioi 0)))
      (nhds (unit ((p.e ^ 2 * p.hbar * p.v ^ 2 * (p.probeEnergy ^ 2 - p.m ^ 2) /
          (Real.pi * (p.probeEnergy ^ 2 + 3 * p.m ^ 2)) : ℝ) : ℂ),
        unit (nonCrossingHallConductivity p.e p.hbar p.m p.probeEnergy
          p.hbar_ne_zero (hallDenominator_ne_zero p.metallic) : ℂ))) := by
  intro b unit
  have hxx := FiniteCutoffBornDyson.Longitudinal.ZeroBroadeningWeakDisorder.tendsto_disorder_mul_conductivity
    p.e p.v p.m p.probeEnergy p.hbar p.pMax p.velocity_ne_zero p.hbar_pos p.metallic p.cutoff_shell
  have hxy := FiniteCutoffBornDyson.Hall.ZeroBroadeningWeakDisorder.tendsto_hallComponent_nonCrossing
    p.e p.v p.m p.probeEnergy p.hbar p.pMax p.velocity_ne_zero p.hbar_pos p.metallic p.cutoff_shell
  have scale (w z : ℂ) : unit (w * z) = w * unit z := map_smul unit w z
  have scaled := (unit.continuous.tendsto _).comp hxx
  simp only [Function.comp_def, scale] at scaled
  exact scaled.prodMk_nhds ((unit.continuous.tendsto _).comp hxy)

end AheScalingParameters
end

end QuantumTheory.Models.MassiveDirac
