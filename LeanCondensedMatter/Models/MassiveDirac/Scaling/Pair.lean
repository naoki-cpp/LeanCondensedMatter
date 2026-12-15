import LeanCondensedMatter.Transport.Core.ConductivityScaling
import LeanCondensedMatter.Models.MassiveDirac.Scaling.Domain
import LeanCondensedMatter.Models.MassiveDirac.Conductivity.Hall.NonCrossing
import LeanCondensedMatter.Models.MassiveDirac.TransportDomain

set_option linter.style.header false

/-!
# Normalized longitudinal/Hall pair for massive-Dirac AHE scaling

This module packages the physically normalized massive-Dirac conductivity tensor into the
dimensionless pair used by the AHE scaling program. The tensor layer remains the unique owner of the
Bastin/Středa trace and continuum-measure normalization. This layer only multiplies the completed
physical conductivity by `h / e²`.

The longitudinal coordinate is the ordered `xx` component. The transverse coordinate is the
antisymmetric Hall projection `hallComponent 0 1`; rotational closure proves that it equals the
ordered `xy` component for the finite-broadening tensor. Broadening and weak-disorder limits remain
sequential. A separate dimensionless scattering width is not required here.
-/

namespace QuantumTheory.Models.MassiveDirac

noncomputable section

open Filter QuantumTheory.Transport

/-- Finite-cutoff, finite-broadening normalized conductivity pair at the disorder strength stored in
`params`. The explicit `broadening` argument is the spectral regulator and is not identified with
the scaling coordinate. -/
def AheScalingParameters.finiteBroadeningPair
    (params : AheScalingParameters) (broadening : ℝ) : DimensionlessConductivityPair :=
  ConductivityTensor.dimensionlessPair params.e params.hbar
    (finiteCutoffContinuumBornDysonRetardedAdvancedDressedSurfaceConductivityTensor
      params.e params.v params.m params.fermiEnergy broadening params.disorderStrength
      params.hbar params.pMax)

/-- Zero-broadening normalized pair as a function of disorder strength. This totalized family is the
boundary used for the subsequent one-sided weak-disorder limit. -/
def AheScalingParameters.zeroBroadeningPairAtDisorder
    (params : AheScalingParameters) (disorderStrength : ℝ) : DimensionlessConductivityPair :=
  ConductivityTensor.dimensionlessPair params.e params.hbar
    (finiteCutoffContinuumBornDysonRetardedAdvancedDressedSurfaceConductivityTensorZeroBroadeningBoundary
      params.e params.v params.m params.fermiEnergy disorderStrength params.hbar params.pMax)

/-- The finite-broadening longitudinal scaling coordinate is the normalized ordered `xx`
conductivity component. -/
@[simp]
theorem AheScalingParameters.finiteBroadeningPair_sxx
    (params : AheScalingParameters) (broadening : ℝ) :
    (params.finiteBroadeningPair broadening).sxx =
      dimensionlessSheetConductivity params.e params.hbar
        ((finiteCutoffContinuumBornDysonRetardedAdvancedDressedSurfaceConductivityTensor
          params.e params.v params.m params.fermiEnergy broadening params.disorderStrength
          params.hbar params.pMax).component 0 0) :=
  rfl

/-- Rotational closure identifies the finite-broadening Hall projection with ordered `xy`, so the
scaling coordinate has an explicit component orientation. -/
theorem AheScalingParameters.finiteBroadeningPair_sxy
    (params : AheScalingParameters) (broadening : ℝ) :
    (params.finiteBroadeningPair broadening).sxy =
      dimensionlessSheetConductivity params.e params.hbar
        ((finiteCutoffContinuumBornDysonRetardedAdvancedDressedSurfaceConductivityTensor
          params.e params.v params.m params.fermiEnergy broadening params.disorderStrength
          params.hbar params.pMax).component 0 1) := by
  unfold AheScalingParameters.finiteBroadeningPair
    ConductivityTensor.dimensionlessPair
  rw [ConductivityTensor.hallComponent_zero_one_eq_of_isPlanarIsotropic
    _ (finiteCutoffContinuumBornDysonRetardedAdvancedDressedSurfaceConductivityTensor_isPlanarIsotropic
      params.e params.v params.m params.fermiEnergy broadening params.disorderStrength
      params.hbar params.pMax)]

/-- The zero-broadening longitudinal scaling coordinate at arbitrary disorder strength is the
normalized ordered `xx` boundary component. -/
@[simp]
theorem AheScalingParameters.zeroBroadeningPairAtDisorder_sxx
    (params : AheScalingParameters) (disorderStrength : ℝ) :
    (params.zeroBroadeningPairAtDisorder disorderStrength).sxx =
      dimensionlessSheetConductivity params.e params.hbar
        ((finiteCutoffContinuumBornDysonRetardedAdvancedDressedSurfaceConductivityTensorZeroBroadeningBoundary
          params.e params.v params.m params.fermiEnergy disorderStrength params.hbar
          params.pMax).component 0 0) :=
  rfl

/-- The zero-broadening Hall scaling coordinate at arbitrary disorder strength is the normalized
ordered `xy` boundary, using the proved Hall projection identity. -/
theorem AheScalingParameters.zeroBroadeningPairAtDisorder_sxy
    (params : AheScalingParameters) (disorderStrength : ℝ) :
    (params.zeroBroadeningPairAtDisorder disorderStrength).sxy =
      dimensionlessSheetConductivity params.e params.hbar
        (finiteCutoffContinuumBornDysonOrderedXYRetardedAdvancedDressedSurfaceConductivityZeroBroadeningBoundary
          params.e params.v params.m params.fermiEnergy disorderStrength params.hbar
          params.pMax) := by
  unfold AheScalingParameters.zeroBroadeningPairAtDisorder
    ConductivityTensor.dimensionlessPair
  rw [ConductivityTensor.hallComponent_zero_one_eq_of_isPlanarIsotropic
    _ (by constructor <;> simp [
      finiteCutoffContinuumBornDysonRetardedAdvancedDressedSurfaceConductivityTensorZeroBroadeningBoundary])]
  rfl

/-- The scaling point supplies the common fixed-cutoff Born-Dyson boundary domain. -/
private def AheScalingParameters.toBornRegime
    (params : AheScalingParameters) : FixedCutoffMetallicBornRegime :=
  FixedCutoffMetallicBornRegime.ofScalarBoundaryData params.v params.m params.fermiEnergy
    params.disorderStrength params.hbar params.pMax params.cutoff_nonneg params.velocity_ne_zero
    (ne_of_gt params.hbar_pos) params.disorder_pos params.metallic params.cutoff_shell

/-- At fixed positive disorder, the normalized longitudinal coordinate converges componentwise to
the zero-broadening boundary. -/
theorem AheScalingParameters.tendsto_finiteBroadeningPair_sxx_broadening_zero
    (params : AheScalingParameters)
    (hrenorm : finiteCutoffContinuumBornBoundaryRealRenormalization
      params.v params.m params.fermiEnergy params.disorderStrength params.hbar params.pMax < 1)
    (hdet : finiteCutoffContinuumBornDysonLadderDeterminantZeroBroadeningBoundary
      params.v params.m params.fermiEnergy params.disorderStrength params.hbar params.pMax ≠ 0) :
    Tendsto
      (fun broadening : ℝ => (params.finiteBroadeningPair broadening).sxx)
      (nhdsWithin 0 (Set.Ioi 0))
      (nhds (params.zeroBroadeningPairAtDisorder params.disorderStrength).sxx) := by
  have h :=
    tendsto_finiteCutoffContinuumBornDysonRetardedAdvancedDressedSurfaceConductivityTensor_component_broadening_zero
      0 0 params.e params.toBornRegime hrenorm hdet
  exact h.const_mul ((planckConstantFromReduced params.hbar / params.e ^ 2 : ℝ) : ℂ)

/-- At fixed positive disorder, the normalized Hall coordinate converges to the Hall projection of
the zero-broadening tensor boundary. -/
theorem AheScalingParameters.tendsto_finiteBroadeningPair_sxy_broadening_zero
    (params : AheScalingParameters)
    (hrenorm : finiteCutoffContinuumBornBoundaryRealRenormalization
      params.v params.m params.fermiEnergy params.disorderStrength params.hbar params.pMax < 1)
    (hdet : finiteCutoffContinuumBornDysonLadderDeterminantZeroBroadeningBoundary
      params.v params.m params.fermiEnergy params.disorderStrength params.hbar params.pMax ≠ 0) :
    Tendsto
      (fun broadening : ℝ => (params.finiteBroadeningPair broadening).sxy)
      (nhdsWithin 0 (Set.Ioi 0))
      (nhds (params.zeroBroadeningPairAtDisorder params.disorderStrength).sxy) := by
  have h :=
    tendsto_finiteCutoffContinuumBornDysonRetardedAdvancedDressedSurfaceConductivityTensor_component_broadening_zero
      0 1 params.e params.toBornRegime hrenorm hdet
  simp only [AheScalingParameters.finiteBroadeningPair_sxy,
    AheScalingParameters.zeroBroadeningPairAtDisorder_sxy]
  exact h.const_mul ((planckConstantFromReduced params.hbar / params.e ^ 2 : ℝ) : ℂ)

/-- The normalized Hall coordinate inherits the existing sequential zero-broadening then
weak-disorder non-crossing limit. No finite-broadening skew contribution is introduced here. -/
theorem AheScalingParameters.tendsto_zeroBroadeningPairAtDisorder_sxy_disorder_zero
    (params : AheScalingParameters) :
    Tendsto
      (fun disorderStrength : ℝ =>
        (params.zeroBroadeningPairAtDisorder disorderStrength).sxy)
      (nhdsWithin 0 (Set.Ioi 0))
      (nhds
        (dimensionlessSheetConductivity params.e params.hbar
          (((nonCrossingHallConductivity
            params.e params.hbar params.m params.fermiEnergy : ℝ) : ℂ)))) := by
  have h :=
    FiniteCutoffBornDyson.Hall.ZeroBroadeningWeakDisorder.tendsto_hallComponent_nonCrossing
      params.e params.v params.m params.fermiEnergy params.hbar params.pMax
      params.velocity_ne_zero params.hbar_pos params.metallic params.cutoff_shell
  exact h.const_mul ((planckConstantFromReduced params.hbar / params.e ^ 2 : ℝ) : ℂ)

end

end QuantumTheory.Models.MassiveDirac
