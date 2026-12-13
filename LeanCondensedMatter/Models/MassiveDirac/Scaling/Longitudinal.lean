import LeanCondensedMatter.Models.MassiveDirac.Scaling.Domain
import LeanCondensedMatter.Models.MassiveDirac.Conductivity.Longitudinal.BornRelaxationTime

set_option linter.style.header false

/-!
# Born-RTA longitudinal benchmark for the AHE scaling domain

The microscopic scalar-disorder transport lifetime is fed into the existing zero-temperature RTA
benchmark.  This exposes the Drude `1/W` law and its finite disorder-scaled coefficient in the
same parameter package used by the later Hall and normalized-pair constructions.
-/

namespace QuantumTheory.Models.MassiveDirac

noncomputable section

open QuantumTheory.Transport

open Filter

/-- The zero-temperature Born-RTA longitudinal conductivity at a scaling-domain point. -/
def AheBornRtaParameters.bornRtaLongitudinalConductivity
    (params : AheBornRtaParameters) : ℝ :=
  zeroTemperatureRelaxationTimeLongitudinalConductivity
    params.e params.hbar params.v params.m params.fermiEnergy
    (continuumBornUpperBandPositiveTransportLifetime
      params.v params.m params.fermiEnergy params.disorderStrength params.hbar
      params.velocity_ne_zero params.hbar_pos params.disorder_pos params.metallic)

/-- The finite coefficient left after multiplying the Born-RTA conductivity by `W`. -/
def AheBornRtaParameters.bornRtaLongitudinalCoefficient
    (params : AheBornRtaParameters) : ℝ :=
  params.e ^ 2 * params.hbar * params.v ^ 2 *
      (params.fermiEnergy ^ 2 - params.m ^ 2) /
    (Real.pi * (params.fermiEnergy ^ 2 + 3 * params.m ^ 2))

/-- Multiplication by disorder strength removes the Drude divergence and gives the finite
coefficient used in the weak-disorder scaling limit. -/
theorem AheBornRtaParameters.disorderStrength_mul_bornRtaLongitudinalConductivity_eq
    (params : AheBornRtaParameters) :
    params.disorderStrength * params.bornRtaLongitudinalConductivity =
      params.bornRtaLongitudinalCoefficient := by
  simpa [AheBornRtaParameters.bornRtaLongitudinalConductivity,
    AheBornRtaParameters.bornRtaLongitudinalCoefficient] using
    disorderStrength_mul_zeroTemperatureRelaxationTimeLongitudinalConductivity_bornTransportLifetime_eq
      params.e params.hbar params.v params.m params.fermiEnergy params.disorderStrength
      params.velocity_ne_zero params.hbar_pos params.disorder_pos params.metallic

/-- The longitudinal benchmark is exactly the finite scaling coefficient divided by positive
disorder strength. -/
theorem AheBornRtaParameters.bornRtaLongitudinalConductivity_eq_coefficient_div_disorderStrength
    (params : AheBornRtaParameters) :
    params.bornRtaLongitudinalConductivity =
      params.bornRtaLongitudinalCoefficient / params.disorderStrength := by
  exact zeroTemperatureRelaxationTimeLongitudinalConductivity_bornTransportLifetime_eq
    params.e params.hbar params.v params.m params.fermiEnergy params.disorderStrength
    params.velocity_ne_zero params.hbar_pos params.disorder_pos params.metallic

/-- Pure scaling of the totalized expression; metallicity is needed for its physical
interpretation, not for cancellation along the positive-disorder filter. -/
theorem tendsto_disorderStrength_mul_bornRtaLongitudinalConductivityClosedForm
    (e hbar v m fermiEnergy : ℝ) :
    Tendsto
      (fun disorderStrength : ℝ =>
        disorderStrength *
          bornRtaLongitudinalConductivityClosedForm
            e hbar v m fermiEnergy disorderStrength)
      (nhdsWithin 0 (Set.Ioi 0))
      (nhds
        (e ^ 2 * hbar * v ^ 2 * (fermiEnergy ^ 2 - m ^ 2) /
          (Real.pi * (fermiEnergy ^ 2 + 3 * m ^ 2)))) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with w hw
  exact (mul_div_cancel₀ _ (show 0 < w from hw).ne').symm

end

end QuantumTheory.Models.MassiveDirac
