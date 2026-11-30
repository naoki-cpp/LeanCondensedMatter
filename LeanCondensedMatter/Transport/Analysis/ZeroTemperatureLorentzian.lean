import LeanCondensedMatter.Analysis.Lorentzian.Threshold
import LeanCondensedMatter.QuantumTheory.Occupation.ZeroTemperature

set_option linter.style.header false

/-!
# Zero-temperature Lorentzian Fermi-edge analysis

The strict-threshold Lorentzian limit specializes to the zero-temperature Fermi step.
-/

namespace QuantumTheory.Transport

open Filter MeasureTheory

/-- An isolated pole has its strict-threshold Lorentzian weight in a positive symmetric
energy window at zero temperature. -/
theorem tendsto_zeroTemperatureOccupation_lorentzian_finite_window
    (center fermiEnergy radius : ℝ) (hradius : 0 < radius) :
    Tendsto
      (fun broadening : ℝ =>
        ∫ energy in center - radius..center + radius,
          zeroTemperatureOccupation fermiEnergy energy *
            Lorentzian.spectralKernel (energy - center) broadening)
      (nhdsWithin 0 (Set.Ioi 0))
      (nhds (Lorentzian.strictThresholdPoleWeight fermiEnergy center)) :=
  Lorentzian.tendsto_strictThreshold_spectralKernel_finite_window center fermiEnergy radius hradius

end QuantumTheory.Transport
