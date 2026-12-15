import Mathlib.Basic.Real.Basic

set_option linter.style.header false

/-!
# Domain for the massive-Dirac anomalous-Hall scaling problem

This module packages the model-specific parameter domain used for anomalous-Hall scaling statements
without adding those assumptions to the generic `Transport` API. Dimensionless conductivity and scattering ratios belong to
`Transport.Core.ConductivityScaling`.

No scaling law is asserted here. In particular, the ultraviolet cutoff condition records the
metallic shell used by the finite-cutoff formulas.
-/

namespace QuantumTheory.Models.MassiveDirac

noncomputable section

/-- Minimal physical domain for the Born-RTA longitudinal benchmark.

This point intentionally has no ultraviolet cutoff or scaling-coordinate data. -/
structure AheBornRtaParameters where
  /-- Electric charge parameter retained for the transport normalization interface. -/
  e : ℝ
  /-- Reduced Planck constant used by the Massive-Dirac transport formulas. -/
  hbar : ℝ
  /-- Dirac velocity parameter. -/
  v : ℝ
  /-- Massive-Dirac gap/mass parameter. -/
  m : ℝ
  /-- Fermi energy in the strict metallic regime. -/
  fermiEnergy : ℝ
  /-- Positive scalar-disorder strength `W`. -/
  disorderStrength : ℝ
  hbar_pos : 0 < hbar
  velocity_ne_zero : v ≠ 0
  metallic : |m| < fermiEnergy
  disorder_pos : 0 < disorderStrength

/-- Parameters and domain conditions for a finite-cutoff Massive-Dirac AHE observable. -/
structure AheScalingParameters extends AheBornRtaParameters where
  /-- Ultraviolet radial momentum cutoff. -/
  pMax : ℝ
  cutoff_nonneg : 0 ≤ pMax
  cutoff_shell : fermiEnergy ^ 2 - m ^ 2 < v ^ 2 * pMax ^ 2
  charge_ne_zero : e ≠ 0

end

end QuantumTheory.Models.MassiveDirac
