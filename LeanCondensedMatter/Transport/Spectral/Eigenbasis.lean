import LeanCondensedMatter.QuantumTheory.LinearResponse.Lehmann.Eigenbasis.Data
import LeanCondensedMatter.Transport.Resolvent.Spectral

set_option linter.style.header false

/-!
# Eigenbasis spectral adapter for regulated resolvents

This module is the neutral seam between generic signed-regulator resolvent algebra and supplied
eigenbasis Lehmann response data. It is shared by Kubo–Bastin and Středa consumers so neither
response representation owns or duplicates the basis-action proof.

The arbitrary-regulator eigenvector action remains in `Transport.Resolvent.Spectral`; only results
whose statements require `EnergyEigenbasisLehmannData` live here.
-/

namespace QuantumTheory
namespace Transport

open QuantumTheory.LinearResponse

noncomputable section

variable {H ι : Type*}
variable [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

variable
  (system : BoundedFreeSystem H)
  (data : EnergyEigenbasisLehmannData system ι)

/-- A resolvent with arbitrary nonzero signed regulator acts diagonally on the supplied eigenbasis
energy basis. -/
theorem resolvent_spectralParameterOfRegulator_apply_energyEigenbasis_at_energy
    (energy regulator : ℝ) (hregulator : regulator ≠ 0) (n : ι) :
    resolvent system.hamiltonian.1 (spectralParameterOfRegulator energy regulator)
        (data.basis n) =
      (spectralParameterOfRegulator energy regulator - (data.energy n : ℂ))⁻¹ • data.basis n := by
  exact resolvent_spectralParameterOfRegulator_apply_eigenvector
    system.hamiltonian.1 system.hamiltonian.2
    (data.hamiltonian_apply_basis n) energy regulator hregulator

end
end Transport
end QuantumTheory
