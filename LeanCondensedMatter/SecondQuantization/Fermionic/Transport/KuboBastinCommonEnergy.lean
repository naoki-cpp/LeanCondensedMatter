import LeanCondensedMatter.SecondQuantization.Fermionic.Transport.KuboBastinSpectral
import LeanCondensedMatter.Transport.KuboBastin.CommonEnergy

set_option linter.style.header false

/-!
# Fermionic common-energy Kubo–Bastin conductivity

This module specializes the generic common-energy Kubo–Bastin construction to finite-lattice
directional charge currents, including the Peierls contact contribution and finite-volume
conductivity normalization.

The resulting conductivity uses a finite full-energy representation at fixed broadening. No smooth Středa
representation, zero-broadening or DC limit, disorder average, trace per unit volume, or
thermodynamic-limit claim is made here.
-/

namespace SecondQuantization.Fermionic.Transport

open SecondQuantization.Fermionic.Lattice
open MeasureTheory QuantumTheory.LinearResponse QuantumTheory.Transport

noncomputable section

variable {Site ι E : Type*}
variable [Fintype Site] [Fintype ι]
variable [LinearOrder Site]
variable [AddCommGroup E] [Module ℝ E]

/-- The common-energy-kernel conductivity with contact and finite-volume normalization. -/
noncomputable def finiteKuboBastinCommonEnergyDirectionalConductivity
    (convention : QuantumTheory.Transport.PositiveVolume)
    (system : BoundedFreeSystem (FiniteLatticeHilbertFock Site))
    (data : EnergyEigenbasisLehmannData system ι)
    (interpolation : EigenbasisOccupationInterpolation system data)
    (geometry : LatticeGeometry Site E) (direction : E →ₗ[ℝ] ℝ)
    (K : LocallyFiniteOperator ℂ Site) (q omega eta : ℝ) : ℂ :=
  finiteKuboBastinCommonEnergyChannelResponse system data interpolation
      (boundedProperCurrentDirectionalResponseChannel geometry direction direction K
          system.hbar q ((q : ℂ) • 1) 1)
      omega eta *
    finiteVolumeConductivityNormalization convention omega eta

/-- The finite spectral conductivity equals its common-energy representation, without introducing
an artificial ordinary-trace carrier. -/
theorem finiteKuboBastinSpectralDirectionalConductivity_eq_commonEnergy
    (convention : QuantumTheory.Transport.PositiveVolume)
    (system : BoundedFreeSystem (FiniteLatticeHilbertFock Site))
    (data : EnergyEigenbasisLehmannData system ι)
    (interpolation : EigenbasisOccupationInterpolation system data)
    (geometry : LatticeGeometry Site E) (direction : E →ₗ[ℝ] ℝ)
    (K : LocallyFiniteOperator ℂ Site) (q omega eta : ℝ) :
    finiteKuboBastinSpectralDirectionalConductivity
        system data geometry direction K q omega eta convention =
      finiteKuboBastinCommonEnergyDirectionalConductivity
        convention system data interpolation geometry direction K q omega eta := by
  unfold finiteKuboBastinSpectralDirectionalConductivity
    finiteKuboBastinCommonEnergyDirectionalConductivity
  exact congrArg
    (fun response : ℂ =>
      response * finiteVolumeConductivityNormalization convention omega eta)
    (finiteKuboBastinSpectralChannelResponse_eq_commonEnergy
      system data interpolation
      (boundedProperCurrentDirectionalResponseChannel geometry direction direction K
          system.hbar q ((q : ℂ) • 1) 1)
      omega eta)

end

end SecondQuantization.Fermionic.Transport
