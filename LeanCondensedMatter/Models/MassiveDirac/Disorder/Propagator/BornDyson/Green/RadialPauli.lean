import LeanCondensedMatter.Models.MassiveDirac.Disorder.Propagator.BornDyson.Green.Basic
import Mathlib.Tactic.Ring

set_option linter.style.header false

/-!
# Radial retarded-advanced Pauli coefficient algebra

The on-axis Pauli data and finite-broadening retarded/advanced coefficient
products of the Born-Dyson Green function. These algebraic transport
identities depend on the Green-function core but are not required to
define its matrix or bounded operator.
-/

namespace QuantumTheory.Models.MassiveDirac

noncomputable section

open QuantumTheory.Transport

/-- At fixed finite broadening and cutoff, the radial RA scalar-minus-mass
coefficient product has the common physical Dyson denominator wherever
both spectral propagators are regular. -/
theorem finiteCutoffContinuumBornDysonRadial_ra_scalar_sub_z_product_eq
    (v m p probeEnergy broadening disorderStrength hbar pMax : ℝ) [NeZero hbar]
    (hden : finiteCutoffContinuumBornDysonRetardedAdvancedDenominatorProduct
      v m p probeEnergy broadening disorderStrength hbar pMax ≠ 0) :
    (bornDysonRadialCoefficients .advanced v m p probeEnergy broadening disorderStrength hbar pMax).1 *
      (bornDysonRadialCoefficients .retarded v m p probeEnergy broadening disorderStrength hbar pMax).1 -
      (bornDysonRadialCoefficients .advanced v m p probeEnergy broadening disorderStrength hbar pMax).2 .z *
      (bornDysonRadialCoefficients .retarded v m p probeEnergy broadening disorderStrength hbar pMax).2 .z =
      (finiteCutoffContinuumBornDysonRetardedAdvancedDenominatorProduct
        v m p probeEnergy broadening disorderStrength hbar pMax)⁻¹ *
        (finiteCutoffContinuumBornEffectiveEnergy
            .advanced v m probeEnergy broadening disorderStrength hbar pMax *
          finiteCutoffContinuumBornEffectiveEnergy
            .retarded v m probeEnergy broadening disorderStrength hbar pMax -
          finiteCutoffContinuumBornEffectiveMass
            .advanced v m probeEnergy broadening disorderStrength hbar pMax *
          finiteCutoffContinuumBornEffectiveMass
            .retarded v m probeEnergy broadening disorderStrength hbar pMax) := by
  have hproduct := hden
  rw [finiteCutoffContinuumBornDysonRetardedAdvancedDenominatorProduct] at hproduct
  have _hR := left_ne_zero_of_mul hproduct
  have _hA := right_ne_zero_of_mul hproduct
  simp only [bornDysonRadialCoefficients, diracGreenPauliCoefficients,
    diracGreenReciprocal_of_ne_zero _hR, diracGreenReciprocal_of_ne_zero _hA,
    InternalSpace.pauliAxisComponent,
    finiteCutoffContinuumBornDysonRetardedAdvancedDenominatorProduct,
    mul_inv_rev]
  ring

/-- The radial RA in-plane Pauli product has the same common Dyson
denominator and its numerator is the squared Dirac momentum. -/
theorem finiteCutoffContinuumBornDysonRadial_ra_x_product_eq
    (v m p probeEnergy broadening disorderStrength hbar pMax : ℝ) [NeZero hbar]
    (hden : finiteCutoffContinuumBornDysonRetardedAdvancedDenominatorProduct
      v m p probeEnergy broadening disorderStrength hbar pMax ≠ 0) :
    (bornDysonRadialCoefficients .advanced v m p probeEnergy broadening disorderStrength hbar pMax).2 .x *
      (bornDysonRadialCoefficients .retarded v m p probeEnergy broadening disorderStrength hbar pMax).2 .x =
      (finiteCutoffContinuumBornDysonRetardedAdvancedDenominatorProduct
        v m p probeEnergy broadening disorderStrength hbar pMax)⁻¹ *
        (((v * p : ℝ) : ℂ) ^ 2) := by
  have hproduct := hden
  rw [finiteCutoffContinuumBornDysonRetardedAdvancedDenominatorProduct] at hproduct
  have _hR := left_ne_zero_of_mul hproduct
  have _hA := right_ne_zero_of_mul hproduct
  simp only [bornDysonRadialCoefficients, diracGreenPauliCoefficients,
    diracGreenReciprocal_of_ne_zero _hR, diracGreenReciprocal_of_ne_zero _hA,
    InternalSpace.pauliAxisComponent,
    finiteCutoffContinuumBornDysonRetardedAdvancedDenominatorProduct,
    mul_inv_rev]
  push_cast
  ring

end

end QuantumTheory.Models.MassiveDirac
