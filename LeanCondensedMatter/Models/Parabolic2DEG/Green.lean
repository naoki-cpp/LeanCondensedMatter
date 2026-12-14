import LeanCondensedMatter.Models.Parabolic2DEG.Model
import LeanCondensedMatter.Transport.Core.FiniteResponseParameters
import LeanCondensedMatter.Transport.Resolvent.Basic
import Mathlib.Tactic.FunProp

set_option linter.style.header false

/-!
# Finite-broadening Green functions for the parabolic 2DEG

The clean one-band Hamiltonian and velocity are owned by `Model`; the shared finite-response
parameter bundle is defined here, while charge-current vertices live in `Response`.
This module supplies the model-specific scalar and bounded-operator Green functions through the
generic signed spectral resolvent. Finite positive broadening and probe energy remain explicit.
-/

namespace QuantumTheory.Models.Parabolic2DEG

noncomputable section

open QuantumTheory.Transport

/-- Clean Hamiltonian parameters together with the common finite continuum response data. -/
structure Parameters extends HamiltonianParameters, QuantumTheory.Transport.FiniteResponseParameters

/-- Retain only the clean Hamiltonian data. -/
instance : Coe Parameters HamiltonianParameters where
  coe params := params.toHamiltonianParameters

/-- Regular finite-response parameters, including positive effective mass. -/
structure Parameters.IsRegular (params : Parameters) : Prop
    extends QuantumTheory.Transport.FiniteResponseParameters.IsRegular params.toFiniteResponseParameters where
  effectiveMass_pos : 0 < params.effectiveMass

/-- Scalar denominator of the side-indexed one-band Green function. -/
def greenDenominator
    (side : SpectralSide) (params : Parameters) (px py : ℝ) : ℂ :=
  spectralParameter side params.chemicalPotential params.broadening -
    ((bandEnergy params px py : ℝ) : ℂ)

/-- Scalar one-band Green function `Gˢ = (zˢ - ε(p))⁻¹`. -/
def greenScalar
    (side : SpectralSide) (params : Parameters) (px py : ℝ) : ℂ :=
  (greenDenominator side params px py)⁻¹

/-- Canonical operator-valued Green function through the common transport resolvent boundary. -/
noncomputable def greenOperator
    (side : SpectralSide) (params : Parameters) (px py : ℝ) :
    BandHilbert →L[ℂ] BandHilbert :=
  spectralResolvent side (hamiltonianOperator params px py)
    params.chemicalPotential params.broadening

/-- Finite nonzero broadening keeps the scalar Green denominator away from zero. -/
theorem greenDenominator_ne_zero
    (side : SpectralSide) (params : Parameters) (px py : ℝ)
    (hbroadening : params.broadening ≠ 0) :
    greenDenominator side params px py ≠ 0 := by
  simpa [greenDenominator, spectralParameter] using
    spectralParameterOfRegulator_sub_real_ne_zero
      params.chemicalPotential (side.regulator params.broadening)
      (bandEnergy params px py) (side.regulator_ne_zero hbroadening)

/-- Operator/scalar Green bridge for the one-band model. -/
theorem greenOperator_eq_greenScalar_smul_id
    (side : SpectralSide) (params : Parameters) (px py : ℝ)
    (hbroadening : params.broadening ≠ 0) :
    greenOperator side params px py =
      greenScalar side params px py • (1 : BandHilbert →L[ℂ] BandHilbert) := by
  have hunit := isUnit_iff_ne_zero.mpr (greenDenominator_ne_zero side params px py hbroadening)
  simpa only [greenOperator, spectralResolvent, resolvent, hamiltonianOperator, greenScalar,
    greenDenominator, Ring.inverse_eq_inv, map_sub, Algebra.algebraMap_eq_smul_one] using
    (hunit.map_ringInverse (algebraMap ℂ (BandHilbert →L[ℂ] BandHilbert))).symm

/-- The radial scalar Green function is continuous at every finite nonzero broadening. -/
theorem continuous_greenScalar_radial
    (side : SpectralSide) (params : Parameters)
    (hbroadening : params.broadening ≠ 0) :
    Continuous (fun p : ℝ => greenScalar side params p 0) := by
  have hden :
      Continuous (fun p : ℝ => greenDenominator side params p 0) := by
    unfold greenDenominator bandEnergy spectralParameter
    fun_prop
  exact hden.inv₀ (fun p =>
    greenDenominator_ne_zero side params p 0 hbroadening)

end

end QuantumTheory.Models.Parabolic2DEG
