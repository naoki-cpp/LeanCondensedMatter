import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

set_option linter.style.header false

/-!
# Finite-window Středa integration by parts

In the conventional Smrčka–Středa split, a finite cutoff leaves the endpoint term
`[f P]ₐᵇ` in addition to the derivative-weighted and occupation-weighted integrals.
Compare [Bonbien–Manchon, Eqs. (5)–(6), (8a)–(10)](https://arxiv.org/pdf/2005.04678#page=2).
For the canonical traced kernels these integrals are I and II, not the overlap-free
permutation projections. The calculation neither identifies a Lehmann response
with this integral nor derives a magnetic-density derivative or a zero-width limit.
-/

namespace QuantumTheory
namespace Transport

open MeasureTheory

noncomputable section

/-- Analytic data sufficient for one finite-interval regularized Středa integration by parts. -/
structure RegularizedStredaIntegralData where
  /-- Lower endpoint of the finite energy interval. -/
  lowerEnergy : ℝ
  /-- Upper endpoint of the finite energy interval. -/
  upperEnergy : ℝ
  /-- Complexified occupation factor. -/
  occupation : ℝ → ℂ
  /-- Derivative of the occupation factor. -/
  occupationDerivative : ℝ → ℂ
  /-- Primitive whose derivative contributes the surface part of the Bastin integrand. -/
  surfacePrimitive : ℝ → ℂ
  /-- Derivative of the surface primitive. -/
  surfacePrimitiveDerivative : ℝ → ℂ
  /-- Residual energy integrand defining the sea contribution. -/
  seaKernel : ℝ → ℂ
  occupation_continuous :
    ContinuousOn occupation (Set.uIcc lowerEnergy upperEnergy)
  surfacePrimitive_continuous :
    ContinuousOn surfacePrimitive (Set.uIcc lowerEnergy upperEnergy)
  occupation_hasDerivAt :
    ∀ energy ∈ Set.Ioo (min lowerEnergy upperEnergy) (max lowerEnergy upperEnergy),
      HasDerivAt occupation (occupationDerivative energy) energy
  surfacePrimitive_hasDerivAt :
    ∀ energy ∈ Set.Ioo (min lowerEnergy upperEnergy) (max lowerEnergy upperEnergy),
      HasDerivAt surfacePrimitive (surfacePrimitiveDerivative energy) energy
  occupationDerivative_intervalIntegrable :
    IntervalIntegrable occupationDerivative volume lowerEnergy upperEnergy
  surfacePrimitiveDerivative_intervalIntegrable :
    IntervalIntegrable surfacePrimitiveDerivative volume lowerEnergy upperEnergy
  seaProduct_intervalIntegrable :
    IntervalIntegrable
      (fun energy => occupation energy * seaKernel energy)
      volume lowerEnergy upperEnergy

/-- The regularized Bastin energy integral before the Středa split. -/
noncomputable def regularizedBastinEnergyIntegral
    (data : RegularizedStredaIntegralData) : ℂ :=
  ∫ energy in data.lowerEnergy..data.upperEnergy,
    data.occupation energy *
      (data.surfacePrimitiveDerivative energy + data.seaKernel energy)

/-- Named regularized Fermi-surface contribution. -/
noncomputable def regularizedStredaFermiSurface
    (data : RegularizedStredaIntegralData) : ℂ :=
  -(∫ energy in data.lowerEnergy..data.upperEnergy,
      data.occupationDerivative energy * data.surfacePrimitive energy)

/-- Named regularized Fermi-sea contribution. -/
noncomputable def regularizedStredaFermiSea
    (data : RegularizedStredaIntegralData) : ℂ :=
  ∫ energy in data.lowerEnergy..data.upperEnergy,
    data.occupation energy * data.seaKernel energy

/-- On an oriented energy window the conventional two-term split holds precisely when
the occupation-weighted primitive has equal endpoint values. -/
theorem regularizedBastinEnergyIntegral_eq_boundary_add_surface_add_sea
    (data : RegularizedStredaIntegralData) :
    regularizedBastinEnergyIntegral data =
      data.occupation data.upperEnergy * data.surfacePrimitive data.upperEnergy -
        data.occupation data.lowerEnergy * data.surfacePrimitive data.lowerEnergy +
          regularizedStredaFermiSurface data + regularizedStredaFermiSea data := by
  have hparts := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
    data.occupation_continuous data.surfacePrimitive_continuous
    data.occupation_hasDerivAt data.surfacePrimitive_hasDerivAt
    data.occupationDerivative_intervalIntegrable
    data.surfacePrimitiveDerivative_intervalIntegrable
  unfold regularizedBastinEnergyIntegral regularizedStredaFermiSurface
    regularizedStredaFermiSea
  simp_rw [mul_add]
  rw [intervalIntegral.integral_add
    (data.surfacePrimitiveDerivative_intervalIntegrable.continuousOn_mul
      data.occupation_continuous) data.seaProduct_intervalIntegrable, hparts, sub_eq_add_neg]

/-- Only the occupation slope inside the window matters. This is not a distributional
zero-temperature statement. -/
theorem regularizedStredaFermiSurface_eq_zero_of_occupationDerivative_ae_zero
    (data : RegularizedStredaIntegralData)
    (hzero : ∀ᵐ E ∂volume, E ∈ Set.uIoc data.lowerEnergy data.upperEnergy →
      data.occupationDerivative E = 0) :
    regularizedStredaFermiSurface data = 0 := by
  unfold regularizedStredaFermiSurface
  apply neg_eq_zero.mpr
  exact intervalIntegral.integral_zero_ae (hzero.mono fun E h hE => by rw [h hE, zero_mul])

end
end Transport
end QuantumTheory
