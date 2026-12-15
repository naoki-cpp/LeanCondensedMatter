import LeanCondensedMatter.Transport.KuboBastin.Eigenbasis
import LeanCondensedMatter.Transport.KuboBastin.Finite
import LeanCondensedMatter.QuantumTheory.LinearResponse.Lehmann.Eigenbasis.Data
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

set_option linter.style.header false

/-!
# Occupation-resolved finite Kubo–Bastin response

This module owns the statistics-independent bridge from discrete eigenbasis occupation differences
to oriented energy integrals of a supplied occupation derivative. It is generic in the Hilbert
space carrier and in the measured/source response vertices at the transition level, while complete
responses use the finite spectral-index layer from `KuboBastin.Finite`.

```text
finite spectral Kubo–Bastin response
  -> replace pₘ - pₙ by ∫_[Eₙ,Eₘ] f'(E) dE
  -> occupation-resolved vertex / ResponseChannel response.
```

`EigenbasisOccupationInterpolation` supplies continuity and an integrable right derivative on
each transition interval. Fermionic lattice currents, Peierls contacts, conductivity normalization, and directional
charge-current specializations remain downstream.

The occupation-resolved response is distinct from the full-energy Bastin kernel and
Středa surface/sea representation. No
zero-temperature distributional derivative, zero-broadening, DC, disorder, trace-per-volume, or
thermodynamic-limit statement is made here.
-/

namespace QuantumTheory
namespace Transport

open MeasureTheory LinearResponse

noncomputable section

variable {H ι : Type*}
variable [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable (system : BoundedFreeSystem H)
/-- An interpolant of spectral probabilities, so equal energies have equal weights.
The ordered difference follows Watzenböck et al. (arXiv:2112.02903, Eqs. (9)–(11));
the interval regularity is additional, allowing continuous piecewise-linear interpolation. -/
structure EigenbasisOccupationInterpolation
    (data : EnergyEigenbasisLehmannData system ι) where
  /-- Occupation function on the energy axis. -/
  occupation : ℝ → ℂ
  /-- Right derivative in the interior of each transition interval. -/
  occupationDerivative : ℝ → ℂ
  occupation_matches_probability :
    ∀ i, occupation (data.energy i) = (data.probability i : ℂ)
  occupation_continuousOn :
    ∀ m n, ContinuousOn occupation (Set.uIcc (data.energy n) (data.energy m))
  occupation_hasDeriv_right :
    ∀ m n, ∀ E ∈ Set.uIoo (data.energy n) (data.energy m),
      HasDerivWithinAt occupation (occupationDerivative E) (Set.Ioi E) E
  occupationDerivative_intervalIntegrable :
    ∀ m n, IntervalIntegrable occupationDerivative volume (data.energy n) (data.energy m)

/-- The occupation difference of two energy eigenstates is the oriented integral of the
occupation derivative between their energies. -/
theorem EigenbasisOccupationInterpolation.probability_sub_eq_integral
    {data : EnergyEigenbasisLehmannData system ι}
    (interpolation : EigenbasisOccupationInterpolation system data)
    (m n : ι) :
    (data.probability m : ℂ) - (data.probability n : ℂ) =
      ∫ energy in data.energy n..data.energy m,
        interpolation.occupationDerivative energy := by
  rw [← interpolation.occupation_matches_probability m,
    ← interpolation.occupation_matches_probability n]
  exact (intervalIntegral.integral_eq_sub_of_hasDeriv_right
    (interpolation.occupation_continuousOn m n) (interpolation.occupation_hasDeriv_right m n)
    (interpolation.occupationDerivative_intervalIntegrable m n)).symm

variable (data : EnergyEigenbasisLehmannData system ι)

/-- One generalized eigenbasis Kubo–Bastin transition with its discrete occupation difference
replaced by an oriented energy integral of the occupation derivative. -/
noncomputable def eigenbasisKuboBastinOccupationResolvedVertexTerm
    (interpolation : EigenbasisOccupationInterpolation system data)
    (measured source : H →L[ℂ] H)
    (omega eta : ℝ) (mn : ι × ι) : ℂ :=
  -(∫ energy in data.energy mn.2..data.energy mn.1,
      interpolation.occupationDerivative energy) *
    eigenbasisKuboBastinVertexTransitionFactor
      system data measured source omega eta mn

/-- The generalized eigenbasis spectral Bastin transition is exactly its occupation-resolved form. -/
theorem eigenbasisKuboBastinSpectralVertexTerm_eq_occupationResolved
    (interpolation : EigenbasisOccupationInterpolation system data)
    (measured source : H →L[ℂ] H)
    (omega eta : ℝ) (mn : ι × ι) :
    eigenbasisKuboBastinSpectralVertexTerm
        system data measured source omega eta mn =
      eigenbasisKuboBastinOccupationResolvedVertexTerm
        system data interpolation measured source omega eta mn := by
  rw [eigenbasisKuboBastinSpectralVertexTerm, Complex.ofReal_sub,
    interpolation.probability_sub_eq_integral system, eigenbasisKuboBastinOccupationResolvedVertexTerm]

variable [Fintype ι]

/-- Occupation-resolved generalized response attached directly to a neutral response channel. -/
noncomputable def finiteKuboBastinOccupationResolvedChannelResponse
    (interpolation : EigenbasisOccupationInterpolation system data)
    (channel : ResponseChannel H)
    (omega eta : ℝ) : ℂ :=
  (∑ mn : ι × ι,
      eigenbasisKuboBastinOccupationResolvedVertexTerm
        system data interpolation channel.measured channel.source omega eta mn) +
    eigenbasisNormalizedFunctional system data channel.observableVariation

/-- The neutral finite spectral channel response equals its occupation-resolved form. -/
theorem finiteKuboBastinSpectralChannelResponse_eq_occupationResolved
    (interpolation : EigenbasisOccupationInterpolation system data)
    (channel : ResponseChannel H)
    (omega eta : ℝ) :
    finiteKuboBastinSpectralChannelResponse system data channel omega eta =
      finiteKuboBastinOccupationResolvedChannelResponse
        system data interpolation channel omega eta := by
  unfold finiteKuboBastinSpectralChannelResponse finiteKuboBastinOccupationResolvedChannelResponse
  congr 1
  apply Finset.sum_congr rfl
  intro mn _
  exact eigenbasisKuboBastinSpectralVertexTerm_eq_occupationResolved
    system data interpolation channel.measured channel.source omega eta mn

end
end Transport
end QuantumTheory
