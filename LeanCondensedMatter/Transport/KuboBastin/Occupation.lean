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

`EigenbasisOccupationInterpolation` supplies the continuous occupation and the fundamental-theorem
boundary. Fermionic lattice currents, Peierls contacts, conductivity normalization, and directional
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
/-- A differentiable complex occupation function reproducing the discrete eigenbasis probabilities
on every supplied energy eigenvalue. Thus equal energies must carry equal probabilities.
The ordered difference follows the commutator in Watzenböck et al. (arXiv:2112.02903,
Eqs. (9)–(11)); the differentiable interpolation is an additional hypothesis. -/
structure EigenbasisOccupationInterpolation
    (data : EnergyEigenbasisLehmannData system ι) where
  /-- Occupation function on the energy axis. -/
  occupation : ℝ → ℂ
  /-- The energy derivative of the occupation. -/
  occupationDerivative : ℝ → ℂ
  /-- The continuous occupation reproduces every discrete spectral probability. -/
  occupation_matches_probability :
    ∀ i, occupation (data.energy i) = (data.probability i : ℂ)
  /-- Pointwise derivative on the entire energy axis. -/
  occupation_hasDerivAt :
    ∀ energy, HasDerivAt occupation (occupationDerivative energy) energy
  /-- The derivative is integrable on every oriented transition-energy interval. -/
  occupationDerivative_intervalIntegrable :
    ∀ m n, IntervalIntegrable occupationDerivative volume
      (data.energy n) (data.energy m)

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
  symm
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun energy _ => interpolation.occupation_hasDerivAt energy)
    (interpolation.occupationDerivative_intervalIntegrable m n)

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
