import LeanCondensedMatter.Math.Analysis.Calculus.CompactSupportInterval
import LeanCondensedMatter.Transport.LehmannResolvent.Eigenbasis
import LeanCondensedMatter.Transport.LehmannResolvent.Finite
import LeanCondensedMatter.QuantumTheory.LinearResponse.Lehmann.Eigenbasis.Data
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

set_option linter.style.header false

/-!
# Occupation derivatives in a finite Lehmann sum

An interpolant replaces each probability difference by the oriented integral
of its derivative. Localizing each interval on the real line gives one energy
integral, generally discontinuous at spectral energies. This is not the
static Bastin trace or the smooth primitive used for Středa integration by parts.
-/

namespace QuantumTheory.Transport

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
  (interpolation : EigenbasisOccupationInterpolation system data)
  (measured source : H →L[ℂ] H) (omega eta : ℝ)

/-- Occupation derivative on the oriented interval from `Eₙ` to `Eₘ`, weighted
by the negative retarded factor for the source convention `−F B`. -/
def lehmannOccupationIntegrand (mn : ι × ι) : ℝ → ℂ :=
  orientedIntervalIntegrand
    ((-lehmannResolventFactor system data measured source omega eta mn) •
      interpolation.occupationDerivative)
    (data.energy mn.2) (data.energy mn.1)

theorem integrable_lehmannOccupationIntegrand (mn : ι × ι) :
    Integrable (lehmannOccupationIntegrand system data interpolation measured source omega eta mn) :=
  integrable_orientedIntervalIntegrand _ _ _
    ((interpolation.occupationDerivative_intervalIntegrable mn.1 mn.2).smul _)

theorem integral_lehmannOccupationIntegrand (mn : ι × ι) :
    (∫ E : ℝ, lehmannOccupationIntegrand system data interpolation measured source omega eta mn E) =
      lehmannResolventTerm system data measured source omega eta mn := by
  unfold lehmannOccupationIntegrand lehmannResolventTerm
  rw [integral_orientedIntervalIntegrand _ _ _
    ((interpolation.occupationDerivative_intervalIntegrable mn.1 mn.2).smul _),
    Complex.ofReal_sub, interpolation.probability_sub_eq_integral system]
  simp only [Pi.smul_apply, smul_eq_mul]
  rw [intervalIntegral.integral_const_mul, neg_mul, neg_mul, mul_comm]

variable [Fintype ι]

/-- Full-line kernel obtained by summing the localized transitions. -/
def finiteLehmannOccupationKernel (E : ℝ) : ℂ :=
  ∑ mn : ι × ι, lehmannOccupationIntegrand system data interpolation measured source omega eta mn E

theorem integrable_finiteLehmannOccupationKernel :
    Integrable (finiteLehmannOccupationKernel system data interpolation measured source omega eta) := by
  unfold finiteLehmannOccupationKernel
  apply integrable_finsetSum
  intro mn _
  exact integrable_lehmannOccupationIntegrand system data interpolation measured source omega eta mn

theorem integral_finiteLehmannOccupationKernel :
    (∫ E : ℝ, finiteLehmannOccupationKernel system data interpolation measured source omega eta E) =
      finiteLehmannResolventSum system data measured source omega eta := by
  unfold finiteLehmannOccupationKernel finiteLehmannResolventSum
  rw [MeasureTheory.integral_finsetSum]
  · exact Finset.sum_congr rfl fun mn _ =>
      integral_lehmannOccupationIntegrand system data interpolation measured source omega eta mn
  · intro mn _
    exact integrable_lehmannOccupationIntegrand system data interpolation measured source omega eta mn

/-- Only the delayed part of the channel response enters the occupation integral. -/
theorem finiteLehmannResolventResponse_eq_integral_add_contact (channel : ResponseChannel H) :
    finiteLehmannResolventResponse system data channel omega eta =
      (∫ E : ℝ, finiteLehmannOccupationKernel system data interpolation
        channel.measured channel.source omega eta E) +
      eigenbasisNormalizedFunctional system data channel.observableVariation := by
  rw [integral_finiteLehmannOccupationKernel, finiteLehmannResolventResponse]

end

end QuantumTheory.Transport
