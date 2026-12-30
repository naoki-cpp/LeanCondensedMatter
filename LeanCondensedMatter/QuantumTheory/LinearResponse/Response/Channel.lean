import LeanCondensedMatter.QuantumTheory.LinearResponse.Response.RetardedSusceptibility
import LeanCondensedMatter.QuantumTheory.Dynamics.ConservationLaw

set_option linter.style.header false

/-!
# Response channels for bounded observables

The generic causal Kubo API keeps the measured observable and source coupling independent, while
`KuboFormula` derives the explicit first-order source dependence of the measured observable.
This module packages those three pieces as neutral response-channel data:

```text
measured
source
observableVariation
```

The associated scalar response is the causal retarded convolution plus the explicit contact term.
No transport, current-density, conductivity, Kubo–Bastin, or Středa semantics are imposed here.
Those remain downstream specializations.

Channel evaluation takes a one-parameter unitary group and a nonzero `hbar`, rather than a
bounded Hamiltonian. The contact expectation only uses the group. Evaluation of the causal
response requires integrability of the source-weighted retarded kernel on the observation interval.
-/

namespace QuantumTheory
namespace LinearResponse

noncomputable section

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Neutral data specifying one bounded linear-response channel.

`measured` is the source-independent zeroth-order measured observable, `source` is the operator
coupled to the scalar source, and `observableVariation` is the first-order variation of the
measured observable itself.  The latter is kept explicit so contact terms are not silently dropped
when generalized currents depend on the external source. -/
structure ResponseChannel (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H] where
  /-- Zeroth-order measured observable. -/
  measured : H →L[ℂ] H
  /-- Operator coupled to the scalar source. -/
  source : H →L[ℂ] H
  /-- Actual derivative of the measured-observable path at zero source amplitude and observation time.
  Any source-profile factor prescribed for that coefficient is supplied by the caller. -/
  observableVariation : H →L[ℂ] H

namespace ResponseChannel

/-- A response channel whose measured observable has no explicit first-order source variation. -/
noncomputable def fixed
    (measured source : H →L[ℂ] H) : ResponseChannel H where
  measured := measured
  source := source
  observableVariation := 0

attribute [local instance 100] LieRing.ofAssociativeRing

/-- Response of the Heisenberg derivative of a fixed displacement under the
affine Hamiltonian perturbation `h - A B`. The source-profile factor is
included in the contact at observation time; use one for frequency response. -/
noncomputable def ofDisplacement (hbar : ℝ) [NeZero hbar] (h D B : H →L[ℂ] H)
    (sourceValue : ℝ) : ResponseChannel H where
  measured := ConservationLaw.heisenbergDerivation hbar h D
  source := B
  observableVariation := (sourceValue : ℂ) • ConservationLaw.heisenbergDerivation hbar (-B) D

/-- Retarded kernel associated with the measured/source pair of a response channel. -/
noncomputable def retardedKernel
    (channel : ResponseChannel H)
    (U : Multiplicative ℝ →* unitary (H →L[ℂ] H)) (hbar : ℝ) [NeZero hbar]
    (expectation : (H →L[ℂ] H) →L[ℂ] ℂ)
    (t s : ℝ) : ℂ :=
  retardedSusceptibility U hbar expectation channel.measured channel.source t s

/-- Explicit contact contribution carried by a response channel at the observation time. -/
noncomputable def contactExpectation
    (channel : ResponseChannel H)
    (U : Multiplicative ℝ →* unitary (H →L[ℂ] H)) (expectation : (H →L[ℂ] H) →L[ℂ] ℂ)
    (t : ℝ) : ℂ :=
  expectation (heisenbergEvolution U t channel.observableVariation)

/-- Causal scalar response of a channel to a real source profile.

The first term is the ordinary retarded Kubo response and the second is the explicit observable
variation/contact contribution. The profile is not applied again to the supplied variation. -/
noncomputable def causalResponse
    (channel : ResponseChannel H)
    (U : Multiplicative ℝ →* unitary (H →L[ℂ] H)) (hbar : ℝ) [NeZero hbar]
    (expectation : (H →L[ℂ] H) →L[ℂ] ℂ)
    (f : ℝ → ℝ) (t : ℝ)
    (_hInt : IntervalIntegrable (fun s => (f s : ℂ) * channel.retardedKernel U hbar expectation t s)
      MeasureTheory.volume 0 t) : ℂ :=
  (∫ s in (0 : ℝ)..t, (f s : ℂ) * channel.retardedKernel U hbar expectation t s) +
    channel.contactExpectation U expectation t

@[simp]
theorem fixed_contactExpectation
    (U : Multiplicative ℝ →* unitary (H →L[ℂ] H)) (expectation : (H →L[ℂ] H) →L[ℂ] ℂ)
    (measured source : H →L[ℂ] H) (t : ℝ) :
    (fixed measured source).contactExpectation U expectation t = 0 := by
  simp [contactExpectation, fixed]

/-- A fixed-observable channel reduces to the ordinary causal retarded convolution. -/
theorem fixed_causalResponse_eq
    (U : Multiplicative ℝ →* unitary (H →L[ℂ] H)) (hbar : ℝ) [NeZero hbar]
    (expectation : (H →L[ℂ] H) →L[ℂ] ℂ)
    (measured source : H →L[ℂ] H) (f : ℝ → ℝ) (t : ℝ)
    (hInt : IntervalIntegrable (fun s => (f s : ℂ) *
      retardedSusceptibility U hbar expectation measured source t s) MeasureTheory.volume 0 t) :
    (fixed measured source).causalResponse U hbar expectation f t hInt =
      ∫ s in (0 : ℝ)..t,
        (f s : ℂ) * retardedSusceptibility U hbar expectation measured source t s := by
  have hi : IntervalIntegrable (fun s => (f s : ℂ) *
      (fixed measured source).retardedKernel U hbar expectation t s) MeasureTheory.volume 0 t := hInt
  unfold causalResponse
  rw [fixed_contactExpectation, add_zero]
  rfl

end ResponseChannel

end
end LinearResponse
end QuantumTheory
