# Bounded linear-response module ownership

`QuantumTheory.Dynamics` is the public package entry point for general quantum dynamics;
`QuantumTheory.LinearResponse` exposes the response package. Concrete consumers import the
module owning the needed declarations; theorem and definition namespaces are independent of this
directory layout.

```text
QuantumTheory/
├── Dynamics/       unitary evolution, generators, stationarity, equations and conservation
└── LinearResponse/
    ├── Perturbation/   time-dependent Dyson evolution, Hermitian laws and first density variation
    ├── Response.lean   focused public response-formula package
    ├── Response/       Kubo formulas, source substitution, retarded kernels and response channels
    ├── Frequency/      adiabatic transforms, integrability, observation windows and limit orders
    ├── TimeReversal.lean   antiunitary transformation of stationary susceptibilities
    ├── Lehmann.lean    scalar and eigenbasis representations
    └── Lehmann/
        ├── Transition.lean
        ├── FiniteTable.lean
        ├── Limits.lean
        ├── Matsubara.lean
        └── Eigenbasis/
            ├── Data.lean
            ├── Dynamics.lean
            ├── TimeDomain.lean
            ├── FrequencyDomain.lean
            ├── Table.lean
            └── Limits.lean
```

For focused imports use:

```lean
import LeanCondensedMatter.QuantumTheory.LinearResponse.Response
-- Kubo/source coupling, causal/density susceptibility, observable/channel response

import LeanCondensedMatter.QuantumTheory.LinearResponse.Lehmann
-- scalar and eigenbasis Lehmann/limit representations
```

`Response.Symmetry` handles spatial transformations. Antiunitary exchange of
observable slots belongs to `TimeReversal`; the [transport laws](../roadmaps/transport.md#tensor-symmetry-and-magnetic-reciprocity)
add source conventions, contacts and normalization.

Linear response uses continuous complex-linear functionals. `QuantumTheory.DensityOperator.Expectation`
constructs a normalized expectation from a density operator. `QuantumTheory.Dynamics` owns the free system and its action on states and
observables, as well as the algebraic `heisenbergDerivation` used by conservation laws. `Perturbation` supplies time-dependent evolution; `Response` relates its first variation
to measured/source observables, including the derivative of a differentiable measured-observable path.

Three notions near the dynamics boundary use different hypotheses:

- [Scaled orbit derivatives](../../LeanCondensedMatter/QuantumTheory/Dynamics/OrbitDerivative.lean)
  identify the derivative of a specified curve at zero. In the convention
  `U(t) = exp(−itH/ℏ)`, the state-vector derivative is `−iHx/ℏ` when it exists.
  Scaling a curve's derivative does not construct a unitary group.
- The [self-adjoint Stone generator](../../LeanCondensedMatter/Math/OperatorTheory/Unbounded/UnitaryGenerator.lean)
  is an operator on the vectors with strongly differentiable orbits. The
  self-adjointness theorem uses a strongly continuous unitary group.
  Stone uses `exp(itH)` in [Theorems B and D](https://doi.org/10.2307/1968538);
  the Lean file uses `exp(−itA)` and hence `A = i U′(0)` on that domain.
- The [Heisenberg derivation](../../LeanCondensedMatter/QuantumTheory/Dynamics/HeisenbergDerivation.lean)
  is the algebraic map `A ↦ (i/ℏ)[H,A]`. It is not the
  [finite-time conjugation](../../LeanCondensedMatter/QuantumTheory/Dynamics/Unitary.lean)
  `A ↦ U(t)† A U(t)`. Writing the algebraic commutator alone does not
  establish differentiability of arbitrary unbounded-operator products.

Mathlib's `InnerProductSpace.rankOne` and `ext_inner_left` give matrix-element tests.
The trace pairing separates trace-class operators in `Math.OperatorAlgebra.TraceClass.Ops`.
`Dynamics.EquationsOfMotion` uses that separation and the bounded von Neumann equation
to characterize stationary densities, without an energy basis or a Gibbs assumption.

`Frequency` owns the transform convention, real-valued harmonic profiles, convergence hypotheses
and filter orders. `Lehmann.Transition` is scalar transition data independent of the operator
realization. `Lehmann.Eigenbasis.Data` uses Mathlib’s `eigenvectorBasis` and `eigenvalues`
for any normalized nonnegative weights in finite dimension. A single occupied eigenvector and
the Boltzmann weights in `Lehmann.Eigenbasis.Gibbs` use that same construction.
The Gibbs density agrees with the heat operator normalized by its trace in any finite
energy eigenbasis with those weights, including in degenerate eigenspaces.
`Lehmann.Eigenbasis.Dynamics` constructs the density state and proves the commutator
expansion using Hilbert basis completeness and Mathlib’s `Equiv.hasSum_iff` and `HasSum.sub`.
The ordered products are absolutely summable, so exchanging the indices in the reverse product
gives the factor `pₘ − pₙ` without a finite-index assumption. The time-domain kernel uses
the weights scaled by `i/ℏ`. The finite table uses the reverse commutator and hence `pₙ − pₘ`.
The frequency-domain representation handles positive switching and time integration.

For a bounded self-adjoint Hamiltonian `K`, the shift `z • 1 − [K, ·]` is invertible
when `Im z ≠ 0`, even on an infinite-dimensional Hilbert space. Mathlib’s
`IsSelfAdjoint.im_eq_zero_of_mem_spectrum` applies to an element of a C⋆-algebra.
The commutator acts on the Banach space of operators. Its real spectrum follows from
`spectrum.exp_mem_exp` and the norm bound for unitary conjugation in both time directions
(`Math.Analysis.Calculus.ExponentialConjugation`). This argument requires no state.
The finite Lehmann sum and the Gibbs trace enter when evaluating the response.

At an invertible expansion center, the ordered Liouville coefficients use only bounded
operators and a locally analytic expectation functional. Mathlib's
`hasFPowerSeriesAt_iff`, `FormalMultilinearSeries.summable_norm_apply` and
`Finset.HasAntidiagonal.sigmaAntidiagonalEquivProd` give the Cauchy product for
a continuous bilinear pairing. This avoids choosing coordinates on the operator space.
The contact term uses the expectation coefficient at the same order.

The directories describe semantic responsibilities, not an assertion of a strict linear import
order. A response kernel depends on free dynamics, while the Kubo theorem also depends on
perturbations. The scalar Lehmann core remains independent of operator frequency-response proofs.
Transport realizations and conductivity normalization remain downstream.

For the perturbation `−F(t) B`, `commutatorSusceptibility` at `(τ, 0)` includes the
prefactor: `f_AB(τ) = (i/ℏ) ⟨[A(τ), B(0)]⟩`. This matches the response function
in [Panhans and Ortmann, Eqs. (2)–(3)](https://arxiv.org/pdf/2104.08608#page=1)
after reversing their commutator. It is not the bare `χᶜ` of
[Watzenböck et al., Eq. (9)](https://arxiv.org/pdf/2112.02903#page=6), who set `ℏ = 1`.
`retardedSusceptibility` at `(τ, 0)` multiplies `f_AB` by the indicator of `[0, ∞)`.
For general source time `s`, simultaneous translation conjugates the commutator by the
free evolution. Stationarity removes this conjugation **inside the expectation**;
the operators need not agree before averaging. The point
`τ = 0` has zero Lebesgue measure, so switching to `(0, ∞)` in the integral does not
change the result. An explicit observable-variation contact term remains separate.

`FourierLaplaceLagIntegrable` requires only that `exp((iω − η)τ) K(τ)` be Bochner
integrable on `(0, ∞)`. Evaluating `adiabaticFrequencyDomainSusceptibility` requires a
proof that the retarded extension is integrable on the whole line, even at zero rate.
`AdiabaticIntegrable` also requires `η > 0`. For bounded free dynamics,
`adiabaticIntegrable_of_bounded_pos` proves convergence at every positive rate. Mathlib's
`integrable_indicator_iff` and `integrableOn_Ici_iff_integrableOn_Ioi` handle the support
and endpoint. The observation-time limit at fixed `η` does not remove the regulator.

`Lehmann.FiniteTable` is a finite sum of simple spectral fractions with real energy gaps
([Rostami et al., Eqs. (39)–(41)](https://arxiv.org/pdf/2102.04425#page=12)).
At any candidate pole, the sum of the resonant numerators is its residue;
vanishing of this sum, not individual numerators, is equivalent to analyticity.
Mathlib's analytic finite sums and quotients handle the remaining nonresonant terms.
`Lehmann.Matsubara` uses Mathlib’s `Complex.exp_int_mul_two_pi_mul_I` on the
[integer bosonic grid](https://arxiv.org/pdf/cond-mat/0407777#page=2) and
`integral_exp_mul_complex` away from the constant mode. The connected Gibbs operator
coefficient at nonzero `ν = 2π n / β` is the response at `z = iν`. Only `ν > 0`
gives a retarded fixed-rate integral at `ω = 0`, `η = ν / ℏ`; the lower half-plane
is a spectral evaluation, not that integral with antidamping.
At `ν = 0` the Fourier coefficient also contains `β` times
`FiniteLehmannTable.zeroModeCovariance`: the equal-energy sum (including off-diagonal
terms within degenerate blocks) minus the product of the one-point means. See
[Watzenböck et al., Eqs. (25), (30)–(31)](https://arxiv.org/pdf/2112.02903#page=8).
Totalized values at poles are not boundary limits. Analyticity alone
does not ensure uniqueness from the discrete Matsubara values; no rational-function
uniqueness, distributional boundary value, thermodynamic limit or Baym–Mermin uniqueness
is asserted.

## Exchange-driven spin pumping

The exchange drive, its localized spin flux and the static interface
resolvent are separate results. Deriving a pumped current requires a state,
a response calculation and an interface observable with a fixed orientation.

### Continuum exchange-driven spin-current response

The [one-dimensional model](../../LeanCondensedMatter/Models/SpinPumping.lean)
uses Schwartz spinors in the direction normal to the layers. The perturbation
is `−Jex δm·σ`, summed over three spin axes, not sites. Complex profiles
allow linearity; physical magnetization is real. For a rotating perturbation
`x cos φ + y sin φ`, `dGamma_exchangeHamiltonian_harmonics` lifts the
coefficients `(x ∓ i y)/2` of `exp(±iφ)` to algebraic Fock space.
These are [drive harmonics](https://arxiv.org/pdf/2112.14685#page=2),
not a truncation of the current or a prediction of its cycle average.

Exchange commutes with scalar localization even for nonuniform magnetization.
It can produce a spin torque without a direct contribution to velocity.
`dGamma_exchangeTransport_eq_spinCurrent` identifies the transport part on
derivatives of test functions with the localized conventional current
`{v,S}/2`. It neither equates this flux with the full spin-displacement
derivative nor constructs self-adjoint many-body dynamics.

The separate [collinear step model](../../LeanCondensedMatter/Models/SpinPumping/Interface.lean)
uses `V₀ − s Jex` for negative coordinate and zero for positive coordinate
(physical spin channels `s = ±1`). It has no interfacial spin-orbit term.
For `κ ≠ 0` and nonreal `z`, `interfaceResolvent_eq_solution` characterizes
`(z − H)⁻¹ f` by the equation for `H = −κ ∂² + V` on the Sobolev domain
`H²(ℝ)`. The source is in `L²`, not a delta distribution; the step is not a smooth
Schwartz profile.

**Open interface calculation.** Construct a Green kernel whose integral
against those sources recovers the resolvent. Away from a source, match
value and derivative across the finite step for common `κ`; at the source
check the derivative jump `1/κ` for `z − H`. Justify the outgoing boundary
value and transverse momentum integral separately. To obtain the physical
spin flux, match completed dynamics and thermal state to the drive and
derive a regional balance including exchange torque and boundary terms.

### Spin-pumping Fermi-surface reduction

For a source `exp((η − iω)t)`, [static subtraction](../../LeanCondensedMatter/QuantumTheory/LinearResponse/Lehmann/FiniteTable.lean)
at `ℏ,η > 0` separates a pole `R / [ℏ(ω + iη)]`, with `R` the sum of all
zero-gap numerators. The remaining difference factors out `iω − η`.
When each zero-gap numerator vanishes, the complex-energy derivative gives
the finite source-velocity coefficient `iℏ χ′(0)`. In the [free bilinear Matsubara bubble](../../LeanCondensedMatter/SecondQuantization/Fermionic/Thermal/ParticleHoleBubble.lean)
the zero frequency also carries `β` times the equal-energy covariance.
Neither statement supplies a metallic retarded–advanced (RA) approximation.

At fixed positive spectral broadening the separate finite-dimensional
[Středa identity](../../LeanCondensedMatter/Transport/Streda/TraceRepresentation.lean)
on a finite energy window reads

```text
P = RA − (RR + AA)/2
Bastin = [f P]ₐᵇ − ∫ f′ RA + ∫ f′ (RR + AA)/2 + ∫ f II.
```

The common prefactor is omitted. `RA = Tr(X Gᴿ Y Gᴬ)` for measured and source
vertices `X,Y`, `RR` and `AA` use the same side twice, and
`II` is the conventional Středa sea kernel. The identity needs occupation
regularity. The RA-only error is bounded by the norm of the endpoint difference
plus the integrals of the norms of the last two integrands. Antisymmetrizing the vertices
cancels the same-side half-sum, not the sea term. Separately, the
[full-line RA integral](../../LeanCondensedMatter/SecondQuantization/Fermionic/Transport/FermiSurface.lean)
weighted by `−f′` tends to the kernel at the chemical potential as
`β → ∞` for integrable kernels at fixed broadening. This does not give a
uniform zero-width estimate.

**Open response calculation.** For the [Chen–Zhang](https://doi.org/10.1103/PhysRevLett.114.126602)
spin-pumping setup, derive the broadened response with the correct current,
exchange vertices and spatial derivative. Control both remainders and the
energy-window tails before replacing the bubble by a Fermi-surface term
(supplement S7–S9). The transverse Pauli trace
`InternalSpace.trace_pauliAffine_transverse` assumes a common spin axis
for both propagators; it fixes neither this reduction nor the DC signal.
