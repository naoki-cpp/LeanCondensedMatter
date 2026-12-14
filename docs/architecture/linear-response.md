# Bounded linear-response module ownership

`QuantumTheory.LinearResponse` is the public package entry point. Concrete consumers import the
module owning the needed declarations; theorem and definition namespaces are independent of this
directory layout.

```text
LinearResponse/
├── Dynamics/       bounded free evolution, pictures, stationarity, equations and conservation
├── Perturbation/   time-dependent Dyson evolution, Hermitian laws and first density variation
├── Response.lean   focused public response-formula package
├── Response/       Kubo formulas, source substitution, retarded kernels and response channels
├── Frequency/      adiabatic transforms, integrability, observation windows and limit orders
├── Lehmann.lean    coherent scalar/eigenbasis representation package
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

The full entry `QuantumTheory.LinearResponse` continues to expose the complete
framework. Two focused public entry points are available without removing that
compatibility surface:

```lean
import LeanCondensedMatter.QuantumTheory.LinearResponse.Response
-- Kubo/source coupling, causal/density susceptibility, observable/channel response

import LeanCondensedMatter.QuantumTheory.LinearResponse.Lehmann
-- scalar and eigenbasis Lehmann/limit representations
```

The `Response.lean` package imports the six `Response/*` implementation
owners without relocating any declaration. These packages may still import
their shared upstream dynamics, density-state, or perturbation prerequisites:
a smaller project-local closure is **not** proof of a smaller elaboration time
or full Mathlib dependency graph.

`Math.FunctionalAnalysis.NormalizedFunctional` is independent of quantum theory. `QuantumTheory.DensityOperator.Expectation` realizes that interface
from a physical density operator. `Dynamics` owns the free system and its action on states and
observables. `Perturbation` supplies time-dependent evolution; `Response` relates its first variation
to measured/source observables, including the derivative of a differentiable measured-observable path.

`Frequency` owns the transform convention, real-valued harmonic profiles, convergence hypotheses
and filter orders. `Lehmann.Transition` is scalar transition data independent of the operator
realization. `Lehmann.Eigenbasis.Data` supplies the basis, energy and state data;
`Lehmann.Eigenbasis.Dynamics` constructs the density state and free phases without importing
frequency integrability. The time-domain and frequency-domain representation modules import the
kernel and integrability owners at their actual use sites.

The directories describe semantic responsibilities, not an assertion of a strict linear import
order. A response kernel depends on free dynamics, while the Kubo theorem also depends on
perturbations. The scalar Lehmann core remains independent of operator frequency-response proofs.
Transport realizations and conductivity normalization remain downstream.

For the perturbation `−F(t) B`, `commutatorSusceptibility` at `(τ, 0)` includes the
prefactor: `f_AB(τ) = (i/ℏ) ⟨[A(τ), B(0)]⟩`. This matches the response function
in [Panhans and Ortmann, Eqs. (2)–(3)](https://arxiv.org/pdf/2104.08608#page=1)
after reversing their commutator. It is not the bare `χᶜ` of
[Watzenböck et al., Eq. (9)](https://arxiv.org/pdf/2112.02903#page=6), who set `ℏ = 1`.
`retardedTimeDifferenceKernel` multiplies `f_AB` by the indicator of `[0, ∞)`. The point
`τ = 0` has zero Lebesgue measure, so switching to `(0, ∞)` in the integral does not
change the result. An explicit observable-variation contact term remains separate.

`FourierLaplaceLagIntegrable` requires only that `exp((iω − η)τ) K(τ)` be Bochner
integrable on `(0, ∞)`. For the commutator response, `AdiabaticIntegrable` additionally
requires `η > 0` and uses the retarded extension on the whole line. Mathlib's
`integrable_indicator_iff` and `integrableOn_Ici_iff_integrableOn_Ioi` handle the support
and endpoint. The observation-time limit at fixed `η` does not remove the regulator.

The finite complex-energy response in `Lehmann.FiniteTable` is a finite sum of simple
spectral fractions with real energy gaps. Mathlib's analytic finite sums and quotients
(`Mathlib.Analysis.Analytic.Constructions`) establish its analyticity on the upper half-plane
and at regular real points, including terms with identically zero occupation difference.
`Lehmann.Matsubara` uses Mathlib’s `integral_exp_mul_complex` for nonconstant modes
and integrates the constant mode separately. At every nonzero bosonic Matsubara energy,
the connected Euclidean Gibbs Fourier coefficient is the response at `z = iν`; for
`ν > 0` it agrees with the retarded fixed-rate response at `ω = 0`, `η = ν / ℏ`.
At `ν = 0` the Fourier coefficient also contains `β` times
`FiniteLehmannTable.zeroModeCovariance`: the equal-energy sum (including off-diagonal
terms within degenerate blocks) minus the product of the one-point means. See
[Watzenböck et al., Eqs. (25), (30)–(31)](https://arxiv.org/pdf/2112.02903#page=8).
Totalized values at poles are not boundary limits. Analyticity alone
does not ensure uniqueness from the discrete Matsubara values; no rational-function
uniqueness, distributional boundary value, thermodynamic limit or Baym–Mermin uniqueness
is asserted.

`Lehmann.FiniteTable` owns the exact static subtraction for arbitrary measured and source
vertices (`finiteLehmannTableResponse_sub_static`). For a harmonic source with rate `η - iω`,
the subtraction factors into the negative of that rate times a finite spectral sum. Electrical
conductivity consumes the same identity, with its own contact and volume normalization.
This is also a starting point for spin or orbital pumping driven by a changing exchange field:
choose the measured current and exchange source in the existing `ResponseChannel`, rather than
introducing a parallel response formalism. See Chen and Zhang, [Phys. Rev. Lett. 114, 126602 (2015)](https://doi.org/10.1103/PhysRevLett.114.126602),
Eqs. (1)–(3), for the spin-current application. The algebraic static value is not the unswitched
Bochner integral; removal of the regulator for the source-velocity coefficient, identification
of the physical exchange/current vertices, and the paper's Fermi-surface Green-function
representation require separate proofs. A fixed-reference linear response alone does not
establish a cycle-averaged DC pumped current.

At a regular static point the derivative of the complex-energy response is the finite sum
of the negative transition numerators divided by squared energy gaps. The static source-velocity
coefficient for the harmonic convention above is `iℏ χ'(0)`; this finite closed-system derivative
must not be identified with the dissipative metallic Fermi-surface term of Chen–Zhang S8.
Separately, `InternalSpace.trace_pauliAffine_transverse` gives the exact transverse Pauli trace
for two propagators diagonal along a common axis, reducing the spin dependence in S10–S11
to a direct projection and a cross product. Identifying the physical current and exchange vertices,
the spatial derivative, and the retarded/advanced Fermi-surface approximation remains a separate
spin-pumping target. The two results do not assume the standard mixing-conductance formula.

### Spin-pumping Fermi-surface reduction

Chen and Zhang's supplemental Eqs. (S7)–(S8) go from a thermal bubble to a
Fermi-energy retarded/advanced product without displaying the intermediate
frequency and energy limits. The finite free-fermion Matsubara identity in
`Fermionic.Thermal.GrandCanonicalFreeGreenFunction` supplies a complex-energy
Lehmann response, but its static derivative is not a metallic broadened
Bastin integral. The identification needs an independently justified
spectral/continuum response representation.

At fixed positive single-particle broadening, `Transport.Streda.RetardedAdvanced`
and `Transport.Streda.TraceRepresentation` supply a separate exact statement
for arbitrary measured/source vertices. The regularized traced Bastin
energy integral equals the occupation-derivative-weighted RA trace plus
the weighted RR/AA half-sum and the occupied conventional II integral
(with signs as in the code). The norm of the difference from the RA-only
integral is bounded by the sum of the integral norms of those two
remainders. Antisymmetrizing the ordered vertices cancels the same-side
half-sum exactly, but does not cancel the conventional II term.
These statements use the existing Středa integration-by-parts assumptions;
they do not assume a spin-current normalization or an exchange vertex.
The actual smallness of the discarded terms and the derivation of the broadened integral
from a microscopic retarded response are distinct open obligations before
identifying the result with (S8)–(S9).

The thermal localization step is supplied by `SecondQuantization.Fermionic.Thermal.FermiDirac`,
using the existing occupation in `Thermal.TimedFieldContraction` with identity dispersion.
The negative energy derivative of the Fermi–Dirac occupation is a scaled
unit-mass logistic profile. Mathlib's peak-function theorem gives its weak
limit against any integrable real- or complex-valued kernel continuous at the
chemical potential. `SecondQuantization.Fermionic.Transport.FermiSurface` applies this result to the
full-line RA energy integral using the statistics-independent Středa trace kernel.
Its fixed-broadening continuity follows from the canonical resolvents; full-line
integrability remains explicit. No simultaneous zero-broadening
limit or uniform-in-broadening estimate follows from this statement.

### Continuum exchange-driven spin-current response

`Models.SpinPumping` combines the existing one-dimensional Schwartz spinor
domain with the basis-independent fermionic algebraic Fock lift. In the
continuous coordinate normal to the layers, the exchange vertex of
Chen–Zhang supplement (S1) is the sum of scalar multiplication by the
magnetization components times the corresponding `spinMatrix (2 * Jex)`
realization. Its negative enters the Hamiltonian. Complex Schwartz
profiles are used for linearity; physical magnetization is real.
The finite sum runs over three internal spin components, not spatial sites.

The signed time-dependent exchange perturbation follows by linearity of
`AlgebraicFock.dGammaLinear`. The exchange multiplier commutes with scalar
spatial localization even when its magnetization varies with position.
The intrinsic localized spin transport therefore agrees with that of the
reference Hamiltonian, while the exchange torque need not vanish.
The componentwise localization identity
`schwartzComponentVelocityLocalizationFlux_eq_comp1D` holds for any commuting local perturbation.
The general algebraic theorem `localizedQuantityFunctional_eq_symmetrizedCurrentFlux_comp`
identifies that transport with `ConservationLaw.conventionalCurrent` paired
with the differentiated test function, using `SpinHalf.spinMatrix` as the
internal observable. The equality is lifted by `dGamma` directly. No
spin-specific current or representation wrapper is needed.

The smooth exchange-drive model works on a common invariant algebraic domain
without a finite mode cutoff. Separately, `Models.SpinPumping.Interface`
uses the spin-resolved step potential of (S16) on the full real line.
`interfacePotential_memLp` establishes essential boundedness, allowing the
existing scalar self-adjoint Schrödinger Hamiltonian on the Sobolev H² domain
and `LinearPMap.nonrealResolvent` to be used directly.
`interfaceResolvent_eq_solution` characterizes the resolvent by the
inhomogeneous longitudinal equation (S12) with an L² source and the
existing distributional Laplacian. No delta-source kernel or outgoing
real-energy limit is asserted. The general nonreal-resolvent adjoint theorem
supplies the operator counterpart of (S18).
The connection of the step model to completed Fock dynamics, the interface
kernel and boundary matching, transverse momentum integration, infinite-volume
thermal response and metallic RA reduction (S8)–(S9) remain separate targets.
