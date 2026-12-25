# Quantum theory foundations (Track A)

See the [roadmap](../roadmap.md) and [density-state API](../architecture/quantum-density-theory.md).

## Minimal bounded theory

States are positive trace-class operators of trace one on a complex Hilbert
space. Observables are bounded self-adjoint operators. The
[postulates](../../LeanCondensedMatter/QuantumTheory/Postulates.lean)
assign probability `Tr(ρ P(B))` to a measurable event `B` of a positive
operator-valued measure (POVM) and evolve `ρ` to `U ρ U†` for unitary `U`.
The construction checks that conjugation preserves the state conditions;
the probability and evolution rules themselves are [physical inputs](../architecture/quantum-density-theory.md#physical-postulate-boundary).
The roadmap's `proved` status refers to the formal construction and checked
consequences, not a proof of the physical postulates.

## Bounded one-particle dynamics

For bounded self-adjoint `H₀` and `ℏ > 0`, [`U₀(t) = exp(−itH₀/ℏ)`](../../LeanCondensedMatter/QuantumTheory/Dynamics/Free.lean)
gives equivalent Schrödinger and Heisenberg expectations and the
[Schrödinger, Heisenberg and von Neumann equations](../../LeanCondensedMatter/QuantumTheory/Dynamics/EquationsOfMotion.lean)
in any dimension. Observables and densities commuting with `H₀` are stationary.

The [pointwise generator](../../LeanCondensedMatter/Math/Analysis/Calculus/InfinitesimalGenerator.lean)
differentiates an observed orbit at zero. For a unitary action, the
[physical generator](../../LeanCondensedMatter/QuantumTheory/Dynamics/UnitaryGenerator.lean)
on a differentiable vector is ℏ times the partial operator
`LinearPMap.unitaryGroupGenerator`, which already includes the factor i.
The bounded Hamiltonian agrees with this scaled operator on every vector.
The [one-dimensional continuum interface](../../LeanCondensedMatter/QuantumMechanics/SingleParticle/Continuum/Evolution/Interface1D.lean)
stores the unitary homomorphism directly. Its Schrödinger equation gives
the identity on H². The Stone construction composes the unitary group
with the additive map `t ↦ t / ℏ`.

For any one-parameter unitary group, `heisenbergEvolution U t` sends `X` to
`Xₜ = U(t)† X U(t)`. Composition, norm preservation and relative-time identities
need no continuity. With strong continuity the [Stone correspondence](../../LeanCondensedMatter/Math/OperatorTheory/Unbounded/ResolventEvolution.lean)
gives a unique self-adjoint generator (`H₀/ℏ` for `U₀`) on exactly the vectors
with differentiable orbits at zero. Position, momentum, particle number and
charge require representation data.

**Scalar response.** The commutator kernel at `(t,0)` is continuous for bounded `A,B` if

- [A's orbit is norm-continuous](../../LeanCondensedMatter/QuantumTheory/LinearResponse/Response/RetardedSusceptibility.lean)
  and the [continuous linear functional](../../LeanCondensedMatter/Math/FunctionalAnalysis/NormalizedFunctional.lean)
  satisfies `φ(I) = 1` (positivity is not assumed), or
- [the density is diagonal in a supplied Hilbert basis](../../LeanCondensedMatter/QuantumTheory/LinearResponse/Response/DensitySusceptibility.lean)
  and `U` is strongly continuous.

Neither continuity result needs stationarity. At `η > 0`, [adiabatic integrability](../../LeanCondensedMatter/QuantumTheory/LinearResponse/Frequency/Integrability.lean)
is equivalent to a.e. strong measurability of the kernel on positive lags.
The [infinite observation-time limit](../../LeanCondensedMatter/QuantumTheory/LinearResponse/Frequency/InfiniteTime.lean)
for an integrable weighted kernel does not remove the regulator.

**Finite-time response.** For `t ≥ 0`, the [Kubo formula](../../LeanCondensedMatter/QuantumTheory/LinearResponse/Response/KuboFormula.lean)
assumes a bounded, interval-integrable interaction-picture perturbation,
self-adjoint almost everywhere on `[0,t]`, and operator-norm differentiability
of the measured `A(λ)` at zero. For [`λV(s) = −λ f(s) B`](../../LeanCondensedMatter/QuantumTheory/LinearResponse/Response/SourceCoupling.lean)
with real `f` and self-adjoint `B`, the expectation's derivative at `λ = 0` is

```text
∫₀ᵗ f(s) χ_{A(0),B}(t,s) ds + ⟨A′ₜ(0)⟩,   χ_{A,B}(t,s) = (i/ℏ)⟨[Aₜ,Bₛ]⟩  (s ≤ t).
```

[Stationarity](../../LeanCondensedMatter/QuantumTheory/Dynamics/Stationarity.lean)
reduces the two-time integral to a convolution. The contact term is not fixed by
the measured kernel. For the [time derivative of a bounded displacement D](../../LeanCondensedMatter/QuantumTheory/LinearResponse/Frequency/FiniteTime.lean)
with `A(0) = (i/ℏ)[H₀,D]` and `A′(0) = f(t)(i/ℏ)[−B,D]`, it equals `f(t) χ_{D,B}(t,t)`:
the **displacement** kernel, with the profile included once.

The [density variation](../../LeanCondensedMatter/QuantumTheory/LinearResponse/Perturbation/DensityFirstVariation.lean)
is trace class and gives the same commutator under trace pairing. The derivative
is proved in operator norm, not trace norm. [Dyson unitarity](../../LeanCondensedMatter/QuantumTheory/LinearResponse/Perturbation/Unitary.lean)
uses a globally continuous interaction-picture perturbation, self-adjoint
pointwise on the window. Unbounded perturbations and currents are excluded.
For unbounded `H₀`, identifying the dynamics of `H₀ + λV(t)` needs a domain argument.

## Density operators, physical pure states, expectations, and purity

[`DensityOperator.expectation`](../../LeanCondensedMatter/QuantumTheory/DensityOperator/Expectation.lean)
is the normalized, positive, contractive functional `A ↦ Tr(ρ A)`, real on self-adjoint `A`.
Spectral and diagonal sums use summability, not countability of the ambient basis.
The ordinary matrix trace is the finite-dimensional specialization.

### Purity as a spectral sum

For a density operator `ρ`, [purity](../../LeanCondensedMatter/QuantumTheory/DensityOperator/Purity.lean)
is `Tr(ρ²) = ∑ᵢ pᵢ²`, counting eigenvalues with multiplicity.
`DensityOperator.hasSum_eigenvalue_sq` gives the sum. Since `pᵢ ≥ 0` and
`∑ᵢ pᵢ = 1`, purity lies in `[0,1]`; a unit vector's projector attains one.

### Pure states and maximal purity

A density operator has purity one exactly when it is a rank-one projector.
Equality forces a single nonzero eigenvalue, equal to one, in any dimension
([`isPureDensity_iff_purity_eq_one`](../../LeanCondensedMatter/QuantumTheory/DensityOperator/Purity.lean)).
[`QuantumTheory.pure`](../../LeanCondensedMatter/QuantumTheory/DensityOperator/Pure.lean)
identifies exactly the unit vectors related by a global phase. Unitary
conjugation transports these representatives.

## Measurement probabilities and state updates

A positive operator-valued measure (POVM) gives event probabilities, not
a unique state after the measurement. A projection-valued measure (PVM)
has projections as its effects.

### Discrete POVMs and Born probabilities

[Strongly normalized positive effects](../../LeanCondensedMatter/Math/OperatorTheory/POVM/DiscreteMeasure.lean)
(`∑ₘ Fₘ x = x` for every vector) define a POVM without a countability assumption.
For countable outcomes with measurable singletons, [`bornPMF`](../../LeanCondensedMatter/QuantumTheory/POVM/Discrete.lean)
recovers the singleton masses with sum one. For finite such outcomes,
`QuantumTheory.measurementExpectation` of `f : M → ℝ` reduces to a weighted sum and
[`POVM.firstMoment`](../../LeanCondensedMatter/Math/OperatorTheory/POVM/Moment.lean)
represents it. For a finite PVM its restriction to the range of the projection
at `m` is `f(m) I`, even on an infinite-dimensional Hilbert space.

### General measurable POVMs and PVMs

Scalar vector measures encode weak countable additivity. Their density spectral
mixture gives the [Born measure](../../LeanCondensedMatter/QuantumTheory/POVM/Measure.lean),
which realizes the trace rule and respects measurable pushforwards. A real
measurement mean is a Bochner integral. Its trace formula requires integrability
and an observable satisfying `POVM.RepresentsFirstMoment`.

For bounded self-adjoint operators, Riesz–Markov–Kakutani gives the
[vector measures](../../LeanCondensedMatter/Math/OperatorTheory/Spectral/ScalarMeasure.lean)
from continuous functional calculus. Their cyclic L² construction gives a
[spectral PVM](../../LeanCondensedMatter/Math/OperatorTheory/POVM/SpectralResolution.lean)
that represents the spectral coordinate by the operator itself. [Born integrals](../../LeanCondensedMatter/QuantumTheory/POVM/SpectralResolution.lean)
of bounded measurable real functions have a trace formula. In finite dimension,
pushing the eigenbasis PVM forward by eigenvalue merges degenerate labels:
an eigenspace projection need not have rank one.

### Open measurement targets

- In finite dimensions, construct a finite instrument: completely positive
  maps `Φₘ` whose sum preserves trace. Derive effects `Fₘ` satisfying
  `pₘ = Tr(Φₘ(ρ)) = Tr(ρ Fₘ)`. For `pₘ > 0`, prove that `Φₘ(ρ)/pₘ` is a state.
  Compare the identity and a bit flip on a qubit: each has one outcome
  with effect `I`, yet the outputs for `|0⟩` differ.
  See [Watrous, Eqs. (2.258)–(2.261)](https://cs.uwaterloo.ca/~watrous/TQI/TQI.double.pdf#page=60).
- For unbounded self-adjoint operators, construct a spectral PVM on the real
  line. Recover the operator domain by finiteness of the vector measure's
  second moment. This is distinct from integrability of a measurement mean.

## Von Neumann entropy

[`QuantumTheory.vonNeumannEntropy`](../../LeanCondensedMatter/QuantumTheory/Entropy.lean)
sums `−p log p` over eigenvalues with multiplicity and `0 log 0 = 0`.
The result lies in `[0,∞]`: a trace-one density can have infinite entropy.

When `entropyOp ρ` is trace class (automatic in finite dimension),
`IsTraceClass.realTrace` gives the entropy. For a diagonal density, a summable
entropy series suffices. Establish finiteness before using `ENNReal.toReal`;
the mathematical entropy does not include Boltzmann's constant.

## Gibbs states and Helmholtz free energy

### Finite-dimensional Gibbs states

For a bounded self-adjoint Hamiltonian `H`, `exp(−βH)` is invertible and
can be compact only in finite dimension. On a nonzero finite-dimensional
space the normalized Gibbs state is `ρβ = exp(−βH)/Z` with
`Z = Tr(exp(−βH))`.

[`gibbsState`](../../LeanCondensedMatter/QuantumTheory/Gibbs/State.lean)
satisfies [`S(ρβ) = β⟨H⟩β + log Z`](../../LeanCondensedMatter/QuantumTheory/Gibbs/Variational.lean)
for every real `β`. For `β ≠ 0`, `Fβ(ρ) = ⟨H⟩ρ − S(ρ)/β` equals `−log Z/β`
exactly at `ρβ`. This gives a unique minimum for `β > 0`; dividing the
[entropy bound](../../LeanCondensedMatter/QuantumTheory/Gibbs/FreeEnergy.lean)
by `β < 0` reverses the inequality. The physical formula excludes `β = 0`.
See [Jakšić et al., Theorem 2.8(2)](https://web.ma.utexas.edu/mp_arc/c/11/11-99.pdf#page=43).

### Pure-point Gibbs distributions

[Summable Boltzmann weights](../../LeanCondensedMatter/QuantumTheory/Gibbs/Eigenbasis.lean)
`exp(−β Eᵢ)` on a nonempty Hilbert basis define a density, counting each
basis vector once. Write `Z` for their sum. Absolute integrability of the
energy under the normalized weights yields the
[entropy identity](../../LeanCondensedMatter/QuantumTheory/Gibbs/EigenbasisEntropy.lean).

For `β > 0` consider [diagonal distributions](../../LeanCondensedMatter/QuantumTheory/Gibbs/DistributionVariational.lean)
with `∑ᵢ pᵢ |Eᵢ| < ∞`, not arbitrary quantum states. Their Helmholtz free
energy is bounded below **iff** `Z` converges: finite-support Gibbs laws
test every finite partial sum. In that case all competitors have finite
Shannon entropy, and the infimum is `−log Z/β`. It is attained **iff**
the Gibbs law itself has finite absolute mean energy, and then uniquely.
For `β = 1` and `Eₙ = log(n log² n)`, `n ≥ 2`, the Gibbs mean energy diverges
like `∑ 1/(n log n)` despite finite `Z`.

See [heat operators](operator-algebra.md#heat-operators-and-gibbs-states)
for the trace criterion when the action on a basis is given, and the separate
problem of constructing that operator.

## Open work

- Reuse density expectations in completed Fock, KMS and response applications.
- Add a one-dimensional-range criterion or a projective presentation only for a
  consumer that needs more than the phase and purity characterizations.
