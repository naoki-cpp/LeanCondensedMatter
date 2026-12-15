# Quantum theory foundations (Track A)

See the [roadmap](../roadmap.md) and [density-state API](../architecture/quantum-density-theory.md).

## Minimal bounded theory

The [postulate layer](../../LeanCondensedMatter/QuantumTheory/Postulates.lean) models states as
positive trace-class operators of trace one on a complex Hilbert space. Observables are
bounded self-adjoint operators. The Born rule assigns `Tr(ρ P(B))` to each measurable
event `B`, and unitary evolution sends `ρ` to `U ρ U†`.

## Bounded one-particle dynamics

For bounded self-adjoint `H₀` and `ℏ > 0`, [`U₀(t) = exp(−itH₀/ℏ)`](../../LeanCondensedMatter/QuantumTheory/LinearResponse/Dynamics/Free.lean)
gives equivalent Schrödinger and Heisenberg expectations and the
[Schrödinger, Heisenberg and von Neumann equations](../../LeanCondensedMatter/QuantumTheory/LinearResponse/Dynamics/EquationsOfMotion.lean)
in any dimension. Observables and densities commuting with `H₀` are stationary.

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

[Stationarity](../../LeanCondensedMatter/QuantumTheory/LinearResponse/Dynamics/Stationarity.lean)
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

[`QuantumTheory.pure`](../../LeanCondensedMatter/QuantumTheory/DensityOperator/Pure.lean)
maps unit vectors to rank-one densities, identifying exactly those related by a global phase.
Unitary conjugation transports these representatives. In any dimension,
[`purity ρ`](../../LeanCondensedMatter/QuantumTheory/DensityOperator/Purity.lean)
is `Tr(ρ²)` in `[0,1]` and equals one exactly for `IsPureDensity ρ`.

## Discrete POVMs and Born probabilities

[Strongly normalized positive effects](../../LeanCondensedMatter/Math/OperatorTheory/POVM/DiscreteMeasure.lean)
(`∑ₘ Fₘ x = x` for every vector) define a POVM without a countability assumption.
For countable outcomes with measurable singletons, [`bornPMF`](../../LeanCondensedMatter/QuantumTheory/POVM/Discrete.lean)
recovers the singleton masses with sum one. For finite such outcomes,
`QuantumTheory.measurementExpectation` of `f : M → ℝ` reduces to a weighted sum and
[`POVM.firstMoment`](../../LeanCondensedMatter/Math/OperatorTheory/POVM/Moment.lean)
represents it. For a finite PVM its restriction to the range of the projection
at `m` is `f(m) I`, even on an infinite-dimensional Hilbert space.

## General measurable POVMs and PVMs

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

## Von Neumann entropy

[`QuantumTheory.vonNeumannEntropy`](../../LeanCondensedMatter/QuantumTheory/Entropy.lean)
is the `ENNReal` sum of `−p log p` over eigenvalues with multiplicity, with
`0 log 0 = 0`. Trace one alone does not imply finite entropy. When `entropyOp ρ`
is trace class (automatic in finite dimension), `IsTraceClass.realTrace` gives the entropy.
The conversion to thermodynamic entropy with Boltzmann's constant is a physical assumption.

## Gibbs states and Helmholtz free energy

**Bounded self-adjoint H.** The invertible `gibbsOp` (`exp(−βH)`) is compact
only in finite dimension. On a nontrivial finite-dimensional space, [`gibbsState`](../../LeanCondensedMatter/QuantumTheory/Gibbs/State.lean)
satisfies [`S(ρβ) = β⟨H⟩β + log Z`](../../LeanCondensedMatter/QuantumTheory/Gibbs/Variational.lean)
for every real `β`. For `β ≠ 0`, `Fβ(ρ) = ⟨H⟩ρ − S(ρ)/β` equals `−log Z/β`
exactly at `ρβ`. This gives a unique minimum for `β > 0`; dividing the
[entropy bound](../../LeanCondensedMatter/QuantumTheory/Gibbs/FreeEnergy.lean)
by `β < 0` reverses the inequality. The physical formula excludes `β = 0`.
See [Jakšić et al., Theorem 2.8(2)](https://web.ma.utexas.edu/mp_arc/c/11/11-99.pdf#page=43).

**Pure-point data.** [Summable Boltzmann weights](../../LeanCondensedMatter/QuantumTheory/Gibbs/Eigenbasis.lean)
on a nonempty Hilbert basis with real energies define a density, counting each
basis vector once. Absolute energy integrability yields the [entropy identity](../../LeanCondensedMatter/QuantumTheory/Gibbs/EigenbasisEntropy.lean).
At `β > 0` the [variational bound](../../LeanCondensedMatter/QuantumTheory/Gibbs/DistributionVariational.lean)
compares energy-integrable distributions, not arbitrary quantum states.
Equality holds exactly for the normalized Gibbs weights, if admissible.
For `β = 1` and `Eₙ = log(n log² n)`, `n ≥ 2`, their mean energy diverges
like `∑ 1/(n log n)` despite finite `Z`.

**Heat operator.** Suppose `K` is bounded linear and `K bₙ = exp(−β Eₙ) bₙ`
on a Hilbert basis indexed by `ℕ`. If `β Eₙ ≥ p log n` eventually for `p > 1`,
then `K` is trace class by the
[p-series test](../../LeanCondensedMatter/QuantumTheory/Gibbs/Boltzmann.lean)
(`Real.summable_one_div_nat_rpow`). [`isTraceClass_heat_of_eventually_log_le`](../../LeanCondensedMatter/QuantumTheory/Gibbs/HeatOperator.lean)
and `heatTrace_eq_eigenbasisPartitionFunction_of_basis_action` then give `Tr K = Z` at that `β`.
This neither constructs `K` from a compact resolvent nor establishes
[Winter's Gibbs hypothesis](https://arxiv.org/pdf/1507.07775#page=7) for every `β > 0`.

## Open work

- Construct heat operators for lower-bounded self-adjoint Hamiltonians with explicit
  domains; prove trace-class normalization under additional spectral hypotheses.
- Extend measurement theory to instruments, state updates and unbounded spectral resolutions.
- Reuse density expectations in completed Fock, KMS and response applications.
- Add a one-dimensional-range criterion or a projective presentation only for a
  consumer that needs more than the phase and purity characterizations.
