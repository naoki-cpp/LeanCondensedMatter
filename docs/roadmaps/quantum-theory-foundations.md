# Quantum theory foundations (Track A)

See the [project roadmap](../roadmap.md) for status across tracks and the
[density-state architecture](../architecture/quantum-density-theory.md) for API ownership.

## Minimal bounded theory

The [postulate layer](../../LeanCondensedMatter/QuantumTheory/Postulates.lean) models states as
positive trace-class operators of trace one on a complex Hilbert space. Observables are
bounded self-adjoint operators. The Born rule assigns `Tr(ρ P(B))` to each measurable
event `B`, and unitary evolution sends `ρ` to `U ρ U†`.

## Bounded one-particle dynamics

Status: `proved` without a finite-dimensional assumption. For bounded self-adjoint `H₀`
and `ℏ > 0`, [free evolution](../../LeanCondensedMatter/QuantumTheory/LinearResponse/Dynamics/Free.lean)
gives `U₀(t) = exp(−itH₀/ℏ)`, equivalent Schrödinger and Heisenberg expectations,
and the [Schrödinger, Heisenberg and von Neumann equations](../../LeanCondensedMatter/QuantumTheory/LinearResponse/Dynamics/EquationsOfMotion.lean).
An observable commuting with `H₀` has constant expectation; a density operator
commuting with `H₀` is stationary.

**General unitary groups.** `heisenbergEvolution U t` sends `A` to `U(t)† A U(t)`.
Composition, norm preservation and relative-time commutator identities require only
a one-parameter unitary group. The [Stone correspondence](../../LeanCondensedMatter/Math/OperatorTheory/Unbounded/ResolventEvolution.lean)
uses strong continuity. The generator is unique, with domain exactly the vectors whose
orbits are differentiable at zero. Supply the physical time scale in the generator
(`H₀/ℏ`), not just in the response prefactor. Position, momentum, particle number and
charge require representation data, not just a Hilbert space.

**Scalar response.** For bounded `A,B`, the commutator kernel at `(t,0)` is continuous
under either of two sets of hypotheses:

- A [norm-continuous orbit of A](../../LeanCondensedMatter/QuantumTheory/LinearResponse/Response/RetardedSusceptibility.lean)
  suffices for a general normalized continuous functional.
- For a [density state with a supplied diagonalizing basis](../../LeanCondensedMatter/QuantumTheory/LinearResponse/Response/DensitySusceptibility.lean),
  strong continuity of `U` suffices, without stationarity or operator-norm continuity.

Stationarity reduces the two-time kernel to a lag. For `η > 0`, almost-everywhere strong
measurability of the positive-lag kernel suffices for [adiabatic integrability](../../LeanCondensedMatter/QuantumTheory/LinearResponse/Frequency/Integrability.lean).
Integrability of the weighted lag kernel gives the [observation-time limit](../../LeanCondensedMatter/QuantumTheory/LinearResponse/Frequency/InfiniteTime.lean)
of the transform, not removal of the regulator.

**Finite-time perturbations.** The [Kubo formula](../../LeanCondensedMatter/QuantumTheory/LinearResponse/Response/KuboFormula.lean)
differentiates the interaction-picture Dyson expectation at zero coupling for
a bounded, interval-integrable interaction-picture perturbation, self-adjoint
almost everywhere on the observation interval, and a differentiable observable path.
The [density first variation](../../LeanCondensedMatter/QuantumTheory/LinearResponse/Perturbation/DensityFirstVariation.lean)
is trace class and yields the same commutator term under trace pairing;
this does not assert trace-norm differentiability.
For [source coupling](../../LeanCondensedMatter/QuantumTheory/LinearResponse/Response/SourceCoupling.lean)
`V(s) = −f(s) B` with real `f` and self-adjoint `B`, the retarded convolution uses
`(i/ℏ)⟨[A(t),B(s)]⟩` for `s ≤ t`.
The contact term is the expectation of the freely evolved observable derivative,
including any source-profile factor once. It is not the equal-time value of the kernel.
[Dyson unitarity](../../LeanCondensedMatter/QuantumTheory/LinearResponse/Perturbation/Unitary.lean)
uses a continuous interaction-picture perturbation with a finite-window bound
and pointwise self-adjointness there. For unbounded `H₀`, identifying full evolution
with that of `H₀ + λV(t)` still needs a domain argument. Unbounded perturbations
and currents are outside this theorem.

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
`QuantumTheory.measurementExpectation` reduces to a weighted sum and
[`POVM.firstMoment`](../../LeanCondensedMatter/Math/OperatorTheory/POVM/Moment.lean)
represents it. For a PVM the first moment acts by the outcome value on each
singleton projection's range. The Hilbert space need not be finite-dimensional.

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

**Bounded Hamiltonian.** For bounded `H`, `gibbsOp` is the invertible exponential
`exp(−βH)`, so compactness forces finite dimension. On a nontrivial finite-dimensional space,
[`gibbsState`](../../LeanCondensedMatter/QuantumTheory/Gibbs/State.lean) exists for
every real `β` and satisfies [`S(ρβ) = β⟨H⟩β + log Z`](../../LeanCondensedMatter/QuantumTheory/Gibbs/Variational.lean).
For `β ≠ 0`, `Fβ(ρ) = ⟨H⟩ρ − S(ρ)/β` equals `−log Z/β` exactly at `ρβ`.
For `β > 0` this is the unique **minimum**. Dividing the
[entropy bound](../../LeanCondensedMatter/QuantumTheory/Gibbs/FreeEnergy.lean)
by negative `β` reverses the inequality. At `β = 0` this free-energy formula is undefined.
See [Jakšić et al., Theorem 2.8(2)](https://web.ma.utexas.edu/mp_arc/c/11/11-99.pdf#page=43).

**Pure-point data.** For a nonempty Hilbert basis and real energies,
[summable Boltzmann weights](../../LeanCondensedMatter/QuantumTheory/Gibbs/Eigenbasis.lean)
define a density without constructing a Hamiltonian. Count each basis vector once,
including degeneracies. Absolute integrability of energy in this distribution yields
the [entropy identity](../../LeanCondensedMatter/QuantumTheory/Gibbs/EigenbasisEntropy.lean).
At `β > 0` the [variational bound and equality criterion](../../LeanCondensedMatter/QuantumTheory/Gibbs/DistributionVariational.lean)
compare normalized energy-level distributions with absolutely integrable energy.
Attainment requires the Gibbs distribution itself to have finite absolute mean energy.
This is not a variational theorem for arbitrary noncommuting density operators.

**Heat operator.** Given `K bₙ = exp(−β Eₙ) bₙ` on a Hilbert basis indexed by `ℕ`,
an eventual bound `β Eₙ ≥ p log n` with `p > 1` implies trace class by the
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
