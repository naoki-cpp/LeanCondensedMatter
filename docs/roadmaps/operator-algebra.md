# Operator analysis (Track C)

Track C owns dimension-independent analytic infrastructure used by quantum theory, transport, and
second quantization.

## Quadratic normalization

`Math/RingTheory/Idempotents/Involution.lean` owns quadratic normalization to an involution and shifted
projector eigenvalue identities. Half-sums of involutions are idempotent whenever two is invertible
in the scalar field; complementary half-sums resolve the identity for arbitrary algebra elements.
`Algebra.involution_half_sums_completeOrthogonalIdempotents` gives orthogonality for complete
families of pairwise opposite involutions. The two-band API supplies the normalized involutions
from the quadratic-energy identity.

## Fixed-sign commutator algebra

The ordinary associative commutator is available through Mathlib's
Lie bracket `⁅A, B⁆ = A * B - B * A`. The standard q-commutator
`ScalarExchange.qCommutator` in `Math/Algebra/QCommutator.lean`
expresses `A * B - ζ • (B * A)` for complex algebras, with the ordinary
bracket recovered at `ζ = 1`. Second-quantization consumers select
the exchange scalar through `Statistics.zetaInt`.

## Infinite sums and spectral analysis

`Math/Analysis/InfiniteSum/` provides finite-support product summation (`FinsuppProduct.lean`)
and normalization of summable real weights (`Normalization.lean`). Reindexing, fiberwise sums,
and justified countable-sum exchange use Mathlib directly.

`Math/OperatorTheory/Spectral/` provides compact self-adjoint spectral decomposition with countable
nonzero spectrum, finite multiplicities, eigenvector reconstruction, kernel completion, arbitrary
Hilbert-basis comparison, and positivity results.

These layers are physics-independent.

## Trace class

`CFC.abs T` is the canonical operator absolute value
`|T| = (T† T)^(1/2)`. The project therefore does not define a second operator-absolute-value
wrapper. General trace-class membership is based on summability of the nonnegative Hilbert-basis
diagonal of `CFC.abs T`.

For bounded `T`, `ContinuousLinearMap.exists_polarPartialIsometry` gives a contraction
`U` with `U U† U = U`, `U |T| = T` and `U† T = |T|`. The construction uses Mathlib's
isometric extension and orthogonal projection onto the closure of the range of `|T|`.
This is the bounded-operator case of [Nayak, Corollary 2.2](https://arxiv.org/pdf/1707.04378#page=5);
the public statement does not assert uniqueness or identify the final projection.

Basis independence is reduced to the existing Hilbert--Schmidt layer: the diagonal term
`⟨eᵢ, |T| eᵢ⟩` equals `‖CFC.sqrt (CFC.abs T) eᵢ‖²`. Accordingly,
`ContinuousLinearMap.IsTraceClass T` is owned by Hilbert--Schmidt membership of
`CFC.sqrt (CFC.abs T)`, while `IsTraceClassWrt d T` is the equivalent diagonal criterion in a
chosen Hilbert basis. Basis choices remain witnesses rather than mathematical data stored in the
operator property.

The self-adjoint spectral formulas use `IsTraceClass T` and explicit self-adjointness. `IsTraceClass.hasSum_eigenvalues_realTrace` supplies the eigenvalue-sum formula directly. The neutral Hilbert-basis diagonal operator construction is owned by
`Math/OperatorTheory/Diagonal.lean`.

For `hT : IsTraceClass T`, `hT.traceNorm` is the basis-independent trace norm, defined from the
canonical squared Hilbert--Schmidt norm of `sqrt(|T|)`. Its Hilbert-basis diagonal formula is
exposed directly, without a second basis-relative trace-norm wrapper. The compact self-adjoint specialization identifies general trace-class membership with absolute
spectral summability and the general trace norm with the absolute eigenvalue sum. For positive trace-class operators, that trace norm agrees with the spectral trace. The basis-independent
general complex trace is the absolutely convergent Hilbert-basis diagonal sum and agrees, on compact
self-adjoint operators, with the real spectral trace after coercion to `ℂ`.

## Hilbert--Schmidt operators

`Math/OperatorAlgebra/Ideals/HilbertSchmidt.lean` provides basis-independent Hilbert--Schmidt membership, adjoint
invariance, closure under bounded composition, compactness, the canonical squared norm with direct
Hilbert-basis `Summable`/`HasSum` formulas, the pairing `innerHS`, and comparison with spectral trace
on the compact self-adjoint overlap.

General non-self-adjoint trace-class membership and its canonical trace norm are defined from the
Hilbert--Schmidt layer in `TraceClass/General.lean`. `TraceClass/Trace.lean` owns the
characterization `T = A† B`, the bound `‖T‖₁ ≤ ‖A‖_HS ‖B‖_HS` (`traceNorm_le_sqrt_normSq_mul_of_factorization`), and a factorization
satisfying `‖A‖²_HS = ‖B‖²_HS = ‖T‖₁`. Compactness follows from factorization independently of the trace-value definition. `TraceClass/Ops.lean` owns membership closure under
addition, scalar multiplication, adjoint, and bounded multiplication, with the corresponding
trace and trace-norm laws. The trace norm is adjoint-invariant and contractive under left/right multiplication by
contractions. The general operator-norm-weighted left/right ideal bounds are also proved. The canonical
complex trace is exposed through direct Hilbert-basis
`Summable`, `HasSum`, and `tsum` theorems and is cyclic for a trace-class factor and a bounded
factor. General adjoint conjugation preserves trace class, and trace invariance under
`U†U = 1` is derived directly from that cyclicity. The trace-class operators form `traceClassSubmodule`, with a linear trace and scalar-valued trace-norm laws. A complete trace-norm space and general finite-rank approximation are separate targets (R026). Do not infer them from membership closure or the operator-norm topology.

## Fredholm determinant

For absolutely summable diagonal coefficients,

```text
Fredholm.diagonalDet coeff = ∏' i, (1 + coeff i)
```

is proved with convergence, reindexing invariance, finite-support/index reductions, exact zero
characterization, and kernel consequences. The finite-dimensional diagonal specialization is proved
equal to Mathlib's ordinary determinant.

This does not yet define a Fredholm determinant for arbitrary trace-class operators. See
[`fredholm-determinant.md`](fredholm-determinant.md) for the missing general trace-class prerequisites.

## Functional calculus and bounded Dyson theory

`Math/OperatorTheory/Spectral/FunctionalCalculus.lean` owns the eigenvector functional-calculus laws used by
Gibbs and entropy constructions. `Math/OperatorAlgebra/Ideals/Compact.lean` owns preservation of compactness
under continuous functional calculus for functions vanishing at zero.

`Math/Analysis/Dyson/` owns generic Banach-algebra Dyson coefficients, factorial bounds, summability,
Volterra equations, uniqueness, and constant-generator exponential identification. Its canonical
analytic seam is `Dyson.BoundedInteraction`, which keeps the weak identity estimate `‖1‖ ≤ 1`, a
nonnegative majorant, and the interaction norm bound explicitly scoped to `[0, β]`;
`Dyson.ContinuousBoundedInteraction` adds the global continuity required by the Volterra theory.
Neither structure asserts a bound outside the finite interval or strengthens the ambient norm
classes. Quantum and SecondQuantization modules instantiate these hypotheses rather than duplicating
the analytic proof wiring.

## Domain-aware and completed-space analysis

Domain-aware unbounded infrastructure is no longer wholly absent. The repository contains
`LinearPMap`-based unbounded operator tools. Completed-space second quantization provides explicit
maximal diagonal domains with dense-domain/closedness/adjoint/self-adjointness results for real
weights, bounded completed CAR operators, and densely defined closed bosonic weighted shifts whose
creation and annihilation maps are mutual adjoints. Equal-mode mixed bosonic ladder products are
identified on the maximal single-mode number-operator domain. The project also supplies exact
domain-aware composition of two `LinearPMap` operators; the completed bosonic quartic vertex uses
this composition to form the ordered four-ladder monomial without suppressing intermediate domain
conditions. Finite quartic interactions are also defined on the common intersection of their vertex
domains, with a dense algebraic core and algebraic/completed compatibility.

These results do not amount to a general unbounded spectral theory. Mathlib's
`LinearPMap.comp` requires the full inner domain to map into the outer domain;
the project-local `LinearPMap.compOnNaturalDomain` instead restricts to the natural
operator-product domain in `Math/LinearAlgebra/LinearPMap/Composition.lean`, using
Mathlib's composition on the restricted inner map. This agrees with the usual domain
of an operator product in [Teschl, *Mathematical Methods in Quantum Mechanics*,
2nd ed., §2.2](https://radon.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=78).
The current project has not established a general unbounded functional calculus,
spectral-measure calculus, semibounded quadratic-form framework, or positive
heat-semigroup construction from arbitrary self-adjoint unbounded generators.

The project-local resolvent/Cayley/Stone line proves both directions of the real-time correspondence (R053). `unitaryGroupGenerator_isSelfAdjoint` constructs a self-adjoint generator from a strongly continuous unitary group; `unitaryGroupGenerator_stoneEvolutionUnitaryGroup` and `stoneEvolutionUnitaryGroup_unitaryGroupGenerator` identify the two constructions as inverses, including the exact generator domain. `nonrealResolvent_apply_eq_laplace_integral` and `nonrealResolvent_apply_eq_laplace_integral_neg_time` give the vector Laplace formulas in the upper and lower half-planes. This does not supply unbounded spectral functional calculus or define `exp (-β H)`. In particular, the heat operator must not be
introduced by formally analytically continuing Stone evolution or by a power series of unbounded
operator products.
The public package is `Math/OperatorTheory/Unbounded.lean`. `BoundedResolvent.lean` owns
bounded nonreal resolvents and Cayley theory; `ResolventApproximation.lean` owns bounded
resolvent approximations; `ResolventEvolution.lean` owns the construction of strongly continuous
unitary evolution, its convergence, domain transport and generator proofs. The package also
exports the adjoint and natural-domain composition modules.

For general normal Gibbs states the existing equilibrium boundary is **heat-operator first** rather than Hamiltonian first (R013). The quantum layer may accept, at a fixed
`β > 0`, a bounded positive heat operator `Kβ` together with general trace-class data and
nonzeroness. Positivity plus trace class and nonzeroness imply strictly positive spectral trace, and
`DensityOperator.normalizePositive` is the canonical normalization boundary. The statement that
`Kβ = exp (-β H)` for a semibounded unbounded self-adjoint Hamiltonian belongs to
the upstream domain-aware analysis layer and must retain the Hamiltonian domain and lower-bound
assumptions explicitly. A future heat-semigroup or unbounded functional-calculus implementation can
supply that bridge without changing the density-state normalization API.

The pure-point construction with explicit summability remains the spectral-data specialization, not a second
general interface. Its compatibility theorem with the heat-operator boundary should require a
Hilbert basis `b` and energies `E` for which the supplied heat operator satisfies

```text
Kβ (b i) = exp (-β E i) • b i
```

The quantum Gibbs layer now uses this basis action at the general trace-class boundary:
`ContinuousLinearMap.isTraceClass_iff_summable_diagonal_weights` identifies `IsTraceClass Kβ` exactly
with Boltzmann summability, and
`heatTrace_eq_eigenbasisPartitionFunction_of_basis_action` identifies the canonical complex trace
with the pure-point partition function. `isTraceClass_heat_of_eventually_log_le` also proves trace-classness of a supplied heat operator with a natural-number-indexed eigenbasis when β Eₙ ≥ p log n eventually for some p > 1. It is a sufficient growth criterion, not a construction of the heat operator. For explicit pure-point heat data,
`inv_partition_smul_heat_eq_eigenbasisGibbsDensityOperator_op` gives the direct operator-level
normalization identity. `DensityOperator.normalizePositive` remains the canonical normalization
boundary for arbitrary positive nonzero trace-class heat data, but the explicit pure-point
compatibility theorem no longer needs to route through it. A general spectral-data-first boundary
should still wait for a genuine spectral-measure/functional-calculus API rather than extending the
pure-point representation beyond what it proves.

The current Gibbs variational and uniqueness proofs do **not** extend to this boundary merely by
replacing the normalized state. They quantify over an arbitrary density operator and use bounded
Hamiltonian matrix elements on every density eigenvector, together with spectral Jensen for the
bounded operator exponential. For unbounded pure-point energy data, the existing
`EigenbasisGibbsEnergyIntegrable` condition controls only the Gibbs distribution itself; it does not
define finite energy for an arbitrary competing density state. A genuine extension therefore needs
a competitor-side finite-energy/domain condition and an inequality mechanism that remains valid
there. In the diagonal/classical subcase this can be developed directly from countable probability
weights and energy summability; a fully quantum noncommuting variational principle requires
additional unbounded relative-entropy/form-domain or lower-semicontinuity infrastructure. The
bounded uniqueness proof uses the finite-dimensional equality criterion for spectral Jensen,
so it should remain in the bounded `Observable` layer until such infrastructure exists.

The following remain open or only partially covered:

- trace-class completeness and the broader Schatten hierarchy;
- the Hamiltonian-to-heat bridge for semibounded unbounded self-adjoint operators;
- unbounded self-adjoint functional calculus or equivalent heat-semigroup infrastructure;
- compact-resolvent criteria implying trace-class heat operators;
- closed-form mixed-mode and quartic bosonic weighted-domain characterizations beyond exact
  partial-map composition;
- completed interacting-Hamiltonian domain and analytic control beyond finite interaction sums;
- general interacting completed-space Dyson theory;
- infinite-volume and thermodynamic limits.

Unbounded objects must retain explicit domains; no result should obtain them by coercing an
unbounded operator to a bounded continuous map.
