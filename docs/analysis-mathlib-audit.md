# Analysis inventory against pinned Mathlib

Current mapping between project analysis infrastructure and the repository-pinned Mathlib revision
`v4.36.0` ([pinned source](https://github.com/leanprover-community/mathlib4/tree/fc4f59e577feb1a4956671bc04ac18aaaf8cd842)). This document describes the present project API.
The selected overlap assessment below is a source-level check against this revision.
Other non-overlap classifications are provisional until their upstream counterparts and project consumers
have been rechecked; absence of a known replacement is not an exhaustive Mathlib search.

## Classification

- **Mathlib-owned:** the project uses the Mathlib declaration directly.
- **Thin project corollary:** a small wrapper crosses a useful scalar, coercion, or namespace boundary.
- **Project-specific:** no pinned-Mathlib declaration provides the required theorem or packaging.
- **Upstream candidate:** general-purpose project code that may be suitable for Mathlib.

## Mathlib-owned foundations

The project uses Mathlib directly for:

- bounded and compact continuous linear maps;
- compactness under bounded composition through `IsCompactOperator.comp_clm` and `IsCompactOperator.clm_comp`;
- positivity under adjoint conjugation through `ContinuousLinearMap.IsPositive.conj_adjoint`;
- finite-dimensional matrix trace and orthonormal-basis formulas;
- Hilbert-basis norm-square Parseval via `HilbertBasis.hasSum_norm_sq_inner`, derived from `lp.hasSum_norm` and `HilbertBasis.repr_apply_apply`;
- finite-dimensional determinants through `ContinuousLinearMap.det`;
- infinite products through `HasProd`, `Multipliable`, and `tprod`;
- convergence of `∏' i, (1 + coeff i)` from `Summable (fun i => ‖coeff i‖)` through
  `multipliable_one_add_of_summable`;
- self-adjoint operator spectrum and eigenspaces;
- continuous functional calculus on C⋆-algebras;
- Bochner integration and interval integrals;
- power series and elementary complex/real analysis;
- general incidence algebras and Möbius inversion;
- polynomial evaluation on eigenvectors through `Module.End.aeval_apply_of_mem_apply_eq_smul`;
- scalar eigenspace transport through `Module.End.eigenspace_div`.

Project modules must not duplicate these APIs under compatibility names.

## Thin retained corollaries

The following remain because their statements match recurring project boundaries:

| Project declaration | Mathlib basis | Purpose |
|---|---|---|
| `cfc_apply_eigenvector` | continuous functional calculus and spectral mapping | Evaluate a continuous scalar function on an eigenvector. |

## Project-specific infinite-sum infrastructure

`Math/Analysis/InfiniteSum/` owns:

- finite products of absolutely summable series indexed by `Finsupp` (`FinsuppProduct.lean`);
- normalization of real families (`Normalization.lean`), including
  absolute summability of `Real.normalizedWeight` for every input, unit mass under a nonzero total,
  nonnegativity under nonnegative weights, and invariance under nonzero common scaling.

Fiberwise sums use `Equiv.prodComm`, `Equiv.hasSum_iff`, and `HasSum.prod_fiberwise`
directly. Strict comparison with a proper subseries uses Mathlib's subtype/complement sum
identity and positivity of the omitted subseries.

These modules are physics-independent.

The diagonal Fredholm slice reuses Mathlib's infinite-product convergence and reindexing APIs
directly. No new generic infinite-product theorem was needed for the current vertical slice.

## Project-specific compact spectral packaging

Mathlib supplies eigenspaces and compact-operator primitives but not the complete package required by
the repository. `Math/OperatorTheory/Spectral/` provides:

- the nonzero real eigenvalue index with multiplicity;
- a countable orthonormal eigenvector family;
- reconstruction of compact self-adjoint operators;
- kernel/orthogonal-complement decomposition;
- Hilbert-basis comparison theorems.

## Trace-class APIs

`ContinuousLinearMap.IsTraceClass T` is the project-local general non-self-adjoint trace-class
membership predicate. It is defined by Hilbert--Schmidt membership of
`CFC.sqrt (CFC.abs T)` and is equivalent, in every Hilbert basis, to summability of the
nonnegative diagonal of `|T|`.

The spectral specialization uses `IsTraceClass T` with explicit self-adjointness. Compactness and absolute spectral summability are derived.

`Math/OperatorAlgebra/TraceClass/General.lean` owns general membership, the Hilbert-basis criterion,
the canonical trace norm, and its diagonal and polar-factor formulas.
`Math/OperatorAlgebra/TraceClass/Trace.lean` owns the characterization `T = A† B`,
the bound `‖T‖₁ ≤ (‖A‖²_HS + ‖B‖²_HS) / 2`, the sharp factorization with both squared
Hilbert--Schmidt norms equal to the trace norm, and compactness, together with the direct diagonal
`Summable`/`HasSum`/`tsum` API, basis independence, and the canonical complex trace.
`Math/OperatorAlgebra/TraceClass/Ops.lean` owns additive/scalar/adjoint closure, bounded left/right
ideal closure, complex-trace linearity and cyclicity, adjoint-conjugation invariance, and the
corresponding trace-norm identities, ideal bounds, triangle inequality, and trace modulus bound.
`Math/OperatorAlgebra/TraceClass/Spectral.lean` owns spectral summability, the bundled
self-adjoint specialization, spectral trace identities, and the compact self-adjoint characterizations
of general trace-class membership, trace norm, and complex trace.

`Math/OperatorTheory/Diagonal.lean` owns the neutral Hilbert-basis diagonal construction, including
the absolutely summable rank-one series, basis action, compactness, and positivity for nonnegative
real coefficients. `HilbertBasis.isCompactOperator_diagonalOp` combines the project rank-one lemma
with Mathlib’s `HasSum.mem` and `isClosed_setOfPred_isCompactOperator` in the operator norm.

The basis-independent general complex trace is `IsTraceClass.trace`. For self-adjoint
trace-class operators, `IsTraceClass.realTrace` transports that proved-real scalar losslessly to
`ℝ` through `Complex.selfAdjointEquiv`.
`IsTraceClass.hasSum_eigenvalues_realTrace` identifies this value with the eigenvalue series;
`IsTraceClass.coe_realTrace` recovers the canonical complex trace.

## Hilbert–Schmidt API

`Math/OperatorAlgebra/Ideals/HilbertSchmidt.lean` contains the project-local Hilbert–Schmidt predicate,
basis-independence results, adjoint and bounded-composition closure, compactness, inner product, and
trace reconciliation used by current proofs. No pinned-Mathlib replacement covers the same package.

The package supplies the neutral norm-square series used by general trace-class membership together
with the Hilbert--Schmidt inner product used to prove absolute convergence and basis independence of
the general complex trace. The general trace-class layer builds on this package for adjoint and
bounded-composition closure, the left/right ideal norm bounds, and cyclicity of the canonical
complex trace; completeness remains a separate downstream result.

## Diagonal Fredholm determinant API

`Math/OperatorAlgebra/Fredholm.lean` provides the project-specific interpretation of Mathlib's
infinite product as a Fredholm determinant for explicit diagonal data:

```lean
Fredholm.diagonalDet coeff = ∏' i, (1 + coeff i).
```

For absolutely summable `coeff` and `A = HilbertBasis.diagonalOp b coeff`, this is `det(I + A)`.
The eigenvalue of `I + A` on `b i` is `1 + coeff i`, so `coeff i = -1` gives a nonzero kernel vector.
On finite bases, `Matrix.det_diagonal` and `LinearMap.det_toLin` identify the product with
`ContinuousLinearMap.det` by comparing the two maps on basis vectors.

Reindexing invariance is proved. Independence of the diagonalizing basis for the same operator
is not proved here.

A general Fredholm determinant still requires trace-class approximation/completeness and a
convergent presentation-independent determinant construction. The scoped dependency graph is
recorded in `docs/roadmaps/fredholm-determinant.md`.

## Ordered-simplex and Dyson analysis

The ordered-simplex integral and shuffle modules remain project-specific. Their dependency direction
is from combinatorial shuffle data toward analysis, never from generic combinatorics into physical
modules.

`Math/Analysis/Dyson/` owns the generic Banach-algebra Dyson recursion, factorial estimates, convergence,
Volterra equation, uniqueness, and constant-generator exponential theorem. Finite and quantum
specializations reuse this layer. `Dyson.Volterra` also owns `Dyson.eq_one_sub_integral_of_hasDerivAt`,
which converts the globally differentiable interaction-picture initial-value problem to its integral
equation for either sign of the endpoint, independently of the nonnegative-interval majorant.

## Special functions and formal Wronskians

`Math/RingTheory/FrobeniusWronskian.lean` owns the first integral of the paired equations
for an arbitrary derivation on a commutative ring and identifies its constant value for formal series over a commutative rational algebra; neither
result requires convergence. `Math/Analysis/SpecialFunctions/Bessel.lean` exports the four special-function owners:

- `HypergeometricSeries.lean`: Mathlib's `Complex.besselJ` and regularized hypergeometric
  coefficients, with recurrence and derivative identities for natural-number orders.
- `YSeries.lean`: explicit logarithmic second-kind series of orders zero and one, with
  absolutely summable harmonic corrections.
- `AnalyticWronskian.lean`: the Bessel-specific formal coefficient sequences, their convergent
  evaluation bridges and the concrete J/Y Wronskian away from zero.
- `RadialMoments.lean`: finite-interval Bessel-square moments and real radial cutoff limits,
  using Fourier-angular kernels and the radial energy-decay estimates.

These are analytic and algebraic results independent of physical momentum normalization or
transport regulators. The Wronskian theorem does not itself establish a general second-kind
Bessel differential equation or an outgoing Hankel transform.

## Quadratic radial resolvent

`Math/Analysis/Fourier/RadialResolvent.lean` uses Mathlib's `Complex.besselJ`, principal
logarithm and `inv_sub_inv`. It owns the fixed-parameter cutoff limit, Fourier–Bessel
representation and resolvent difference. These do not require a Hamiltonian, a momentum
measure or a regulator prescription. The upper-half-plane outgoing identity at unit scale
is an explicit hypothesis: Mathlib does not supply this singular Hankel transform.

## Continuous functional calculus applications

The project-specific eigenvector and compactness lemmas support:

- the entropy operator `-ρ log ρ`;
- the Gibbs operator `exp (-βH)`;
- the [spectral Jensen inequality](../LeanCondensedMatter/Math/Analysis/Inequalities/SpectralJensen.lean)
  for a unit vector.

The vector-state bound uses an affine minorant on the spectrum, giving the form of
[Mond–Pečarić (MP), Theorem 31](https://rgmia.org/monographs/InFuncOp.pdf#page=25).
For `exp (-β·)` in finite dimension with `β ≠ 0`, Mathlib's `StrictConvexOn.map_sum_eq_iff'`
forces all nonzero spectral weights to have the same energy, allowing degeneracy.
This is the pointwise step of [Carlen, (2.10)](https://www.ueltschi.org/AZschool/notes/EricCarlen.pdf#page=12),
not the [Peierls–Bogoliubov log-trace bound (2.14)](https://www.ueltschi.org/AZschool/notes/EricCarlen.pdf#page=14).

The base Mathlib continuous-functional-calculus instance may need to be enabled locally in consuming
modules.

## Upstream candidates

Current general-purpose candidates include:

- `Finsupp.hasSum_prod`.

Each candidate must be rechecked against the then-current Mathlib API before submission.

## Selected API overlap assessment

The following checks distinguish alternative Mathlib interfaces from primitives directly
used in project proofs. A similarly named theorem is not enough to justify deleting a
canonical project API; the statements, hypotheses, and in-repository consumers must agree.

| Mathlib API | Project area | Current disposition |
|---|---|---|
| `Finset.prod_extend`, `Finset.prod_extend_one_of_injective`, `Finset.prod_eq_prod_extend` | finite-product factorization clients | **Different interface**: extensions along injections with a unit default are not needed for equivalence reindexing; use `Equiv.prod_comp` with `Fintype.prod_sigma` directly. |
| `List.Interleaves` and its order lemmas | `Math/Combinatorics/Order/ListFlatMap` and shuffle/order modules | **Different interface**: interleaving two lists with a relation is not automatically the ordering of arbitrary blocks of a duplicate-free `List.flatMap`. A reusable bridge would be needed before dropping the existing theorems. |
| `lp.hasSum_norm`, `HilbertBasis.repr_apply_apply` | Hilbert-basis Parseval | **Reuse the shared bridge**: `HilbertBasis.hasSum_norm_sq_inner` specializes Mathlib's `lp.hasSum_norm` at `p = 2` through the Hilbert basis isometry. Consumers normalize inner-product orientation with `norm_inner_symm` as needed. |
| `HasSum.prod_fiberwise`, `Equiv.hasSum_iff` | Hilbert–Schmidt and Born probability sums | **Use directly**: reindex the product sum with `Equiv.prodComm` and identify each fiber via `HasSum.prod_fiberwise`; consumers keep the sum witness rather than reconstruct it from summability and a total equality. |
| Existing product-of-series primitives | `Math/Analysis/InfiniteSum/FinsuppProduct` | **Retain pending a compiled replacement**: `HasSum.mul`, `HasSum.prod_fiberwise` and `Finsupp.optionEquiv` supply ingredients, but the surveyed interfaces do not directly state the finite-`Finsupp` multisum theorem `Finsupp.hasSum_prod`. |

Relevant sources at the pinned revision include
[Mathlib finite-product extension](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/BigOperators/Group/Finset/Basic.lean),
[list interleaving](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Data/List/Interleave.lean),
[Hilbert bases](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/InnerProductSpace/l2Space.lean),
[product sums](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Topology/Algebra/InfiniteSum/Constructions.lean), and
[multiplication of sums](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Topology/Algebra/InfiniteSum/Ring.lean).
These are **source-level assessments, not compiled replacement proofs**; do not remove
a declaration without checking its current uses and compiling affected consumers.

## Proof-guided Mathlib replacement discovery

`scripts/TheoremReplacementAudit.lean` checks more than the Mathlib theorems already used by each
project proof. It now builds a one-time index over imported Mathlib theorem conclusions and selects
candidate declarations with matching result heads, arity, and argument-head sketches. A relaxed
first-argument-head index admits related equations whose right-hand sides differ. Candidates
are ranked by argument-head agreement and binder-count distance; at most three *additional*
Mathlib candidates per project theorem are checked using Lean's direct-application engine.
Only the best few candidates are retained while traversing each fingerprint bucket, avoiding a full
sort of broad Mathlib conclusion classes.
Previously used Mathlib proof dependencies are checked separately without this discovery limit.

The generated `theorem-replacements.json` includes per-target
`mathlibDiscoveryShapeMatches` and `mathlibDiscoveryProbedCandidateCount`.
Verified matches continue to populate the existing `mathlibDefinitionallyEquivalentTo` and
`mathlibReplacementCandidates` fields, so downstream review tooling remains compatible.

The same merged theorem and declaration catalog carries `reviewQueues` and `reviewFindings`.
The Explorer's **Semantic review queues** disclosure lets reviewers choose a region and finding
without starting at a declaration. It reads the same regional catalog rows as the declaration map,
opens the original declaration graph, and does not fetch other regions or statement details just to list candidates.
The graph highlight still marks review entries within the current neighborhood. Declaration details
link verified project candidates to their declaration nodes and distinguish definitionally equal
statements from checked specialization, and existing proof dependencies from bounded Mathlib
discovery. Mathlib candidates stay labeled external because the graph's nodes are compiled project
declarations. Retained declarations keep their evidence for inspection without joining unresolved queues.
A definition or opaque declaration may be a compiled consumer even when it is not itself an
audited theorem.
The semantic review panel displays the recorded rationale from the resolved retained declaration,
even when it has no current re-audit signal. Multi-step compiled single-consumer chains are
published on their starting declarations and use the same paths as the Markdown report. A chain
records observed dependency use, not an API stability promise or an instruction to delete its members.

Before acting on a row, inspect its source references as well as its observed graph edges. The priority
terminal label means no **source-declared compiled** consumer was counted. For example,
[the slot-shuffle equivalence](../LeanCondensedMatter/Math/Combinatorics/Shuffle/SlotShuffle.lean)
uses `SlotShuffle.ofLeftSlotSet_leftSlots` through generated proof declarations, and
[the Laplacian proof](../LeanCondensedMatter/QuantumMechanics/SingleParticle/Continuum/Hamiltonian/LaplacianSelfAdjoint1D.lean)
names `schwartzConj1D_apply` in simplification even though no declaration edge survives. Neither
case licenses deletion without migrating the actual proof. A completed milestone can still have a
structural wrapper flag: the [finite Gibbs pairing endpoint](../LeanCondensedMatter/SecondQuantization/Common/Thermal/BlochDeDominicis/GibbsExpectation/Recursion.lean)
is marked completed, but that flag suppresses terminal review only.

**Limitations:** the syntactic index is intentionally incomplete, and the per-target cap makes
it a bounded candidate finder, not an exhaustive redundancy proof. Candidates still require
manual review of abstraction boundaries, downstream use, and total code reduction before removal.

## Remaining technical debt

`Math/Analysis/InfiniteSum/FinsuppProduct.lean` uses Mathlib's `Fintype.induction_empty_option`
and `Finsupp.optionEquiv` with the default finite heartbeat budget. The induction tracks the
summability of the product-of-norms majorant, without calculating its sum. The geometric
specialization is still a corollary of the general product theorem. Named summability witnesses
keep elaboration tractable. Before upstreaming or broadening this API:

1. preserve tractable elaboration under the default finite heartbeat budget;
2. retain explicit summability witnesses where they prevent costly type inference;
3. minimize imports without losing required Mathlib declarations;
4. retain the geometric result as a corollary of the general product theorem.

## Current boundaries

The repository does not yet provide:

- trace-class approximation/completeness;
- a complete Schatten hierarchy;
- a Fredholm determinant on general trace-class operators;
- basis independence for unrelated diagonal presentations without spectral uniqueness;
- unbounded spectral/functional calculus with domains;
- a general completed-space interacting-Hamiltonian and Dyson theory beyond the existing
  fermionic diagonal/CAR and bosonic weighted-ladder/quartic partial-map constructions.

These are future analysis targets rather than gaps to be hidden by compatibility wrappers.

## Scalarwise algebraic derivatives and operator restrictions

- `HasAlgebraicDerivAt` and its rules require a nontrivially normed scalar field, not a complex-specific structure. The target remains purely algebraic: scalar testing uses all algebraic linear functionals, not only continuous ones. This is a pointwise derivative in the weak topology induced by the algebraic dual, not a distributional weak derivative. See [Kriegl, §1.5, Testing with functionals](https://www.mat.univie.ac.at/~kriegl/Skripten/2008SSa.pdf#page=22). Ordinary Mathlib derivative rules supply the scalar calculus, and `LieAlgebra.ad` with `LinearMap.flip` supplies the fixed-right-argument commutator. The finite matrix-entry criterion needs no chosen norm. A bridge to norm derivatives for finite-dimensional real or complex targets is not yet formalized.
- `NormedSpace.exp_apply_of_eigenvector` retains the direct series bridge between the bounded operator and its scalar eigenvalue. The power step uses the standard opposite orientations of `pow_succ` and `pow_succ'`, without ring normalization. Mathlib's `map_exp` needs a continuous ring homomorphism; evaluation on a vector is not such a homomorphism.
- Retain `Subalgebra.restrictEnd`: the pinned Mathlib `LinearMap.restrict` handles individual maps and its source explicitly notes the missing bundled algebra-homomorphism version. The Holstein–Primakoff consumer needs multiplicative and unital restriction.

## Matrix characteristic polynomials and interval support

- `Math/LinearAlgebra/Matrix/FinTwoCharpoly` already uses Mathlib's `Matrix.charpoly_fin_two` and `Matrix.aeval_self_charpoly` for the crystallographic finite-order identities. Keep the specialized conclusions used by the crystal classification; the fourth-power step can use a squared negative identity directly.
- `Math/Analysis/Calculus/CompactSupportInterval` transfers strict cutoffs to `intervalIntegral.integral_indicator` via `Iio_ae_eq_Iic` for singleton-null measures. For any pairing with `B 0 y = 0`, support inclusion in `Ioc` suffices for `intervalIntegral.integral_eq_integral_of_support_subset`. The oriented full-line indicator construction and its integral laws are no longer complex-specific. Equality of total integrals does not itself imply integrability.

## Composite midpoint quadrature

`Math/Analysis/Calculus/MidpointRule` owns the strictly interior nodes of a uniform
interval partition ([CLP-2, Eq. 1.11.2](https://personal.math.ubc.ca/~CLP/CLP2/combined_clp_2.pdf#page=242)).
Mathlib's `trapezoidal_integral_one` averages endpoint values, and `BoxIntegral.unitPartition`
tags boxes at an upper vertex. Neither evaluates the function at the cell midpoint.
`MidpointRule.tendsto_squareSum` requires continuity on the closed square. Coordinate projections
onto the closed interval preserve the nodes and the integral. The rectangle identity in
`PeriodicIntegral` converts the product integral to iterated interval integrals.

## Circle Fourier analysis

Mathlib's `AddCircle.haarAddCircle` has unit mass. The interval convention in
`fourierCoeffOn` uses the periodic representative on one interval and a negative
exponent. `Math/Analysis/Fourier/Character.lean` relates both to the full-turn
average. For a positive shift `x + y`, the multiplier on frequency `n` is the
coefficient at `-n`. The character identity works for any measure on an additive
monoid. The finite Fourier sum theorem uses interval integrability to exchange
integration with a finite sum over arbitrary integer modes.

## Finite Fourier character orthogonality

Mathlib's `AddChar.wInner_cWeight_eq_boole` already proves orthogonality of complex characters of arbitrary finite abelian groups for the average inner product. `AddChar.orthonormal_normalized_family` converts this to the counting-measure `EuclideanSpace` normalization for any injective indexing family; the cyclic Fourier modes specialize it via `stdAddChar.mulShift`. Downstream use `AddChar.map_neg_eq_conj` and the orthonormality of the Fourier basis directly. The positive-exponent convention is unchanged.
