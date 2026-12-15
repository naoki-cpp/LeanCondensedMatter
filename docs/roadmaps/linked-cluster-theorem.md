# Linked-cluster theorems

The proved endpoints include finite-mode fermionic formal and analytic log-partition
identities, the finite-mode fermionic arbitrary-external signed moment and connected source
cumulant series (including the normalized two-point specialization), and a finite-mode bosonic
**coefficientwise formal** even-leg Dyson linked-cluster theorem with explicit
Gibbs-summability conditions. None establishes a thermodynamic limit or an analytic
higher-point generating-functional identity.

## Formal log-partition theorem

For nonzero perturbation order `n`,

```lean
factorial_mul_coeff_dysonFormalLogPartitionFunction_eq_sum_connectedWickDiagramAmplitude
```

identifies

```text
n! [λⁿ] log(normalized Dyson partition series)
```

with the sum of connected `n`-vertex Wick-diagram amplitudes. The finite label family has
label-dependent widths `width : Label → ℕ` with `2 ∣ width a` for every label;
quartic interactions are a specialization. The formal fermionic theorem permits arbitrary
real `β` and complex couplings `g`. Even leg count is not a number-conservation or
self-adjointness hypothesis.

The statistics-independent formal core has two kernel-checked routes. The inversion route is
`Combinatorics.factorial_mul_coeff_logOf_eq_connectedContribution`; the independent replica route is
`Combinatorics.factorial_mul_coeff_logOf_eq_connectedContribution_replica`. The replica theorem
uses only the forward moment decomposition and gives the result for nonempty support. The
inversion theorem also covers empty support, where the connected contribution is zero.
The canonical fermionic theorem consumes this replica route; its model-specific obligation is the
Dyson-moment/Wick-diagram identification, packaged once as
`dysonPartitionSeriesMoment_eq_wickDiagramObjectMoment` in
`Fermionic.Diagrammatics.DysonDiagramExpansion.Reindexing`. The independent inversion route applies
`Combinatorics.factorial_mul_coeff_logOf_eq_connectedContribution` to that same moment equality.
It kernel-checks the canonical connected-diagram statement as an `example`, without introducing
a fermionic cumulant definition or a duplicate public theorem.
No source-functional wrapper is required for this formal partition-function endpoint.

The finite-configuration Dyson trace coefficients and series are owned by
`Common.Perturbation.DysonTraceSeries`. Their normalized coefficients and labelled vertex moments
use `PowerSeries.normalizeByConstantCoeff` and `PowerSeries.egfCoeff` directly;
there are no parallel Dyson-specific normalization or moment definitions. The Common trace-series owner proves the normalized coefficient's finite Gibbs-expectation
identity. Fermionic connected-diagram statements use the specialized
`Common.dysonTraceSeries (fermionEnergy ε) β V` and its `PowerSeries.normalizeByConstantCoeff`/
`PowerSeries.logOf` operations directly, without a parallel fermionic partition-series API.
The fermionic Dyson pairing proof uses the generic normalized-coefficient theorem together
with `Common.finiteGibbsExpectation` directly; no separate fermionic density-state
or vertex-moment adapter is needed.

## Analytic log-partition theorem

For finite fermionic mode sets with `0 ≤ β`,

```text
Z(λ) = Tr(exp(-β(H₀ + λV))).
```

The coupling `λ` is complex and the same finite even-leg interaction family is allowed.
Self-adjointness of `V` is not required for the analytic identity; a physical Hamiltonian
interpretation at real coupling requires the appropriate Hermiticity separately.

The analytic Dyson theory identifies the formal coefficients with the Taylor expansion of `Z` and
proves

```lean
iteratedDeriv_analyticNormalizedLogPartitionFunction_eq_sum_connectedWickDiagramAmplitude
```

for the local normalized logarithm of the interacting finite-temperature partition function. The
generic analytic/formal logarithm bridge is owned by `Analysis.PowerSeries.AnalyticLog`, its
finite-configuration Dyson specialization by `SecondQuantization.Common.Perturbation.AnalyticLinkedCluster`,
and the concrete connected-diagram endpoint by `Fermionic.Diagrammatics.LinkedCluster.Analytic`.

## Analytic thermal insertion traces

For a finite configuration type, let `H(λ) = H₀ + λV` and let `A, B` be
fixed bounded operators. For nonnegative real interval lengths `a, b, c`,
`Common.Perturbation.AnalyticDysonInsertion` proves the entire coupling
expansions of the unnormalized traces

```text
Tr(exp(-a H(λ)) A exp(-b H(λ)))
Tr(exp(-a H(λ)) A exp(-b H(λ)) B exp(-c H(λ))).
```

The coefficients are ordered Cauchy convolutions of the propagator coefficients,
not products of independently traced insertions.
`hasSum_dysonOneInsertionTraceCoeff` and `hasSum_dysonTwoInsertionTraceCoeff`
hold for every complex coupling; `hasFPowerSeriesAt_dysonOneInsertionTrace`
and `hasFPowerSeriesAt_dysonTwoInsertionTrace` give the Taylor series at zero.
Neither Hermiticity of the interaction nor commutation of the insertions is
required for these identities. For two ordered times in the thermal interval,
take `a = β - τ`, `b = τ - τ'`, `c = τ'` with `0 ≤ τ' ≤ τ ≤ β`.

The statistics-independent
[`Dyson.orderedSimplexCutIntegral_map_prod` and `Dyson.orderedSimplexTwoCutIntegral_map_prod`](../../LeanCondensedMatter/Math/Analysis/Dyson/OrderedSimplex.lean)
factor the fixed-cardinality cut integrals of a continuous interaction into two
or three translated interval Dyson coefficients, preserving the operator order.
The underlying algebraic integral identities do not require ordered cuts; the
thermal simplex interpretation and the analytic trace expansion use ordered
nonnegative intervals.

The remaining connection is from the globally time-ordered fermionic mixed
external-insertion coefficients to these interval convolutions, with the
appropriate field ordering, free evolution factors, and signs. Partition-function
division requires a nonzero denominator (locally near zero coupling for a
nonempty finite configuration space at real inverse temperature).
Arbitrary-insertion analytic correlations and the connected signed source
functional are further steps. The existing unnormalized expansions do not
by themselves prove either the normalized diagram series identity as an
analytic statement or a connected generating-functional theorem.

## Two-point theorem

The two-point expansion separates the component containing the two external legs from
zero-external-leg components, yielding the series factorization

```text
two-point Dyson series
  = externally connected two-point series × normalized Dyson partition series.
```

Generic power-series inverse cancellation then gives

```lean
partitionFunctionNormalizedTwoPointDysonSeries_eq_connectedTwoPointDysonSeries
```

from `Fermionic/Diagrammatics/ExternalInsertion/ExternalSubsetMoment.lean`.

Partition-function normalization divides by the free-state-normalized zero-external-leg Dyson
partition series. It removes vacuum bubbles, not disconnected externally supported components.
Thus the analogous higher-point quotient is not generally a connected correlation function.

## Statistics-independent moment boundary

Both generic endpoints consume the same pointwise moment identity:
`PowerSeries.egfCoeff Z S.card = W.objectMoment S` for every finite set `S`, with `Z` of
constant coefficient one. For `n = S.card`, these exponential generating function (EGF)
coefficients are `mₙ = n! [Xⁿ] Z`. The connected contribution is `κₙ = n! [Xⁿ] log Z`, not
the ordinary coefficient of the logarithm. The inversion route uses classical cumulants
over all set partitions via `Combinatorics.egfCoeff_logOf_eq_cumulantFromMoment`; the replica
route uses the forward identity directly. See [Arizmendi et al.](https://arxiv.org/pdf/1408.2977#page=6),
(2.3), (2.10) and item (1) after (2.12).

`Finpartition.IsIndependentAcross` and the associated cumulant-vanishing results apply to
moment functions over a commutative ring; no choice of quantum ensemble or Wick/Gaussian property
enters their proofs. A concrete state must separately establish the moment-factorization hypothesis.

The bosonic physical Dyson connected theorem uses the same normalized finite-set and
`MultiplicativeWeight` machinery directly. The Dyson-to-diagram expansion and series-to-object-moment identity are in
`Bosonic.Diagrammatics.DysonDiagramExpansion.Pairing`, with the physical endpoint in
`Bosonic.Diagrammatics.LinkedCluster`. Both statistics use the shared vacuum amplitude and
component factorization in `Common.Diagrammatics.VertexDysonAmplitude`. It requires even leg
counts, continuous vertex time factors and measurable locally bounded ordered pairing evaluations.
The finite-mode bosonic Dyson coefficients for finite label support are Gibbs-summable at every
fixed perturbation order under `0 < β * (ε i - μ)` for every mode. The connected logarithm allows
label-dependent even widths and arbitrary real `μ`, including order zero. Statistics
enter only in concrete moment realizations, pairing weights, and amplitudes. This does not yet give a
genuine analytic bosonic partition function: the missing step is all-order interacting convergence
on the infinite occupation space. No source-functional wrapper is part of the current zero-source
LCT API. A source-functional abstraction should be introduced only when pre-normalized external
insertions and higher-point source consumers give it independent semantics.

## Low-order identities

The order-`1`, order-`2`, and order-`3` formal-log formulas follow from
`PowerSeries.coeff_one_logOf` and the generic
`Combinatorics.powerSeriesMomentCoeff_succ_recurrence` in `Math/RingTheory/PowerSeries/`.
Their specializations to the normalized fermionic Dyson trace series are illustrated in
[the low-order example](../examples/fermionic-lct-low-order.md); no dedicated low-order theorem
or module is maintained.
Connected-diagram and analytic low-order statements follow by specializing the canonical
general formal and analytic endpoints.

## Replica-method proof track

The independent algebraic replica track is proved. For a finite support `S`,
`Finpartition.replicaPolynomial` records the component-replica count

```text
R_S(N) = ∑_{π : Finpartition S} N^(number of blocks of π) × partitionProduct κ π.
```

For nonempty `S`, `Finpartition.replicaPolynomial_coeff_one` extracts the connected
contribution from the coefficient linear in `N`. Replica colourings give the combinatorial
interpretation of the factor `N^(number of blocks)`.

On the formal-power-series side, `PowerSeries.replicaCoeffPolynomial` is the fixed-order
replica-count polynomial. At order `m`, evaluation at a natural replica count `N` gives
`PowerSeries.egfCoeff (Z ^ N) m`. The coefficient linear in the replica count is
`PowerSeries.egfCoeff (logOf Z) m` by `PowerSeries.replicaCoeffPolynomial_coeff_one`.
This is the fixed-order polynomial analogue of [White, §3, (33)–(34)](https://arxiv.org/pdf/1507.02167#page=17);
no analytic continuation in `N` is required.

`Combinatorics.replicaCoeffPolynomial_eq_replicaPolynomial` identifies the power-series and
finite-set replica polynomials under the forward moment hypothesis, and
`Combinatorics.factorial_mul_coeff_logOf_eq_connectedContribution_replica` gives the generic
linked-cluster endpoint without Möbius/cumulant inversion. The finite-mode fermionic theorem
`factorial_mul_coeff_dysonFormalLogPartitionFunction_eq_sum_connectedWickDiagramAmplitude`
is proved through this replica endpoint while retaining its existing public API.

The import boundaries are enforced in both directions by source-topology rules.
`replicaLinkedClusterIndependence` prevents the generic replica bridge and canonical fermionic
specialization from reaching `Combinatorics.Cumulant.Inversion` or `RingTheory.PowerSeries.Cumulant`.
`inversionLinkedClusterIndependence` prevents the concrete inversion specialization from reaching
the power-series or finite-set replica modules. Thus neither concrete proof route can silently
depend on the other.

## Arbitrary finite external insertions and source cumulants

For even numbers of external fermionic insertions, the finite-mode physical Dyson coefficients
are represented by `ExternalInsertionDiagram`, with their field labels and ordered interaction
times fixed. Vacuum normalization removes components with **no** external vertices, but does not
force all external vertices into the same component. The physical signed partition identity
(`externalSubsetMomentSeries_eq_signedConnected`) expresses these vacuum-free moments as a
Koszul-signed partition sum of connected Dyson series, including the empty and odd source subsets.
The arbitrary-external cumulant endpoint
(`externalSubsetSourceCumulantSeries_eq_connectedDiagramSeries`) uses the physical signed
moment identity and weighted moment reconstruction/injectivity to select diagrams in which
**all** external insertions are connected. Both assume `0 ≤ β`.

For precisely two external insertions, the general construction already proves
`vacuumFreeExternalInsertionDysonSeries_eq_connected_two` and the corresponding
source-cumulant identity without a sign restriction on `β`. The mature two-point
`partitionFunctionNormalizedTwoPointDysonSeries_eq_connectedTwoPointDysonSeries`
follows from the general vacuum factorization for arbitrary real `μ`, `0 ≤ β`. The diagrammatic core uses
`ξ = ε - μ`; the physical-H two-point amplitudes have the external factor
`exp (μ (τ' - τ))`, while the number-conserving quartic interaction-picture
vertices are invariant under the uniform shift. The vacuum series uses `ξ`.
The arbitrary-external physical-H source-cumulant endpoint assumes `0 ≤ β` and also
accepts arbitrary real `μ`:
`grandCanonicalExternalSubsetSourceCumulantSeries_eq_connectedDiagramSeries` reuses the
effective-dispersion theorem by multiplying each block by the product of its external-field
factors. The independent operator normalization bridge identifies the physical subset moments.
The two-point source-cumulant identity itself holds for any real `β`.
`unamputatedOneParticleIrreducibleTwoPointDysonSeries` selects 1PI diagrams at the supplied
dispersion, retaining both external propagators. A bridge-component decomposition, its
two-point chain specialization, amputation and identification with the Dyson self-energy
remain separate problems.

## Higher-point diagram-selection boundary

`vacuumFreeExternalComponentPolynomial` in `ExternalInsertion/DysonSeries.lean` defines a finite-order polynomial
weighted by the number of externally supported components. Its linear coefficient selects
fully externally connected signed diagram amplitudes starting from vacuum-free diagrams.
This is a combinatorial component-selection statement, analogous to extracting the linear
replica coefficient in C. D. White, [*An Introduction to Webs*](https://arxiv.org/abs/1507.02167), §3;
it is **not** itself a physical source
generating-functional identity or an analytic replica-number continuation. The physical
finite-mode higher-point cumulant identity above is proved by signed moments instead.

## Open work

- identify the mixed external-insertion coefficients with the analytic interval expansions,
  divide by the partition function near zero coupling, and extend the construction to arbitrary
  insertion counts (R044);
- construct the analytic signed source functional and identify connected coefficients with
  the formal source cumulants after the normalized-moment bridge (R021);
- derive the two-point bridge-component chain factorization, amputation, and Dyson self-energy
  identification from the existing formal diagram selection (R037);
- bosonic interacting Dyson convergence and analytic linked-cluster theory;
- interacting completed-space perturbation theory with explicit product domains;
- infinite-mode and thermodynamic limits under explicit analytic hypotheses.
