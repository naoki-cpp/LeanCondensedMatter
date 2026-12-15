# Linked-cluster theorems

Finite-mode fermions have both a formal and a local analytic **vacuum** log-partition
theorem. The external-field cumulant and bosonic vacuum theorems are **formal**:
identifying coefficients does not establish convergence in the coupling.

## Formal log-partition theorem

For finitely many linearly ordered fermionic modes, let `Z` be
[`Common.dysonTraceSeries`](../../LeanCondensedMatter/SecondQuantization/Common/Perturbation/DysonTraceSeries.lean)
normalized by its nonzero constant coefficient.
For real `β`, complex couplings and `n > 0`,
[`factorial_mul_coeff_dysonFormalLogPartitionFunction_eq_sum_connectedWickDiagramAmplitude`](../../LeanCondensedMatter/SecondQuantization/Fermionic/Diagrammatics/LinkedCluster/Theorem.lean)
identifies `n! [λⁿ] log Z` with the sum over connected labelled `n`-vertex Wick diagrams.
The finite interaction family allows label-dependent even widths. Evenness implies
neither particle-number conservation nor self-adjointness.

[`dysonPartitionSeriesMoment_eq_wickDiagramObjectMoment`](../../LeanCondensedMatter/SecondQuantization/Fermionic/Diagrammatics/DysonDiagramExpansion/Reindexing.lean)
supplies the common moment identity. The public theorem uses replica counting;
the [independent inversion proof](../../LeanCondensedMatter/SecondQuantization/Fermionic/Diagrammatics/LinkedCluster/Inversion.lean)
is a checked example that also covers order zero.

## Analytic log-partition theorem

For the same vertices and `0 ≤ β`, write `H(λ) = H₀ + λV` and
`Q(λ) = Tr(exp(-β H(λ)))`. The [analytic bridge](../../LeanCondensedMatter/SecondQuantization/Common/Perturbation/AnalyticLinkedCluster.lean)
matches derivatives at zero of the principal logarithm of `Q(λ)/Q(0)` to the
factorial-weighted formal coefficients.
[`iteratedDeriv_analyticNormalizedLogPartitionFunction_eq_sum_connectedWickDiagramAmplitude`](../../LeanCondensedMatter/SecondQuantization/Fermionic/Diagrammatics/LinkedCluster/Analytic.lean)
therefore gives the same diagram sum for `n > 0`. This does not assert a global
analytic logarithm. Hermiticity of `V` is a separate physical requirement at real coupling.

## Analytic thermal insertion traces

On a finite configuration space, let `H(λ) = H₀ + λV` with real diagonal `H₀`.
For fixed operators `A, B` and nonnegative intervals, the [insertion theorems](../../LeanCondensedMatter/SecondQuantization/Common/Perturbation/AnalyticDysonInsertion.lean)
expand the **unnormalized** traces

```text
Tr(exp(-a H(λ)) A exp(-b H(λ)))
Tr(exp(-a H(λ)) A exp(-b H(λ)) B exp(-c H(λ))).
```

`hasSum_dysonOneInsertionTraceCoeff` and `hasSum_dysonTwoInsertionTraceCoeff`
hold for every complex coupling. `hasFPowerSeriesAt_dysonOneInsertionTrace` and
`hasFPowerSeriesAt_dysonTwoInsertionTrace` give the Taylor series at zero.
The coefficients are ordered Cauchy convolutions inside a single trace; the
operators need not commute.

- **Fixed sectors.** The [one- and two-cut product identities](../../LeanCondensedMatter/Math/Analysis/Dyson/OrderedSimplex.lean)
  factor continuous interactions at fixed vertex counts.
  `orderedSimplexCutIntegral_interactionPicture_trace` and
  `orderedSimplexTwoCutIntegral_interactionPicture_trace` identify the resulting
  operator products inside the trace without requiring ordered cuts.
- **Full two-insertion integral.** For `0 ≤ c ≤ d ≤ β`,
  `orderedSimplexIntegral_eq_dysonTwoInsertionTraceCoeff` sums the sectors for
  intervals `β - d, d - c, c`. It assumes a measurable, locally bounded integrand
  agreeing with the free-weighted ordered product for every strictly decreasing
  list of interaction times below `β`, including ties with the insertions.
- **Stable event order.** For `c ≤ d` and strictly decreasing interaction times,
  [`orderedExternalInsertionTimedEvents_two_eq_cut`](../../LeanCondensedMatter/SecondQuantization/Common/ImaginaryTime/ExternalInsertionImaginaryTimeOrder.lean)
  splits the list into three segments separated by the external events at `d`
  and `c`. External events precede tied interactions and keep their slot order
  when `c = d`. This identifies the event list, not its weighted operator product.

For two **bilinear observables** in the finite-mode quartic fermion model,
[`connectedBilinearObservableDysonSeries_eq_partitionSum`](../../LeanCondensedMatter/SecondQuantization/Fermionic/Diagrammatics/BilinearObservable.lean)
subtracts the product of the two normalized single-observable moments for `0 ≤ β`.
It removes only the partition separating those observables, not every disconnected
four-field partition. [`constantCoeff_connectedBilinearObservableDysonSeries_eq_gibbs`](../../LeanCondensedMatter/SecondQuantization/Fermionic/Diagrammatics/BilinearObservableThermal.lean)
identifies the free Gibbs cumulant at order zero, not the interacting correlation
at every order.

## Statistics-independent moment boundary

For a unit-constant series `Z` and multiplicative weight `W`, assume
`PowerSeries.egfCoeff Z S.card = W.objectMoment S` for **every** finite support `S`.
Writing `n = |S|`, the moment is `n! [Xⁿ] Z` and the connected contribution is
`n! [Xⁿ] log Z`. The [inversion route](../../LeanCondensedMatter/Math/RingTheory/PowerSeries/Cumulant.lean)
`Combinatorics.factorial_mul_coeff_logOf_eq_connectedContribution` works over
commutative ℚ-algebras, including empty support, via classical cumulants over all
set partitions ([Arizmendi et al., (2.3), (2.10) and item (1) after (2.12)](https://arxiv.org/pdf/1408.2977#page=6)).
[`Finpartition.IsIndependentAcross`](../../LeanCondensedMatter/Math/Combinatorics/Cumulant/Independence.lean)
needs only a commutative monoid; mixed-cumulant vanishing uses a commutative ring.
A physical state must supply the factorization.

For either choice of statistics, [vacuum component factorization](../../LeanCondensedMatter/SecondQuantization/Common/Diagrammatics/VertexDysonAmplitude.lean)
uses even widths, continuous vertex time factors and measurable locally bounded
ordered pairing evaluations. For **finite bosonic modes**, assume
`0 < β * (ε i - μ)` for every mode. At positive `β` this requires `μ < ε i` for all `i`.

- [`dysonCoeff_fieldInteractionOn_mem_grandCanonicalGibbsDomain`](../../LeanCondensedMatter/SecondQuantization/Bosonic/Diagrammatics/DysonDiagramExpansion/Pairing.lean)
  allows any finite label support and arbitrary widths at each fixed order and time.
- [`factorial_mul_coeff_logOf_grandCanonicalGibbsDysonSeries_eq_sum_connectedDysonThermalAmplitude`](../../LeanCondensedMatter/SecondQuantization/Bosonic/Diagrammatics/LinkedCluster.lean)
  identifies the connected sum with the factorial-weighted log coefficient at
  every order, including zero, for a finite label type, even widths and time `β`.
  The [series](../../LeanCondensedMatter/SecondQuantization/Bosonic/Perturbation/DysonGibbsSeries.lean)
  evolves with the physical free Hamiltonian and weights occupations with `H₀ − μN`.
  Even one unrestricted mode has infinitely many occupations.

## Low-order identities

`PowerSeries.coeff_one_logOf` and `Combinatorics.powerSeriesMomentCoeff_succ_recurrence`
give the [order-one through order-three formulas](../examples/fermionic-lct-low-order.md).

## Replica-method proof track

Over a characteristic-zero field, [`PowerSeries.replicaCoeffPolynomial`](../../LeanCondensedMatter/Math/RingTheory/PowerSeries/Replica.lean)
at order `n` evaluates at natural `N` to `n! [Xⁿ] Z^N` for unit-constant `Z`.
`PowerSeries.replicaCoeffPolynomial_coeff_one` gives its linear coefficient
`n! [Xⁿ] log Z`. Under the forward moment decomposition,
`Combinatorics.replicaCoeffPolynomial_eq_replicaPolynomial` identifies this polynomial
with [`Finpartition.replicaPolynomial`](../../LeanCondensedMatter/Math/Combinatorics/Cumulant/Replica.lean):
a partition with `b` blocks contributes `N^b` times its block product.
For nonempty support, `Finpartition.replicaPolynomial_coeff_one` selects the single
block. This proves `Combinatorics.factorial_mul_coeff_logOf_eq_connectedContribution_replica`
without analytic continuation in `N` ([White, §3, (33)–(34)](https://arxiv.org/pdf/1507.02167#page=17)).
The [source topology rules](../../scripts/architecture/source_topology.json)
keep the replica and inversion proof imports independent.

## Arbitrary finite external insertions and source cumulants

Unlike the even-width vacuum theorem, [the finite-mode fermionic external-field results](../../LeanCondensedMatter/SecondQuantization/Fermionic/Diagrammatics/ExternalInsertion/ExternalSubsetMoment.lean)
use **number-conserving quartic** vertices. For `0 ≤ β`, `externalSubsetMomentSeries_eq_signedConnected`
writes vacuum-free moments on subsets of `2E` fields as Koszul-signed partition sums.
The empty moment is one, the empty cumulant is zero, and odd subsets vanish.
`externalSubsetSourceCumulantSeries_eq_connectedDiagramSeries` inverts the signed
sum to select a single external component. Vacuum normalization alone removes
only components without external fields.

At arbitrary real `μ`, `grandCanonicalExternalSubsetSourceCumulantSeries_eq_connectedDiagramSeries`
assumes `0 ≤ β` and uses dispersion `ε − μ` with a product of [external-field factors](../../LeanCondensedMatter/SecondQuantization/Fermionic/ImaginaryTime/ExternalField.lean).
The separate operator identity
`grandCanonicalExternalSubsetMomentSeries_mul_normalizedPartition_eq_vertexDysonSeries`
assumes a **nonempty even** subset and `0 ≤ β`.

**Two fields.** For any real `β`, `vacuumFreeExternalInsertionDysonSeries_eq_connected_two`
and `connectedTwoPointDysonSeries_eq_grandCanonicalSourceCumulant` identify the
vacuum-free and source-cumulant descriptions. For annihilation at `τ` and creation
at `τ'`, the physical-H factor is `exp(μ(τ' − τ))`. The operator quotient
`partitionFunctionNormalizedTwoPointDysonSeries_eq_connectedTwoPointDysonSeries`
requires `0 ≤ β`: the operator series factors into the connected series times the
free-state-normalized vacuum series, whose constant coefficient is one.

**One-particle irreducibility.** `unamputatedOneParticleIrreducibleTwoPointDysonSeries`
selects [connected diagrams with nonempty internal support](../../LeanCondensedMatter/SecondQuantization/Common/Diagrammatics/ExternalInsertion/Core/Diagram.lean)
that stay connected when any one internal pair is removed.
For a preconnected pairing with finite legs and even unmarked arities,
[`PairingOn.preconnected_withoutPair_iff_marked_connected`](../../LeanCondensedMatter/Math/Combinatorics/PerfectPairing/VertexGraph.lean)
tests a cut by reachability among marked vertices. Both external propagators
remain in the selected amplitudes.

## Higher-point diagram-selection boundary

For a nonempty external family,
[`vacuumFreeExternalComponentPolynomial_coeff_one`](../../LeanCondensedMatter/SecondQuantization/Fermionic/Diagrammatics/ExternalInsertion/DysonSeries.lean)
selects one externally supported component at fixed order. The input diagrams are
already vacuum-free; this selection is not a source-functional identity.

## Open work

- **R044:** Prove chamber agreement for the weighted fermionic vertex products,
  accounting for signs and chemical-potential factors. Match the free Gibbs
  normalization, divide by the nonvanishing partition function near zero coupling
  on nonempty configuration spaces, and extend to arbitrary insertion counts.
- **R021:** Construct the analytic signed source functional and identify its
  connected coefficients with the formal source cumulants.
- **R037:** Derive two-point bridge-component chains, amputate the external
  propagators and identify the Dyson self-energy.
- **R043:** Control interacting completed-space domains and bosonic Dyson
  convergence under stability hypotheses. Infinite-mode and thermodynamic
  limits require separate estimates.
