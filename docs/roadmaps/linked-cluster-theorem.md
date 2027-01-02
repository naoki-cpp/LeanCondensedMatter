# Linked-cluster theorems

The finite-mode fermionic **vacuum** logarithm has formal and local analytic diagram
formulas. The external source cumulants and bosonic logarithm are formal in the coupling.

## Formal log-partition theorem

For finitely many linearly ordered fermionic modes, let `Z` be
[`Common.dysonTraceSeries`](../../LeanCondensedMatter/SecondQuantization/Common/Perturbation/DysonTraceSeries.lean)
normalized by its nonzero constant coefficient.
For real `β`, complex couplings and every `n ≥ 0`,
[`factorial_mul_coeff_dysonFormalLogPartitionFunction_eq_sum_connectedWickDiagramAmplitude`](../../LeanCondensedMatter/SecondQuantization/Fermionic/Diagrammatics/LinkedCluster/Theorem.lean)
identifies `n! [λⁿ] log Z` with the sum over connected labelled `n`-vertex Wick diagrams.
The finite interaction family allows label-dependent even widths. Evenness implies
neither particle-number conservation nor self-adjointness.

[`dysonPartitionSeriesMoment_eq_momentFromCumulant`](../../LeanCondensedMatter/SecondQuantization/Fermionic/Diagrammatics/DysonDiagramExpansion.lean)
expresses each moment as a partition sum of connected amplitudes. The fermionic and
bosonic proofs both apply [cumulant inversion](../../LeanCondensedMatter/Math/RingTheory/PowerSeries/Cumulant.lean)
through `Combinatorics.factorial_mul_coeff_logOf_eq_connectedContribution`.
At order zero the normalized series starts at one and the connected sum is empty.

### Analytic log-partition theorem

For the same vertices and `0 ≤ β`, write `H(λ) = H₀ + λV` and
`Q(λ) = Tr(exp(-β H(λ)))`. The [analytic bridge](../../LeanCondensedMatter/SecondQuantization/Common/Perturbation/AnalyticLinkedCluster.lean)
matches derivatives at zero of the principal logarithm of `Q(λ)/Q(0)` to the
factorial-weighted formal coefficients.
[`iteratedDeriv_analyticNormalizedLogPartitionFunction_eq_sum_connectedWickDiagramAmplitude`](../../LeanCondensedMatter/SecondQuantization/Fermionic/Diagrammatics/LinkedCluster/Analytic.lean)
therefore gives the same diagram sum at every order. This does not assert a global
analytic logarithm. Hermiticity of `V` is a separate physical requirement at real coupling.

## Analytic thermal insertion traces

For finite configurations, real diagonal `H₀`, fixed operators `A, B` and nonnegative
intervals, the [insertion theorems](../../LeanCondensedMatter/SecondQuantization/Common/Perturbation/AnalyticDysonInsertion.lean)
expand the **unnormalized** traces for `H(λ) = H₀ + λV`:

```text
Tr(exp(-a H(λ)) A exp(-b H(λ)))
Tr(exp(-a H(λ)) A exp(-b H(λ)) B exp(-c H(λ))).
```

`hasFPowerSeriesAt_dysonInsertionTrace` gives the Taylor series at zero for any finite list of insertions.
The proof sums the ordered Cauchy convolutions for each complex coupling using the
[scalar series bridge](../../LeanCondensedMatter/Math/Analysis/PowerSeries/AnalyticTaylor.lean).
Normalization instead uses `PowerSeries.taylorSeries_mul_inv_of_hasFPowerSeriesAt` locally:
nonempty finite configurations ensure `Q(0) ≠ 0`. For example, at `β = 1` the two-level
Hamiltonian `diag(0, λ)` gives `Q(λ) = 1 + exp(-λ)`, which vanishes at `λ = iπ`.

- **Fixed sectors.** The [one- and two-cut product identities](../../LeanCondensedMatter/Math/Analysis/Dyson/OrderedSimplex.lean)
  factor continuous interactions at fixed vertex counts.
  `orderedSimplexCutIntegral_interactionPicture_trace` and
  `orderedSimplexTwoCutIntegral_interactionPicture_trace` identify the resulting
  operator products inside the trace without requiring ordered cuts.
- **Arbitrary finite insertions.** `orderedSimplexIntegral_eq_dysonInsertionTraceCoeff`
  identifies the integral of `dysonOrderedProduct` with each unnormalized trace
  coefficient. Each insertion carries the nonnegative interval before it, and
  the last interval follows the list. Their sum is the inverse temperature.
  At each cut, the upper block contains only strictly later interaction times.
  Equal-time insertions keep their list order. This applies to finite configurations
  and does not derive signs for a permutation of charged fields.
- **Full two-insertion integral.** For `0 ≤ c ≤ d ≤ β`,
  `orderedSimplexIntegral_eq_dysonTwoInsertionTraceCoeff` specializes the list identity to
  intervals `β - d, d - c, c`. Each fixed branch is continuous. The integrand need only equal
  the free-weighted ordered trace at strictly decreasing interaction times in
  `(0, β)` outside `{c, d}`. The two insertions may coincide.
- **Stable order.** [`Combinatorics.stableEventOrder`](../../LeanCondensedMatter/Math/Combinatorics/Order/StableEvents.lean)
  sorts events from arbitrary finite families indexed by `Fin m` and `Fin n` in decreasing time,
  using the flattened left-first slot rank at a tie.
  `orderedGibbsIntegral_eq_dysonInsertionTraceCoeff` connects this order to the
  thermal coefficient for any weakly decreasing external list in `[0, β]`.
  The integrand must agree with the free Gibbs expectation of the signed
  interaction product on the strict chamber. Multiplying by the free partition
  function restores the unnormalized coefficient. No exchange signs for
  permuting charged external fields are inferred.
  For two insertions, [`intervalIntegral.stableEventOrder_two_eq_cut`](../../LeanCondensedMatter/Math/Analysis/OrderedSimplex/EventCut.lean)
  splits strictly decreasing interaction times at `d ≥ c`. Insertions precede
  tied interactions and keep their slot order at `d = c`.
- **Number-conserving fermions.** For vertices of arbitrary even width, [`measurableLocallyBounded_sourceVertexDysonIntegrand`](../../LeanCondensedMatter/SecondQuantization/Fermionic/Diagrammatics/DysonDiagramExpansion/VertexCoefficients.lean)
  gives regularity even at nonzero `μ`. The [atomic sign and dispersion shift](../../LeanCondensedMatter/SecondQuantization/Fermionic/ImaginaryTime/MixedTimeOrdering.lean)
  enter the [ordered annihilation–creation trace](#two-point-series-and-self-energy).
  A trace identity for arbitrary lists of charged fields remains open.

**Two neutral bilinears.** On finitely many fermionic modes take
`K(λ) = H₀ − μN + λV` with number-conserving `V` of fixed even vertex width and real `μ`.
For `0 ≤ τ′ ≤ τ ≤ β`, let `T(λ)` denote the two-insertion trace above
with generator `K(λ)`, bare bilinears `A, B` and intervals
`β − τ, τ − τ′, τ′`. Put `Q(λ) = Tr exp(−βK(λ))`. Then
[`weightedPairedSourceDysonCoefficient_mul_partition_eq_trace`](../../LeanCondensedMatter/SecondQuantization/Fermionic/Diagrammatics/BilinearObservable.lean)
gives `Q(0) Dₙ = [λⁿ] T(λ)` at every order, with `Dₙ` the coefficient
computed in the free Gibbs state. The chemical-potential factors cancel
within each bilinear. At a tie the product is `AB`, not `(AB + BA)/2`.

The [formal four-field expansion](../../LeanCondensedMatter/SecondQuantization/Fermionic/Diagrammatics/BilinearObservable.lean)
factors for `β ≥ 0`. [Formal division](../../LeanCondensedMatter/SecondQuantization/Common/Perturbation/DysonTraceSeries.lean)
needs only a nonempty finite configuration space and removes pure-vacuum
components. The connected cumulant also subtracts the product of normalized
one-observable moments, retaining precisely the elementary partitions connected over
`{0,1} | {2,3}` (`groupedSourceCumulant_eq_sum_connectedOver`).
The disconnected contribution follows from the general signed refinement factorization.
Its constant term is the free Gibbs cumulant
(`constantCoeff_weightedGroupedSourceCumulantSeries_pair_eq_gibbs`).

**Normalization and imaginary-time response.**
`hasFPowerSeriesAt_weightedGroupedSourceCumulantSeries_pair` and
`hasFPowerSeriesAt_normalizedWeightedSourceDysonSeries_single` prove local convergence to
the connected two-point trace and the one-point expectation at zero time, respectively.
The interval coefficient-exchange API uses Mathlib's analytic composition with continuous
linear maps and the Banach algebra of continuous functions on a compact interval.
`analyticAt_and_coeff_taylorSeries_integral_analyticConnectedTwoInsertionTrace` applies
it to the thermal trace with the second insertion fixed at zero.
`coeff_taylorSeries_integral_eq_weightedGroupedSourceCumulantSeries_pair` expresses the
coefficient as an integral of the connected bilinear diagram coefficient with a
continuous weight, including the bosonic Matsubara phase.
Finite configuration averaging uses `PowerSeries.taylorSeries_finiteWeightedSum` and
`LinearMap.map_finiteWeightedSum` on the grouped series, after normalization and
connected subtraction in each configuration.
The finite Peierls response includes a separately normalized one-body contact.
`coeff_taylorSeries_finiteWeightedSum_peierlsThermalResponse` combines the integrated
connected diagram coefficient and contact coefficient at each configuration before
averaging. `finiteWeightedSum_peierlsThermalResponse_eq_channelResponse` identifies the
same average with the compatible positive-Matsubara Gibbs response channels.
Nonnegative normalized real weights (embedded in ℂ) give the quenched ensemble;
the Taylor parameter is the interaction coupling, not the static disorder strength.
`finiteWeightedSum_peierlsThermalResponse_eq_complexEnergyResponse_add_zeroMode` extends
this identification to every integer Matsubara index: at zero index the regular
response plus contact differs by β times the averaged connected equal-energy
covariance. `ResponseChannel.finiteComplexEnergyResponse` is holomorphic in the
open upper half-plane and its value at ℏω + iℏη (η > 0) equals the causal
adiabatic channel response. This uses the same finite spectral data at both
frequencies, not uniqueness of analytic continuation from a discrete grid.
The [finite Liouville coupling germ](../../LeanCondensedMatter/SecondQuantization/Fermionic/Transport/DiagrammaticLiouville.lean)
`peierlsLiouvilleResponse_ofReal_eq_causal` identifies the same normalized Gibbs
response at a real frequency with strictly positive switching. Under real-coupling
self-adjointness near zero, `taylorSeries_peierlsLiouvilleResponse_at_matsubara` matches
the established thermal diagram and contact series at each positive Matsubara
energy by the identity principle in the **coupling**, not in frequency. The
[affine coefficient formula](../../LeanCondensedMatter/QuantumTheory/LinearResponse/Lehmann/Eigenbasis/LiouvilleTaylor.lean)
`ResponseChannel.coeff_taylorSeries_liouvilleResponse_affine` gives an ordered
Liouville inverse and Gibbs-functional convolution at fixed energy where the
unperturbed shift is invertible. For a self-adjoint center, nonreal energy
guarantees this; it does not for a general complex Hamiltonian. That formula
is not a termwise continuation of the original diagram weights.
The [high-frequency Peierls bound](../../LeanCondensedMatter/SecondQuantization/Fermionic/Transport/DiagrammaticMatsubaraBoundary.lean)
distinguishes the normalized instantaneous contact from the dispersive response at a
fixed compatible interacting Gibbs system. At positive Matsubara energy `ν`, the
response minus contact is bounded by the sum of absolute transition weights divided
by `ν`. After multiplication by `iν`, its leading coefficient is the normalized
expectation of `BA − AB` (source `B`, measured current `A`); the error is bounded by
the first absolute gap moment divided by `ν`. These are estimates on the actual
finite response, not an interchange of the high-frequency limit with the coupling
Taylor series or disorder/volume limits.

At zero Matsubara index, `peierlsThermalResponse_static_eq_zero_of_commute_position`
proves cancellation for a self-adjoint finite Gibbs generator when the interaction
commutes with the measured position. The measured and source directions can differ.
The position commutator kills the equal-energy covariance, and the
[displacement sum rule](../../LeanCondensedMatter/Transport/FiniteConductivityTable/Eigenbasis.lean)
cancels the remaining correlation against the mixed contact.
For positive inverse temperature and self-adjointness near zero real coupling,
`taylorSeries_peierlsThermalResponse_static_eq_zero` gives the same cancellation
at each order of the connected expansion. Individual diagrams can be nonzero.
These statements use exact coordinate differences and concern the response to
a static vector potential, before conversion to an electric field.

At zero coupling, `peierlsThermalResponse_zero_eq_finiteTable_add_zeroMode` reduces
the diagram response to the canonical finite one-particle conductivity table with
Fermi occupations, the normalized one-body contact and the free particle-hole
zero-mode covariance. `finiteVolumeConductivity_peierlsThermalResponse_zero_eq_finiteTable`
uses the existing electric-field normalization at positive Matsubara energies.
Vanishing of the zero-energy residue is independent of cancellation of the
static contact term. At zero coupling,
[`finiteVolumeConductivity_freePeierlsChannel_eq_finiteTable`](../../LeanCondensedMatter/SecondQuantization/Fermionic/Transport/DiagrammaticResponse.lean)
identifies the causal full-Fock and one-particle responses at real frequency and
positive switching rate. In the same file, `freePeierlsConductivityTable_static_add_contact`
derives cancellation of the actual static hopping contact, including degenerate
energies, and `tendsto_freePeierlsConductivity_re_zero` gives zero real DC
conductivity with commuting site positions at fixed finite volume.

The [finite spectral f-sum rule](../../LeanCondensedMatter/QuantumTheory/LinearResponse/Lehmann/Eigenbasis/Table.lean)
weights each transition numerator by `E_m − E_n` for a source `−F B`.
Applying the commutator identity to `[H, A]` gives the full signed first
moment `⟨[B, [H, A]]⟩` by finite sum congruence. This does not assume a
continuum dispersion or convert the sum to a positive-frequency integral.
For opposite one-particle density shifts, orthonormality and `Equiv.sum_comp`
reduce this double commutator to the normalized expectation of
`E(k+q) + E(k−q) − 2 E(k)`. Periodic wraparound is retained. A constant
free-space curvature cannot be imposed globally on a finite periodic grid
unless that curvature vanishes.

The [finite Lindhard sum](../../LeanCondensedMatter/SecondQuantization/Fermionic/Thermal/Lindhard.lean)
specializes the connected free bubble to a momentum permutation and its inverse.
Mathlib's finite sum reindexing and differentiation rules reduce the two vertices
to one transition sum and differentiate the mean number. With a positive potential
coupling the static polarization is nonpositive. Equal energies contribute
`−β f(1−f)`, including at zero transfer, where the result is `−∂⟨N⟩/∂μ`.
At nonzero Matsubara energy the same bubble gives the complex Lehmann response
with the density vertices. Off the selected transitions, `dynamicLindhard_eq_sum`
reduces it to ordinary fractions. The uniform response vanishes at nonzero
energy. As `‖z‖ → ∞` in any complex direction, the leading weight cancels
by permutation. The limit of `z² Π₀(q,z)` is the same band second difference
as in the operator f-sum, now weighted by mode occupations. The finite
Lehmann table uses Mathlib's finite sum limit and a direct single-pole
remainder estimate. At poles the finite part does not represent a retarded boundary limit.

The [RPA equation](../../LeanCondensedMatter/SecondQuantization/Fermionic/Thermal/RPA.lean)
divides this extensive response by the positive volume once. The feedback equation works over ℂ
when the dielectric function is nonzero. At fixed transfer the dielectric
function tends to one, and `z² (1 − ε)` tends to the interaction times the
band f-sum per volume. This large-energy limit does not locate a finite
dielectric zero or establish a plasmon dispersion. For a repulsive static
interaction the dielectric function is at least one. Mathlib’s `eq_div_iff` and
`div_le_iff₀` give a unique screened interaction in `[0, v]` without a series
convergence assumption. For Thomas–Fermi screening, keep the 3D Coulomb kernel
at nonzero q and use the zero-transfer polarization. Mathlib's `HasDerivAt.div_const`
gives the density derivative D from the occupation sum. The screened kernel is
`g / (q² + g D)` with `g = 4πe²` in Gaussian units. Replacing the polarization
by its uniform value is an approximation. The continuum limit remains separate.

The [finite quenched Bastin comparison](../../LeanCondensedMatter/SecondQuantization/Fermionic/Transport/QuadraticResponse.lean)
`tendsto_finiteWeightedSum_quadraticConductivity_sub_bastin` sends positive
switching rate and resolvent width to zero independently, at fixed finite volume,
with static contact cancellation, a vanishing equal-energy measured-current
block, and isolated spectral neighborhoods inside the integration window.
For the Hall difference, `tendsto_quadraticConductivity_sub_swap_sub_bastin`
instead cancels the common contact and equal-energy contributions under vertex
exchange. The [traced Středa split](../../LeanCondensedMatter/Transport/Streda/TraceRepresentation.lean)
retains the occupation-weighted cutoff term, same-side terms and sea terms.
No identity at a common nonzero rate, coefficientwise analytic continuation, or
nonzero thermodynamic DC value follows.

**Static impurity diagram comparison ([#3380](https://github.com/naoki-cpp/LeanCondensedMatter/issues/3380)).**
The [finite second-moment action](../../LeanCondensedMatter/QuantumTheory/Disorder/Finite.lean)
`secondMoment_rankOne_of_eigenvectors` realizes the scalar pair moment on rank-one
site blocks. In the [finite-site fourth-order response](../../LeanCondensedMatter/Transport/Disorder/FiniteSiteTrace.lean),
the sampled fourth Wick rule is an independent hypothesis, not a consequence of
that pair moment or of fermionic Wick. The static amplitudes are shared across
insertions, not independent at different times. No instantaneous quartic
fermionic interaction or vanishing of general higher impurity cumulants is assumed.

The [finite-site Hall comparison](../../LeanCondensedMatter/Models/MassiveDirac/Streda/FiniteSiteHallComparison.lean)
`finiteSiteBastinHall_fourthOrder_of_site_wick` uses the same configuration
Hamiltonians in the strict-step Bastin integral and its fourth-order RA expansion,
retaining the lower cutoff primitive and sea terms separately. The
[model noncrossing comparison](../../LeanCondensedMatter/Models/MassiveDirac/Streda/BornLadder/DisorderComparison.lean)
`two_two_site_pairings_eq_terms_with_residuals` matches the two
two-plus-two noncrossing contractions to the existing one-insertion Born and
two-rung ladder terms, with explicit covariance and rung defects. In the
crossing contraction, three mixed placements give X and Ψ from the differently
ordered current blocks `A X R` and `R Y A`; both all-on-one-branch placements
remain. The [model Fourier comparison](../../LeanCondensedMatter/Models/MassiveDirac/Streda/FiniteFourierHallComparison.lean)
`finiteFourierCrossing_tracePerArea_eq_massiveDirac_model_add_defect` keeps
each block difference visible; the finite white-noise factor `g/a` with cell
area `a` yields the single per-separation weight `g² a`.

This is a topology comparison, not identification of either perturbation
parameter or of the strict step with the finite-temperature occupation. See the
[transport roadmap](transport.md#proved-model-specific-checkpoints) for
the subsequent regulator and spatial limits. The
[white-noise conductivity](../../LeanCondensedMatter/Models/MassiveDirac/Conductivity/Hall/GaussianWhiteNoise.lean)
uses the mixed source order with both local vertices dressed and takes the
displacement radius to infinity after the momentum cutoff.

## Statistics-independent moment boundary

For a formal series `Z` and connected contributions `κ` with `κ ∅ = 0`, assume
`PowerSeries.egfCoeff Z S.card = Finpartition.momentFromCumulant κ S` for **every** finite support `S`.
Writing `n = |S|`, the moment is `n! [Xⁿ] Z` and the connected contribution is
`n! [Xⁿ] log Z`. The [inversion route](../../LeanCondensedMatter/Math/RingTheory/PowerSeries/Cumulant.lean)
`Combinatorics.factorial_mul_coeff_logOf_eq_connectedContribution` works over
commutative ℚ-algebras, including empty support, via classical cumulants over all
set partitions ([Arizmendi et al., (2.3), (2.10) and item (1) after (2.12)](https://arxiv.org/pdf/1408.2977#page=6)).
A state must separately supply any [independence hypothesis](combinatorics.md#cumulants-and-independence).

[Vacuum component factorization](../../LeanCondensedMatter/SecondQuantization/Common/Perturbation/VertexDysonAmplitude.lean)
uses even widths for fermions, continuous vertex time factors and measurable locally bounded
pairing evaluations. For bosons assume [free partition summability](thermal-expectation-architecture.md#bosonic-boundary), not finitely many modes:

- [`dysonCoeff_ladderInteractionOn_mem_grandCanonicalGibbsDomain`](../../LeanCondensedMatter/SecondQuantization/Bosonic/Perturbation/InteractionExpansion.lean)
  allows any finite label support and arbitrary widths at each fixed order and time.
- [`factorial_mul_coeff_logOf_grandCanonicalGibbsDysonSeries_eq_sum_connectedDysonThermalAmplitude`](../../LeanCondensedMatter/SecondQuantization/Bosonic/Diagrammatics/LinkedCluster.lean)
  identifies the connected sum with the factorial-weighted log coefficient at
  every order, including zero, for a finite label type, arbitrary widths and time `β`.
  Odd total field counts give zero by Gibbs recursion and admit no perfect pairing.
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
block. The empty partition has zero blocks and weight one, so it normalizes the moment
series and contributes no linear term. This proves `Combinatorics.factorial_mul_coeff_logOf_eq_connectedContribution_replica`
without analytic continuation in `N` ([White, §3, (33)–(34)](https://arxiv.org/pdf/1507.02167#page=17)).
The [source topology rules](../../scripts/architecture/source_topology.json)
keep the two mathematical proofs independent and the fermionic theorem free of replica imports.

## Arbitrary finite external insertions and source cumulants

Like the even-width vacuum theorem, [the finite-mode fermionic external-field results](../../LeanCondensedMatter/SecondQuantization/Fermionic/Diagrammatics/LinkedCluster/SourceCumulants.lean)
use **number-conserving vertices of arbitrary fixed even width**. For `2E` fields the empty subset has
moment one and cumulant zero. Odd subsets have zero moment and connected series
**by definition**. In contrast, [`fixedExternalPartitionDysonFiber_eq_zero_of_oddBlock`](../../LeanCondensedMatter/SecondQuantization/Fermionic/Diagrammatics/LinkedCluster/PartitionFactorization.lean)
proves the integrated contribution vanishes for any partition with an odd block:
no vacuum-free diagram realizes it, for any real `β`.

`externalSubsetMomentSeries_eq_signedConnected` expands vacuum-free moments into
Koszul-signed partition sums. `externalSubsetSourceCumulantSeries_eq_connectedDiagramSeries`
inverts them on the selected support. Both identities hold for every real `β` on
an odd subset: each partition contains an odd block, and triangular inversion
preserves the vanishing of odd moments. Empty and two-slot supports also need no
sign condition on `β`. Only even supports of size at least four require `0 ≤ β`
in the factorization proof. Compare the charge selection rule after (3) and the
definition of truncated expectations in [(10)–(11) of Salmhofer](https://arxiv.org/pdf/0809.3517#page=3):
here the argument is a finite partition identity, not an analytic source-functional theorem.

At real `μ`, `grandCanonicalExternalSubsetSourceCumulantSeries_eq_connectedDiagramSeries`
has the same support condition and uses dispersion `ε − μ` and
[operator insertion factors](../../LeanCondensedMatter/SecondQuantization/Fermionic/ImaginaryTime/OperatorInsertion.lean).
The operator identity `grandCanonicalExternalSubsetMomentSeries_mul_normalizedPartition_eq_vertexDysonSeries`
holds for every even subset at `0 ≤ β`. The empty subset has moment one and recovers the normalized vacuum series.

### Formal source targets

**Proved for elementary fields.** With finitely many ordered exterior sources over
`ℂ[[λ]]`, the [source-polynomial identities](../../LeanCondensedMatter/SecondQuantization/Fermionic/Diagrammatics/LinkedCluster/ExteriorSourceMoments.lean)
give `M = exp C` and `C = log M` for the vacuum-normalized moments and signed
cumulants. The source expansions terminate by nilpotence; the coefficients are
still formal in the coupling. The polynomial identities require `0 ≤ β` if
there are at least four external slots. Compare [Salmhofer, §2.3, (10)–(11)](https://arxiv.org/pdf/0809.3517#page=4);
no analytic source functional is needed here.

**Proved for grouped subset moments.** For a nonempty support partitioned into
separated even groups (each lies wholly before or after each other group),
[`groupedSourceCumulant_eq_sum_connectedOver`](../../LeanCondensedMatter/SecondQuantization/Fermionic/Diagrammatics/LinkedCluster/GroupedSourceMoments.lean)
selects the signed elementary partitions `π` with `π ∨ ρ = ⊤` in the **ordinary**
cumulant on groups `ρ`. The condition selects connectedness *after* grouping;
the signs of the retained elementary terms remain. Four or more selected slots
require `0 ≤ β`. The classical selection rule is
[Leonov–Shiryaev, §2, (IV.d), original p. 348](https://www.mathnet.ru/eng/tvp4894), or
[Collins et al., §3.4, (11)](https://arxiv.org/pdf/math/0606431#page=17), not a fermionic
sign prescription. For the two kernel-weighted bilinears the
[operator-series comparison](../../LeanCondensedMatter/SecondQuantization/Fermionic/Diagrammatics/BilinearObservable.lean)
is already proved. Evenness alone does not allow arbitrary regrouping: sorting the two
even blocks `{1,3}|{2,4}` into increasing slot order requires one transposition.

**Proved at fixed interaction order and fixed vertex times.**
[`evenBlockDysonIntegrand_eq_sum_fixedTimeAmplitude`](../../LeanCondensedMatter/SecondQuantization/Fermionic/Diagrammatics/DysonDiagramExpansion/VertexCoefficients.lean)
equates the stable product of contiguous even source words and whole interaction
vertices, under the free Gibbs expectation and summed with their interaction weights,
to the existing oriented Wick-diagram sum. A monotone slot-to-source map gives each
word one time; equal-time ties retain the given leg order, with sources before
interactions. Only the interactions contribute Dyson factors. The external
chemical-potential factor is retained; even need not mean number conserving.

For any subset of those ordered even words, including the empty subset,
[`coeff_selectedEvenSourceMoment_mul_partition`](../../LeanCondensedMatter/SecondQuantization/Fermionic/Diagrammatics/LinkedCluster/GroupedSourceMoments.lean)
identifies each coefficient of the grand-canonical subset moment **multiplied by**
the normalized vacuum partition series with the ordered-simplex integral of the
physical product. Selected words use their original slots in order; omitted
words contribute the identity. This holds at arbitrary chemical potential and
nonnegative inverse temperature, including source/interaction ties.

**Proved for the full grouped graph at each finite interaction order.**
[`map_inl_preconnected_iff_connectedOver`](../../LeanCondensedMatter/Math/Combinatorics/SetPartition/GroupedGraph.lean)
identifies the partition join condition with preconnectedness after identifying
source slots in the same group. Every group must be represented, every original
component must meet a source, and interaction vertices are not identified.
[`coeff_groupedSourceCumulant_eq_sum_preconnected`](../../LeanCondensedMatter/SecondQuantization/Fermionic/Diagrammatics/LinkedCluster/GroupedSourceMoments.lean)
then expresses each coefficient of the grouped cumulant as a sum of the
original signed, integrated vacuum-free Wick amplitudes, selected by the full
grouped graph. For physical subset moments, apply
[`Finpartition.cumulantFromMoment_grouped_mul_elementWeights`](../../LeanCondensedMatter/Math/Combinatorics/Cumulant/Product.lean)
to the insertion factors and evaluate the diagram sum at dispersion `ε − μ`.
Each slot occurs once, so the full product multiplies the coefficient and can
differ from one even for an even word. The graph test requires a nonempty
source set, separated even groups and `0 ≤ β`.

A selected subset may be empty: its normalized moment is one. This differs
from adding an extra labeled identity as a vertex. The graph theorem indexes
represented (nonempty) blocks. An explicit empty word does not change any
subset moment upon inclusion. Its one-source cumulant is one; its mixed
cumulant with other sources is zero by [independence across the singleton
and the remaining sources](../../LeanCondensedMatter/Math/Combinatorics/Cumulant/Independence.lean).

At order zero one can make *both* cross-pairing signs visible. Take two
finite modes at zero free Hamiltonian, normalized trace, and
`Xᵢ = cᵢ + c†ᵢ`. In the four slots of two bilinears put
`X₀, X₀ + X₁, X₀ + 2X₁, 2X₀ + 3X₁`. Wick's three signed contributions are
`8 − 5 + 6 = 9`; the grouped covariance subtracts only the within-source
product `8`, leaving `−5 + 6 = 1`.

As a sign check at a tied first-order insertion, take two modes with zero free
Hamiltonian, normalized trace, and bilinears
`A = c†₀ c₁`, `B = c†₁ c₀`, `V = c†₀ c₀`. In stable order `A B V` the
connected trace is `⟨ABV⟩ − ⟨AB⟩⟨V⟩ = 1/4 − (1/4)(1/2) = 1/8`, since
`⟨A⟩ = ⟨B⟩ = 0`. Reversing the two source events gives `−1/8`; the
single Dyson interaction contributes a further minus in either order.
This checks the pointwise integrand, not its simplex integral.

**Proved for the finite Peierls response coefficients.**
[`coeff_weightedGroupedSourceCumulantSeries_pair_eq_sum_preconnected`](../../LeanCondensedMatter/SecondQuantization/Fermionic/Diagrammatics/BilinearObservable.lean)
applies the full grouped-graph test to the two current bilinears with arbitrary
one-body kernels. It preserves the two kernel weights and the oriented Wick
amplitude of each diagram.
[`coeff_taylorSeries_peierlsThermalResponse_eq_sum_preconnected`](../../LeanCondensedMatter/SecondQuantization/Fermionic/Transport/DiagrammaticResponse.lean)
identifies each coupling Taylor coefficient of the existing finite Peierls
thermal response with this connected diagram sum integrated against the
Matsubara phase, plus the separate normalized contact coefficient. This does
not establish a DC or thermodynamic limit. Interpreting a group as one
time-local operator requires its slot times to agree. Even block exchange
does not imply that the operators commute.

## Two-point series and self-energy

For two fields on finitely many fermionic modes with number-conserving
vertices of arbitrary fixed even width, [removing vacuum components](../../LeanCondensedMatter/Math/Combinatorics/PerfectPairing/VacuumDecomposition.lean) leaves a connected series.
Both external propagators remain.

[`vacuumFreeSourceDysonSeries_eq_connected_two`](../../LeanCondensedMatter/SecondQuantization/Fermionic/Diagrammatics/LinkedCluster/PartitionFactorization.lean)
holds for any real `β`. At `E = 1`, [`grandCanonicalExternalSubsetSourceCumulantSeries_eq_connectedDiagramSeries`](../../LeanCondensedMatter/SecondQuantization/Fermionic/Diagrammatics/LinkedCluster/SourceCumulants.lean)
identifies the full two-field cumulant with the connected subset series.
Use `externalSubsetSeries_eq_of_enumeration` with the identity enumeration and
`insertionChemicalPotentialFactor_twoPoint` to obtain the factor `exp(μ(τ' − τ))`
for annihilation at `τ` and creation at `τ'`.
For `0 ≤ β`, specialize `sourceVertexDysonSeries_eq_shiftedVacuumFree_mul_normalizedDysonPartitionSeries`
to the same fields. Applying `PowerSeries.coeff_mul` gives the fixed-order convolution with the normalized vacuum series.
For actual partition normalization, `normalizedWeightedSourceDysonSeries_eq_vacuumFree`
absorbs the insertion factors into the weights of any finite family.

The [Dyson product](../../LeanCondensedMatter/SecondQuantization/Fermionic/ImaginaryTime/MixedTimeOrdering.lean)
has the exchange sign, not the overall minus sign of the
[Green function](../../LeanCondensedMatter/SecondQuantization/Fermionic/Thermal/GrandCanonicalFreeGreenFunction.lean).
At zero coupling and equal times, the stable annihilation–creation order
gives `1 − fᵢ` on one mode with Fermi occupation `fᵢ`. The midpoint Green
function instead gives `fᵢ − 1/2`.

**Static one-body scattering.** For `0 ≤ τ ≤ β`,
[`taylorSeries_twoPointTrace_eq_connected`](../../LeanCondensedMatter/SecondQuantization/Fermionic/Diagrammatics/TwoPointTrace.lean)
identifies the normalized thermal trace with insertions `aᵢ(τ) aⱼ†(0)`
and the connected series coefficient by coefficient. This step holds for
number-conserving vertices of any fixed even width. Partition normalization
cancels all vacuum components. The two external legs must lie in one component.

Take `β > 0`, `ν = (2m + 1)π/β` and `K₀ = diag(ε)` including the chemical-potential
shift. For a fixed configuration the [one-body vertex](../../LeanCondensedMatter/SecondQuantization/Fermionic/Algebra/OneBodyVertex.lean)
gives `dΓ(V)`. The [equation of motion](../../LeanCondensedMatter/SecondQuantization/Fermionic/Thermal/MatsubaraEquation.lean)
uses trace cyclicity, the fermionic phase and the CAR at the endpoints.
With the Green-function minus sign it yields `(iν − K₀ − λV)G = 1`
wherever the partition function is nonzero. Analyticity in the supremum
norm on `[0, β]` permits termwise integration near zero coupling.
Writing `G₀ = (iν − K₀)⁻¹`,
[`integral_connectedSourceDysonCoefficient_oneBody`](../../LeanCondensedMatter/SecondQuantization/Fermionic/Diagrammatics/ImpurityGreen.lean)
gives `[λⁿ]G = G₀(VG₀)ⁿ` for every `n`, with the same potential at every
insertion. See [Brouwer, Eqs. (4.42)–(4.44)](https://muellergroup.lassp.cornell.edu/Basic_Training_Spring_2013/Field_Theory_files/brouwer_notes.pdf)
and the [finite disorder average](transport.md#proved-disorder-chain).

Mathlib supplies `spectrum.hasFPowerSeriesOnBall_inverse_one_sub_smul`.
The [affine inverse expansion](../../LeanCondensedMatter/Math/Analysis/PowerSeries/Neumann.lean)
factors out an invertible constant on the right, so the same noncommutative
coefficient formula applies to matrices and Liouville operators.

**One-particle irreducibility.** `unamputatedOneParticleIrreducibleTwoPointDysonSeries`
takes a single dispersion with no separate `μ` factor. It retains both external
propagators and [requires a nonempty interaction sector](../../LeanCondensedMatter/SecondQuantization/Fermionic/Diagrammatics/TwoPoint.lean).
The **full** graph must be connected before and after removal of any single
internal pair, keeping other parallel pairs. For a preconnected finite-leg pairing with even
unmarked arities, [`PairingOn.preconnected_withoutPair_iff_marked_connected`](../../LeanCondensedMatter/Math/Combinatorics/PerfectPairing/VertexGraph.lean)
reduces this test to reachability among marked vertices.

For a reducible connected two-terminal pairing, `PairingOn.exists_first_internal_bridge`
identifies the first block by the vertices that stay reachable from the source under
every internal cut. Its complement is connected to the other terminal. This is a
vertex partition, before reattaching external legs or assigning amplitudes.

**Target.** Factor the connected sum into chains of bridge-free components,
including the ordering signs and sums over internal labels. Fix the Green
function convention and an invertible free propagator before removing the
two external legs and identifying the Dyson self-energy.

## Higher-point diagram-selection boundary

For `2E > 0` fields, [`vacuumFreeExternalComponentPolynomial_coeff_one`](../../LeanCondensedMatter/SecondQuantization/Fermionic/Diagrammatics/DysonDiagramExpansion/Series.lean)
selects diagrams with a single component at fixed order, assuming no vacuum bubbles.

## Open work

### Analytic source functional

With finitely many Grassmann sources, the source polynomial terminates.
Analyticity in the interaction strength is a separate requirement.
Construct its coefficients from [normalized thermal traces](#analytic-thermal-insertion-traces)
on a common neighborhood of zero coupling. Set the source-free term to one.
Show that the Taylor coefficients of the source logarithm reproduce the
[signed formal cumulants](#formal-source-targets). This requires no
infinite-volume limit.
