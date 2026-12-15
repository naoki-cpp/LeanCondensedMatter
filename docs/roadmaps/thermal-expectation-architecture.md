# Thermal expectation and Bloch--de Dominicis architecture

## State-independent expectation boundary

For bounded observables, the physical normalized expectation is

```lean
QuantumTheory.DensityOperator.expectation
    (ρ : QuantumTheory.DensityOperator H) : (H →L[ℂ] H) →L[ℂ] ℂ.
```

Finite-dimensional trace and occupation-basis formulas are representations of this same expectation,
not alternative state models. Here *canonical* in a declaration's documentation can mean the
preferred representation/API; it must not be interpreted as a fixed-particle-number canonical
ensemble. A density operator and its expectation do not prescribe any particle-number ensemble.

For a finite configuration type, `Common/Algebra/FiniteHilbertOperator.lean` owns the finite Hilbert
basis and transport of algebraic Fock endomorphisms to bounded operators. The thermal state is the
generic pure-point Gibbs density operator from `QuantumTheory.Gibbs.Eigenbasis`; the finite
SecondQuantization layer only supplies the representation-specific adapter.

`Common.gibbsExpectation energy β hsum` is the dimension-independent normalized Gibbs
functional on bounded operators of `CompletedFock Config`. It requires summable Boltzmann
weights but **not** `Fintype Config`, and it delegates to the existing
`DensityOperator.expectation` without constructing a second density state.
`Common.finiteGibbsExpectation energy β A` remains a finite-algebraic evaluation adapter.
The canonical `finiteGibbsExpectation_eq_completed_of_algebraicCore` bridge directly
identifies these two APIs whenever the bounded completed operator extends `A`.
The finite fermionic two-point contractions now use that bridge directly at explicit
chemical potential, deriving their Fermi–Dirac values from completed bounded CAR/KMS
operators. The free grand-canonical Green function evaluates its finite Gibbs
expectation using the common Gibbs-expectation API.
The finite-mode-supported one-body bilinear mean now states its result using
`Common.gibbsExpectation` directly, for arbitrary fermionic mode types under
the grand-canonical Gibbs summability hypothesis. The finite second-quantized
one-body expectation remains a finite-coordinate theorem, bridged to this
completed bounded-operator mean rather than re-proving its Gibbs average.
Finite-coordinate trace-ratio and Wick lemmas remain finite specializations; this
does not assert bounded extensions of arbitrary infinite-dimensional ladder products.

The finite Gibbs expectation satisfies the usual trace-ratio formula

```text
Tr[e^{-βH₀} A] / Tr[e^{-βH₀}].
```

## Coordinate infrastructure

Finite density-state expectations are finite-index instances of
`DensityOperator.expectation_eq_tsum_diagonal`. Completed-space bounded-operator expectations
use the same dimension-independent diagonal formula; summability comes from the Gibbs
density state's trace-class condition. Finite algebraic operators still require the
finite-dimensional transport to bounded operators.

The reusable finite coordinate layer is split by responsibility:

| Owner | Responsibility |
|---|---|
| `QuantumTheory/Gibbs/Boltzmann.lean` | Real Boltzmann weights, partition functions, normalized probabilities, mean energy, and the Shannon entropy sum. |
| `QuantumTheory/Gibbs/Eigenbasis.lean` | Gibbs density states built from energy eigenbases and scalar Boltzmann data. |
| `Common/Algebra/FiniteHilbertOperator.lean` | Finite Hilbert realization and algebraic-operator transport. |
| `Common/Thermal/GibbsExpectation.lean` | Summability-aware Gibbs expectation on bounded completed operators, independent of finite configuration types. |
| `Common/Thermal/FiniteGibbsExpectationBridge.lean` | Finite algebraic Gibbs adapter and finite probability formula. |
| `Common/Thermal/FiniteGibbsCoordinate.lean` | Free trace as a real partition function cast to `ℂ`, and normalized trace ratios. |
| `Math/Analysis/InfiniteSum/FinsuppTrace.lean` | Summability-aware diagonal trace infrastructure. |
| `Common/Algebra/FiniteTrace.lean` | Finite algebraic Fock trace in occupation coordinates and its summable-trace identity. |
| `Common/Thermal/BlochDeDominicis/NormalizedTwoPointTrace.lean` | Statistics-independent normalized two-point diagonal trace identity with explicit summability and nonzero denominators. |
| `Common/Thermal/BlochDeDominicis/GibbsExpectation/` | Finite Gibbs-state specializations: two-point, peel, four-point, recursion, and its finite Gibbs pairing theorem. |

For any finite configuration type, `Common.traceFock_diagonalEvolution_eq_eigenbasisPartitionFunction`
identifies the free trace with the real `QuantumTheory.eigenbasisPartitionFunction` cast to `ℂ`.
This same `Z₀` is the constant term of the formal Dyson trace series and the value of the
analytic partition function at zero coupling. Normalizing by `Z₀` requires a nonempty
configuration type. See [Shnirman, *Statistical Physics (Part II)*, §II](https://www.tkm.kit.edu/downloads/ss2018_theof_2/script.pdf#page=5),
the definition after (12) and Eqs. (17), (20). The energy supplied to these finite identities
determines the Gibbs weights; the trace formula does not select a particle-number sector.

## Canonical and grand-canonical conditioning

`Common/Thermal/GrandCanonicalSectorDecomposition.lean` owns the scalar bridge:
the fugacity is `z = exp (β μ)`, and the multiplier of a canonical weight
at fixed particle number `N` is `z^N = exp (β μ N)`. Since `z^N ≠ 0`, global
Gibbs summability gives summability on every sector, even for infinite bases.
Regrouping by particle number gives `Ξ = ∑_N z^N Z_N` and `∑_N p_N = 1`.
For a nonempty sector, `p_N = z^N Z_N / Ξ > 0` and the conditional distribution
is canonical; empty sectors contribute zero without a normalized density.
See [Princeton PHY 511, Week 5, Lecture 10](https://bernevig.lab.princeton.edu/teaching/phy511-week05.pdf#page=15),
Eqs. (2), (9)–(12).

`Common/Thermal/CanonicalGrandCanonicalCompatibility.lean` uses this scalar
data to prove the completed-Fock bounded-operator identity
`P_N ρ_GC P_N = p_N ρ_{N,full}`, where `ρ_{N,full}` is the existing
isometric zero extension of the canonical density. The left-hand side
is an unnormalized positive operator, not itself a density state.
The full grand-canonical density is also the operator-norm convergent series
`ρ_GC = ∑_N p_N ρ_{N,full}`, with empty sectors contributing zero. This
follows by regrouping the absolutely summable occupation-basis rank-one
operator series. Each block is trace class; trace-norm convergence is not
asserted by this operator-norm identity.

The bounded-observable expectation identity uses the corresponding absolutely
convergent diagonal trace series and the full-Fock canonical sector formula.
Operator-norm convergence alone would not justify interchanging traces and
infinite sums.

The **bounded-observable** grand-canonical expectation decomposes into a weighted sum over
canonical particle-number sectors, including empty sectors. This mixture satisfies the
completed fermionic Wick pairing theorem; an individual sharp-`N` state need not.
The common particle-number moment theorem requires explicit integrability, not a
bounded-observable result for an unbounded number operator. For free fermions this
condition follows from Gibbs summability: Mathlib's `summable_finsetProd_of_summable_norm`
applied to twice each mode weight gives a summable majorant with factor `2^N ≥ N`.

Trace-norm convergence of the sector mixture, sector-probability conservation
under specified open-system dynamics, and relative-entropy/thermalization results
remain separate questions. A fixed mean particle number `⟨N̂⟩` does not determine
a sharp-number sector or the complete sector distribution `p_N`. Likewise,
`[H, N̂] = 0` conserves the sector probabilities under unitary evolution, but
does not by itself imply relaxation to a canonical Gibbs state. Conservation
of each `p_N` under open dynamics requires that the dynamics preserve the
corresponding number-sector projectors; thermalization within those sectors
requires additional dynamical assumptions.

## Generic pairing recursion

`Common/Thermal/BlochDeDominicis/ExpectationRecursion.lean` owns

```lean
ExpectationPairingRecursion Operator s
```

with only the ordered expectation, pair values, admissibility, empty normalization, pair-deletion
stability, and an assumed first-pair recurrence. The theorem
`ExpectationPairingRecursion.bloch_de_dominicis` derives the full pairing expansion.

The generic recursion has no occupation basis, trace implementation, density-state construction,
finite-dimensional assumption, or ensemble choice. Its `admissible` predicate is where analytic
obligations such as summability, integrability, domain closure, and KMS hypotheses enter. It does
not assert that an arbitrary fixed-`N` state is Gaussian: the pairing theorem applies only after
its first-pair recurrence is proved for the specific state.

The generic induction remains in `ExpectationRecursion.lean`. The concrete finite Gibbs
specialization `finiteGibbsExpectation_prod_eq_sum_pairing` is colocated with its implementing
`finiteGibbsExpectationRecursion` in `GibbsExpectation/Recursion.lean`. Both are formulated in
terms of an arbitrary energy function on configurations; the Gibbs implementation does not decide
whether those configurations represent a fixed-`N` sector or the full Fock space.

## Fermionic implementations

The finite Gibbs implementation specializes the generic recursion using the finite pure-point Gibbs
state, imaginary-time evolution, trace-ratio identity, and KMS/exchange relations.
The finite quartic Dyson coefficient identity accepts an arbitrary occupation-energy
function for `Common.finiteGibbsExpectation`, while the physical imaginary-time generator
remains `fermionEnergy ε`.
The external-insertion mixed-atomic and interaction-picture vertex Dyson coefficient APIs
accept explicit μ and evaluate directly via `Common.finiteGibbsExpectation` at
`fermionEnergy (ε - μ)`, while existing diagrammatic and vacuum-factorization theorems
use the effective-dispersion diagrammatic core. The physical vertex Dyson series at arbitrary μ
factors into the normalized vacuum series at ε − μ and the vacuum-free diagram series times
the product of the external-field factors. The explicit-μ subset moment and connected-source
cumulant endpoints use the same factor; its multiplicativity over disjoint partition blocks
preserves the signed partition identity.
The finite two-point operator Dyson coefficient, connected coefficient, and
partition-normalized formal series accept arbitrary real μ. The linked-cluster
factorization reuses the effective-dispersion diagram expansion at ξ = ε - μ:
number-conserving quartic vertices are invariant under the shift and the physical
external fields supply exp (μ (τ' - τ)). The normalized vacuum trace uses ξ.
Concrete ensemble-specific Dyson/Wick statements choose the Gibbs
energy separately; no finite density-state adapter is required by the coefficient expansion.
Finite fermionic contractions, one-body expectations, Wick amplitudes, and Dyson consumers
use the generic finite Gibbs expectation or eigenbasis density operator directly, with
`Common.grandCanonicalEnergy ε μ` when the chemical potential is explicit.
Where the diagrammatic series still specializes to `μ = 0`, this choice is explicit
and does not constitute a fixed-number canonical state.
`grandCanonicalTimedFieldPairContraction ε β μ` uses the generic finite Gibbs functional
at effective dispersion `ε - μ` with physical imaginary-time fields at `ε`. Existing
diagrammatic consumers explicitly choose `μ = 0` at these endpoints.
In `Fermionic.grandCanonicalFreeGreenFunction ε β μ`, **grand-canonical** describes the
state, not the generator of imaginary-time translations. The free propagator is
`G₀ᴴ(Δτ) = exp(−μ Δτ) G₀ᴷ(Δτ)`, where `K = H − μN` and `Δτ = τ − τ′`.
For `−β < Δτ < 0`, antiperiodicity of `G₀ᴷ` means that
`G₀ᴴ(Δτ + β) = −exp(−βμ) G₀ᴴ(Δτ)`. The two factors cancel in a neutral
bubble, not in a single charged line. See [Sasagawa and Tanaka, Eqs. (4), (14)–(15)
and (25)](https://arxiv.org/pdf/1105.1423#page=3), translated to `τ = it`.
The one-body endpoint `finiteGrandCanonicalGibbsDensityOperator_expectation_finiteSecondQuantization`
instead takes explicit `μ` and evaluates the generic eigenbasis Gibbs state at
`Common.grandCanonicalEnergy ε μ`. The full-Fock partition function is
`Common.grandCanonicalPartitionFunction ε β μ`; the finite fermionic product theorem
also accepts explicit `μ`.

`Fermionic.Thermal.FreeEntropy` evaluates the occupation probabilities directly
from the diagonal contractions `⟨cᵢ† cᵢ⟩`. The mean-energy lemma uses `μ = 0` for
its supplied dispersion; the grand-canonical entropy theorem applies it to
`ξᵢ = εᵢ − μ` to obtain `⟨H − μN⟩`. The binary-entropy formula specializes the
generic pure-point Gibbs entropy identity on the full occupation space, not a
fixed-number sector.

`Fermionic.Thermal.BoltzmannSummability` owns the **arbitrary-mode** fermionic theorem
that one-particle Gibbs summability at the effective dispersion `ε - μ` is equivalent to
summability over **all** occupation configurations at explicit `μ`. It also proves the
infinite-product partition formula `Ξ(β, μ) = ∏' i (1 + exp (-β(ε i - μ)))`.
Neither theorem assumes `[Fintype Mode]`; the finite real product formula in the same module
is obtained directly by `tprod_fintype` and finite Gibbs summability. In infinite systems where the one-particle weights are not
summable, restriction to singleton occupations rules out a normal full-Fock Gibbs density; a
separate algebraic KMS/quasifree treatment may be required.

The completed CAR algebra identifies each bounded occupation projection
`completedNumberOperator i` with `completedCreate i ∘ completedAnnihilate i`, for
arbitrary modes. The two-point Gibbs pairing formula then proves the **single-mode
Fermi--Dirac expectation** at explicit `μ`, without `[Fintype Mode]` or a finite trace.
This is an exact expectation of a bounded projection, not an assertion that the
potentially unbounded *total* number or Hamiltonian is a bounded observable.

The completed free-fermion implementation lives under `Fermionic.Thermal.Completed`.
It uses `Common.grandCanonicalGibbsDensityOperator (Config := Fermionic.Occupation Mode) ε β μ`
without an additional zero-chemical-potential fermionic density constructor. Its completed CAR
intertwining and KMS factors use the effective thermal dispersion `ε i - μ`. The first-pair/peel
and Wick pairing recursion are instantiated for this explicit grand-canonical state, with no
finite-mode assumption introduced into the generic recursion. Fermionic KMS factors are
exponentials of real energies, so `1 + g` is automatically nonzero; the completed fermionic
pairing-recursion adapter consequently uses `admissible := True`. The Gibbs state still requires
summability over occupation configurations. Finite-mode contraction and one-body expectations
use `Common.finiteGibbsExpectation_eq_completed_of_algebraicCore` directly to transport
expectations from algebraic observables to their bounded completed extensions.
Finite-coordinate trace ratios are handled directly by
`Common.finiteGibbsExpectation_eq_summableDiagonalTraceRatioLinear`.

Unbounded observables do not use `DensityOperator.expectation`. The completed total-number operator
is owned by `Fermionic.CompletedSpace.Diagonal`. Its integrability condition and spectral mean
are the statistics-independent `Common.GrandCanonicalParticleNumberIntegrable` and
`Common.grandCanonicalParticleNumberExpectation`; the fermionic
`Thermal.Completed.TotalNumberExpectation` module connects this mean to diagonal matrix elements
of the completed density and unbounded number operators. Potentially unbounded energy expectation
remains generic in `QuantumTheory.Gibbs.Boltzmann`; there is no public
arbitrary-diagonal thermal expectation API.

Bosonic two-field occupation-diagonal coefficients are algebraic imaginary-time facts, owned by
`Bosonic/ImaginaryTime/ImaginaryTimeEvolution.lean`. The single mode-indexed theorem
`diagonalCoeff_evolve_annihilate_comp_create` uses `Common.matrixCoeff` at equal occupation indices; its equal-mode
and distinct-mode cases do not require Gibbs summability or temperature assumptions.

## Bosonic boundary

Even for finite `Mode`,

```lean
Bosonic.Occupation Mode := Mode →₀ ℕ
```

is infinite. `Bosonic/Thermal/ConvergenceAwareGibbs.lean` therefore defines a grand-canonical normalized functional parameterized by explicit `ε`, `β`,
and `μ` on a summability domain, rather than pretending that finite-configuration traces apply.
The linear expectation is defined on the summable-operator submodule; additivity retains explicit summability hypotheses. The shared effective-energy transport uses `ξ i = ε i - μ`; physical Dyson evolution continues to use `ε`.

`Bosonic/Thermal/FreeThermalField.lean` owns the free thermal field labels, ordered algebraic-Fock
products, and normalized pair kernel independently of pairing recursion. KMS, product summability,
and the identification of the kernel with the scalar CCR/KMS ratio consume these data directly.
`Bosonic/Thermal/BlochDeDominicis/ConcreteExpectationRecursion.lean` directly instantiates
the Common pairing recursion with `grandCanonicalGibbsExpectation ε β μ`; its
KMS factors and pair kernel use the effective thermal energy `ξ i = ε i - μ`.
The public `grandCanonicalGibbsExpectation_eq_sum_pairing_concrete` accepts explicit `μ`,
summability of every finite ordered product, and a nonzero partition trace, without finite modes.
The finite-mode coefficient expansion supplies these witnesses using the existing convergence theorems.
Under `0 < β * (ε i - μ)`, finite ordered free-field products have summable Gibbs numerators,
including products after pair deletion. The first-pair recurrence and KMS rotation supply the
analytic hypotheses before the representation-independent pairing induction. This grand-canonical
Wick conclusion does not extend automatically to a sharp-particle-number canonical state.

## Dependency boundary

```text
ExpectationRecursion
        ↑
representation-specific expectation/KMS data
        ↑
public Bloch--de Dominicis theorem.
```

The generic recursion must remain independent of finite-coordinate or representation-specific Gibbs
implementations.

## Ensemble-parameter dependencies

A statistics-independent operator algebra does not make a Gibbs expectation
or trace ensemble-independent: the chosen state is a separate input.

| Layer | Existing owner | Ensemble dependence |
|---|---|---|
| Algebraic operator products, imaginary-time Dyson coefficients, coefficientwise integration | `Common.Perturbation.DysonExpansion`, `Common.Perturbation.FiniteOperatorIntegral` | No Gibbs state, fixed particle number, or chemical potential is assumed. |
| Formal series normalization and connected/moment/cumulant combinatorics | `RingTheory.PowerSeries.Normalization`, `RingTheory.PowerSeries.Moment`, `Combinatorics.Cumulant` | Purely algebraic; state-dependent moment identities are *inputs* to the connected-diagram proof. |
| Normalized two-point subtraction and bilinear-observable field expansions | `connectedCorrelation`, `Fermionic.ImaginaryTime.BilinearObservable` | The subtraction and finite-sum expansion do not require Gibbs; physical second-cumulant interpretation requires normalization. |
| Abstract thermal pairing induction | `Common.Thermal.BlochDeDominicis.ExpectationRecursion` | The induction is generic, but each concrete state must prove its first-pair recurrence; fixed-`N` Wick factorization is **not** automatic. |
| Finite trace ratios and normalized Dyson trace-series coefficients | `Common.Thermal.FiniteGibbsCoordinate`, `Common.Perturbation.DysonTraceSeries` | Concrete Gibbs specialization on the supplied finite configuration type. That type may be a selected sector or all configurations; the trace ratio alone does not select an ensemble. |
| Completed / infinite-occupation Gibbs realizations | `QuantumTheory.Gibbs.Eigenbasis`, `Bosonic.Thermal.ConvergenceAwareGibbs` | Density states require summable weights; unbounded bosonic algebraic observables also require an explicit summability domain with `μ` in the thermal weight. |

**Ensemble boundary.** Use sharp `N` or chemical potential `μ` only in the
appropriate physical state constructors and their genuinely ensemble-dependent expectations.
Do not thread either parameter through formal Dyson coefficients, generic pairing
combinatorics, abstract connected correlations, or cumulant inversion. The grand-canonical
KMS rotation uses the effective Gibbs generator `K = H - μ N̂`, whereas
the physical imaginary-time field and Dyson evolution used here is generated
by `H`. A sharp-`N` canonical state is not generally KMS for charged
creation/annihilation fields on the full field algebra; any KMS assertion
restricted to the number-preserving subalgebra needs its own domain and
hypotheses. Such restricted KMS conditions do not determine the sector
weights `p_N` or imply thermalization. A nonempty finite bosonic mode type still has an infinite Fock occupation
space (the empty mode type has only the vacuum). Finiteness of the mode
type alone therefore cannot justify omitting occupation-space summability
hypotheses.

The fixed-`N` canonical and explicit-`μ` grand-canonical state constructions are
available. The finite-mode **bosonic coefficientwise formal** Dyson linked-cluster theorem
allows label-dependent even vertex widths and arbitrary real `μ` under `0 < β * (ε i - μ)`.
It does not establish an analytic interacting partition function. Sharp-sector
dynamical/KMS questions, interacting convergence, and infinite-volume limits
remain separate targets.

## Open work

- extend the established free-field product summability and KMS/exchange recurrence to further
  operator families with explicit domain conditions;
- establish a justified bosonic operator-integration boundary;
- characterize completed bosonic mixed-mode/quartic weighted domains and control
  interacting Hamiltonians beyond the existing densely defined quartic operators;
- extend connected expansions from the proved fermionic two-point case to higher/source insertions;
- formulate infinite-mode and thermodynamic-limit results with explicit analytic hypotheses.

## Scalar exchange expansion

`ScalarExchange.peelSum` in `Math/Algebra/QCommutator.lean` directly defines the finite
position-indexed exchange sum, for both labelled factors and factors paired with scalar coefficients.
It preserves the order of the remaining factors after deleting one position and accepts an arbitrary
exchange factor. The exchange-product theorem derives the recursive step locally. Common finite Gibbs, bosonic free Gibbs, and completed
fermionic Gibbs proofs use these algebraic identities directly. CCR/CAR relations, KMS rotation,
trace identities, and summability remain in the respective thermal implementations.
Bosonic and completed fermionic first-pair reductions solve the scalar exchange and rotation
equations directly using Mathlib's field equality and linear combination rules, with remainder
coefficients `1` and `-1` respectively. Their KMS proofs, denominator nonvanishing, and fermionic
odd-tail sign proof remain in the representation-specific consumers.

`Common/Thermal/BlochDeDominicis/ExpectationRecursion.lean` also owns
`indexedPeel_sum_eq_firstPair`: it distributes the scalar KMS ratio through a finite indexed
peel, reindexes each erased tail, and replaces bare exchange coefficients by normalized
contractions at the actual tail positions. This is the step from Eqs. (2) to (3) in
[Gaudin (1960), pp. 90–91](https://doi.org/10.1016/0029-5582(60)90285-6). The finite Gibbs,
completed fermionic and free bosonic adapters share the conversion; exchange/KMS and analytic
conditions remain representation-specific.

`Common/Thermal/BlochDeDominicis/NormalizedTwoPointTrace.lean` applies the general trace peel
theorem to a singleton coefficient-paired tail. Its
`normalizedTsumTrace_comp_eq_div_of_qCommutator` accepts an arbitrary configuration type;
finite types are included without a countability assumption. Summability of the rotated
double series gives both ordered diagonals by Fubini and KMS rotation. Their difference
gives the peel series directly, without a separate partition-diagonal assumption.
Nonzero partition and exchange denominators remain explicit.

The finite Gibbs two-point theorem supplies automatic finite summability and the canonical
density-state trace bridge. `Bosonic/Thermal/BlochDeDominicis/FreeFirstPair.lean` uses ladder KMS
rotation, CCR exchange, and the general finite ordered-product Gibbs-domain theorem for all ordered
products, identifying the scalar first-pair factor directly with the Bose kernel. There is no separate
two-point trace proof. Neither construction defines another normalized state or assumes closure of
arbitrary summable operators under composition.

## Exponential denominators

The bosonic Bose and KMS denominator proofs use Mathlib's
`Complex.re_eq_re_of_cexp_eq_cexp` directly: an exponential equal to one has exponent with
zero real part. Positivity or negativity of the exponent follows from the explicit positive
Boltzmann-exponent hypothesis. No representation-specific denominator theorem is needed.
