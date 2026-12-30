# Thermal expectation and Bloch–de Dominicis architecture

## Bounded observables and Gibbs states

`QuantumTheory.DensityOperator.expectation` acts on bounded operators without fixing
an ensemble. For a nonempty energy basis and summable Boltzmann weights,
`QuantumTheory.hasSum_eigenbasisGibbsDensityOperator_expectation` gives its
convergent Gibbs diagonal series. On completed Fock space take
`Common.completedHilbertBasis`; finite configuration count is not required.

## Coordinate infrastructure

| Scope | API and obligations |
|---|---|
| Scalar weights | `QuantumTheory.Gibbs.Boltzmann` defines partition sums, probabilities, energy and entropy. A sum written with `tsum` does not certify convergence. |
| Finite configurations | `Common.traceFock_diagonalEvolution_eq_eigenbasisPartitionFunction` identifies the free trace with the real partition sum cast to ℂ. It is the constant term of the formal Dyson trace series and the analytic trace at zero coupling. |
| Finite **nonempty** configurations | `Common.finiteGibbsExpectation_eq_trace_div` gives `Tr(exp(−βH₀) A) / Z₀` for algebraic endomorphisms, with `Z₀ ≠ 0`. `Common.finiteGibbsExpectation_eq_summableDiagonalTraceRatioLinear` gives the coordinate form. |
| Finite **nonempty** configurations vs completion | `Common.finiteGibbsExpectation_eq_completed_of_algebraicCore` identifies the expectations when a bounded completed operator agrees with the finite algebraic one. |

The supplied energy fixes the weights, not the trace notation. Compare
[Shnirman, §II, after (12) and Eqs. (17), (20)](https://www.tkm.kit.edu/downloads/ss2018_theof_2/script.pdf#page=5).

## Canonical and grand-canonical conditioning

For summable grand-canonical weights, group by particle number:
`Ξ = ∑ₙ zⁿ Zₙ`, `pₙ = zⁿ Zₙ / Ξ`, `∑ₙ pₙ = 1` with `z = exp(βμ)`.

`SecondQuantization.Common.Thermal.GrandCanonicalSectorDecomposition` proves
convergence of both sector series and canonical summability on every sector.
Conditioning on a **nonempty** sector gives its canonical law; an empty sector
has weight zero and needs no normalized state. See
[Princeton PHY 511, Lecture 10, Eqs. (2), (9)–(12)](https://bernevig.lab.princeton.edu/teaching/phy511-week05.pdf#page=15).

`SecondQuantization.Common.Thermal.CanonicalFullFock` constructs `ρₙ` from sector weights extended
by zero and proves convergence of its diagonal expectation series, even for
bounded operators that mix sectors.
`SecondQuantization.Common.Thermal.CanonicalCompatibility` identifies `ρₙ` with the embedded sector density.

`SecondQuantization.Common.Thermal.CanonicalGrandCanonicalCompatibility` proves
`Pₙ ρ Pₙ = pₙ ρₙ` on nonempty sectors. The compression has trace `pₙ`, not necessarily one.
Separate convergence proofs distinguish operator-norm convergence of `∑ₙ pₙ ρₙ`
to `ρ` from convergence of the expectation series. The latter follows by
regrouping the absolutely summable diagonal, not by trace continuity in operator norm.

The first-moment identity `⟨N⟩ = ∑ₙ n pₙ` requires both a normalizable state
and summable number-weighted probabilities. Outside that domain, Lean's total
sums can return zero without any normalized law. The [free-fermion first moment](completed-space-and-infinite-mode.md#thermal-boundary)
follows from its partition-sum condition. A mean number need not select a
sector; conservation does not imply equilibration.

## Generic pairing recursion

`ExpectationPairingRecursion.bloch_de_dominicis` expands admissible lists of
`2n` operators into weighted pairings. Admissibility must survive pair deletion;
the ordered expectation must equal one on the empty list and satisfy the first-pair
recurrence for the supplied pair values. No basis or ensemble is assumed.

The [finite Gibbs realization](../../LeanCondensedMatter/SecondQuantization/Common/Thermal/BlochDeDominicis/GibbsExpectation/Recursion.lean)
`finiteGibbsExpectation_prod_eq_sum_pairing` permits arbitrary energies on a
finite nonempty configuration space. At each zero-based position `i` with
`i + 3 < 2n`, require scalar thermal rotation `exp(−βΔᵢ)`, a nonzero
`1 − ζ exp(βΔᵢ)`, and scalar exchange brackets with every later operator.
Deleting a pair preserves order. The final two operators already give their
ordered Gibbs contraction, so no rotation or mutual exchange conditions are
needed within the last three positions. At four points only the first operator
must rotate and have scalar brackets with the other three.

## Scalar exchange expansion

`ScalarExchange.peelSum` deletes one position while preserving the remaining
order. `indexedPeel_sum_eq_firstPair` converts the weighted exchange terms to
contractions at the actual tail positions. See [Gaudin (1960), Eqs. (2)–(3)](https://doi.org/10.1016/0029-5582%2860%2990285-6).

For a normalized expectation with a scalar peel on **every** odd tail,
`ExpectationPairingRecursion.ofIndexedPeel` uses the singleton tail to identify
the contraction with the actual two-field expectation. The free bosonic and
completed fermionic states supply this stronger hypothesis separately; the
finite Gibbs theorem above only requires admissible subwords.

For a field of energy shift `Δ` under the Gibbs generator `K`,
`LadderLabel.kmsFactor` in `Common.Thermal.Occupation` gives `r = exp(−βΔ)`. The
scalar multiplier is `r/(r − ζ) = 1/(1 − ζ exp(βΔ))`. In
`Common.normalizedTsumTrace_eq_peel_div` the rotated double series must be
summable and the exchange denominator nonzero. No countability assumption is
needed. The formula uses the whole peel trace; its indexed expansion also
requires linearity of the expectation on the deleted-word terms. Finite
configurations supply that automatically.

`Common.LadderLabel.kmsFactor_ne_zetaInt_iff` separates the denominator test
from normalization: `r ≠ ζ` always for fermions (`ζ = −1`), and exactly when
`βΔ ≠ 0` for bosons (`ζ = 1`). For a single mode with `β(ε − μ) < 0`,
the denominator is nonzero but the Bose sum diverges. In `Common.Thermal.Occupation`,
`kmsRatio_mul_exchangeValue_eq_freeThermalPairValue` needs only `r ≠ ζ` for the
rotated field to recover `Common.freeThermalPairValue`, not a gap for every mode.

## Fermionic implementations

For linearly ordered modes put `ξᵢ = εᵢ − μ` and `fᵢ = 1/(exp(βξᵢ) + 1)`.

- **Finite modes.** `grandCanonicalFiniteGibbsExpectation_pair` applies the
  finite trace exchange identity directly. The contraction
  `⟨cⱼ† cᵢ⟩ = δᵢⱼ fᵢ` gives
  [`oneBodyDensityMatrix_finiteGrandCanonicalGibbsDensityOperator`](../../LeanCondensedMatter/SecondQuantization/Fermionic/Thermal/OneBodyExpectation.lean).
  The general trace identity `⟨dΓ(A)⟩ = tr(Aγ)` then gives `∑ᵢ fᵢ Aᵢᵢ`.
  `Fermionic.Thermal.GrandCanonicalEntropy` uses the
  effective energy to obtain the full-Fock sum of binary entropies, not a
  fixed-number entropy.
- **Arbitrary modes.** Under [occupation summability](completed-space-and-infinite-mode.md#thermal-boundary),
  `Fermionic.Thermal.Completed.BlochDeDominicis` derives the first-pair recurrence
  for bounded mode fields via CAR and KMS rotation. The occupation projection
  has mean `fᵢ`. Expanding this bounded projection in the occupation basis gives
  `hasSum_grandCanonicalGibbsProbability_occupation`. The scalar marginal
  `∑_{n ∋ i} p(n) = fᵢ` needs no order on the modes. Its finite specialization
  supplies the mean energy in the entropy calculation and the two band
  occupations in the pointwise massive-Dirac Hall response.
  `CompletedThermalLadder.hasSum_weightedCanonicalGibbsExpectation_eq_sum_pairing`
  proves that the probability-weighted canonical-sector series converges to the
  Wick sum using grand-canonical contractions. It does not assert convergence of
  an interaction expansion or Wick factorization in each sector. For two
  degenerate modes at fixed `N = 1`, each occupation has mean `1/2`, but the
  joint occupation has mean zero. Compare [Schönhammer, §III.C](https://arxiv.org/html/1707.05111#S3.SS3).

### Imaginary time and response

`Fermionic.grandCanonicalFreeGreenFunction` uses finite modes and Gibbs generator
`K = H − μN`, but evolves the fields with `H`. Thus
`G₀ᴴ(Δτ) = exp(−μΔτ) G₀ᴷ(Δτ)`. For `−β < Δτ < 0` the thermal shift gives
`G₀ᴴ(Δτ + β) = −exp(−βμ) G₀ᴴ(Δτ)`. Compare
[Sasagawa and Tanaka, Eqs. (4), (14)–(15), (25)](https://arxiv.org/pdf/1105.1423#page=3)
with `τ = it`. The factors cancel in a neutral bubble, not a single charged line.

**Equal times.** `Common.symmetricTimeOrderedProduct_self_time` takes `(AB + ζBA)/2`.
For two odd fields `ζ = −1`; the Green function includes an overall minus sign,
so `G₀ᴴ,ᵢᵢ(τ,τ) = fᵢ − 1/2`. As the annihilator time increases through the fixed
creator time, the diagonal value jumps from `fᵢ` to `fᵢ − 1`; the right-minus-left
jump is `−δᵢⱼ` (`grandCanonicalFreeGreenFunction_equalTime_jump`).
Two [even bilinears](../../LeanCondensedMatter/SecondQuantization/Fermionic/ImaginaryTime/OperatorInsertion.lean)
use the positive sign. The [mixed Dyson product](../../LeanCondensedMatter/SecondQuantization/Fermionic/ImaginaryTime/MixedTimeOrdering.lean)
instead keeps tied external fields in slot order. With no interaction vertices,
`mixedTimeOrderedVertexComp_zero` gives the stable two-field product, whose Green value
at a same-mode tie is `fᵢ − 1`. Their operator difference (stable minus symmetric)
is half the signed exchange bracket at the tie and zero away from it
(`stableTimeOrderedProduct_eq_symmetric_add`). Thermal boundary shifts relate matching
one-sided values, not the symmetric equal-time value to an endpoint.

The fixed-order covariance of `A(τ) B(0)` has the weight `fᵢ(1 − fⱼ)` for every real `τ`,
including zero ([Schönhammer, Eqs. (24), (32)](https://arxiv.org/pdf/1707.05111#page=3)).
Only the factorization into two time-ordered Green functions needs strict ordering.
At periodic frequency `exp(iνβ) = 1`, for the oriented interval from zero to `β`
(the physical Matsubara interval has `β > 0`),
`integral_connectedCorrelation_bilinearObservableInsertion_eq_response_add_zeroMode`
gives the finite connected bubble as the Lehmann response at `iν` plus
`β C` **only at** `ν = 0`. Here `C = ∑_{εᵢ=εⱼ} Aᵢⱼ Bⱼᵢ fᵢ(1 − fⱼ)`
includes off-diagonal pairs inside degenerate blocks. This is the free-bilinear
specialization of the static term in [Watzenböck et al., Eqs. (30)–(31)](https://arxiv.org/pdf/2112.02903#page=9),
not a retarded boundary limit.

## Bosonic boundary

The [fixed-number bosonic occupation formulas](../../LeanCondensedMatter/SecondQuantization/Bosonic/Thermal/CanonicalOccupation.lean)
remove k particles in a selected mode, relating the weight of nᵢ ≥ k to Zₙ₋ₖ
times the weight of those particles. The finite-mode mean and the Landsberg
partition recurrence follow by summing the tails; the zero-particle sector has
Z₀ = 1. No grand-canonical gap or Wick factorization is assumed. Distinct
occupations need not be independent at fixed N: for a distinguished ground
mode n₀ = N − Nₑₓ, so their variances coincide ([Holthaus et al., (4)–(6)](https://arxiv.org/pdf/cond-mat/9804171#page=4)). The Lean endpoint here is the mean, not the fluctuation law.

`Bosonic.Thermal.GrandCanonicalGibbs` uses linearity on `grandCanonicalGibbsDomain`,
the submodule of summable numerators. Products and integrals need their own
witnesses. The [completed heat trace](completed-space-and-infinite-mode.md#completed-bosonic-free-thermal-representation)
has separate trace-class hypotheses.

`Bosonic.Thermal.LadderProducts` realizes common field labels as ordered
algebraic ladder products. The diagonal coefficient in
`diagonalCoeff_evolve_annihilate_comp_create` vanishes for distinct modes,
even at equal energies, without any Gibbs assumption.

On any mode set, `grandCanonicalGibbsExpectation_eq_sum_pairing_concrete`
factors even lists under [free partition summability](completed-space-and-infinite-mode.md#completed-bosonic-free-thermal-representation).
For nonempty modes, summable one-particle weights force the positive scaled gaps
to attain a positive minimum. Lowering them by half this minimum preserves
summability and absorbs [every fixed power of particle number](../../LeanCondensedMatter/SecondQuantization/Bosonic/Thermal/OccupationMoments.lean).
Thus `orderedProduct_mem_grandCanonicalGibbsDomain` covers
each finite ladder word, not arbitrary unbounded observables.

## Ensemble-parameter dependencies

`Common.NumberConservingVertexLabel.totalEnergyShift_const`
shows that a constant dispersion gives zero total energy shift for a vertex
with `k` creations and `k` annihilations. The [external-field series](linked-cluster-theorem.md#arbitrary-finite-external-insertions-and-source-cumulants)
uses `k = 2`; its external fields retain their chemical-potential factors.
Setting `μ = 0` does not project onto a fixed particle number.

## Open work

- Establish product and integration domains for further bosonic observable families.
- Specify dynamics and hypotheses for KMS statements on number-preserving subalgebras.
- Realize the proved **formal** source cumulants as an [analytic connected functional](linked-cluster-theorem.md#analytic-source-functional).
- Control [interacting domains and thermodynamic limits](completed-space-and-infinite-mode.md#open-work).
