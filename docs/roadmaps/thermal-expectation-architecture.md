# Thermal expectation and Bloch–de Dominicis architecture

## Bounded observables and Gibbs states

`QuantumTheory.DensityOperator.expectation` acts on bounded operators. It assumes
neither fixed particle number nor a chemical potential. For nonempty configurations,
`Common.gibbsExpectation` uses the pure-point density from `QuantumTheory.Gibbs.Eigenbasis`
and requires summable Boltzmann weights. Its diagonal series specializes to the
finite probability sum; it does not evaluate an arbitrary unbounded observable.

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

For a summable grand-canonical state, grouping occupations by particle number gives

```text
z = exp(βμ),    Ξ = ∑ₙ zⁿ Zₙ,    pₙ = zⁿ Zₙ / Ξ,    ∑ₙ pₙ = 1.
```

`Common.Thermal.GrandCanonicalSectorDecomposition` proves canonical summability
on every sector. Conditioning on a **nonempty** sector gives its canonical law;
an empty sector has weight zero and needs no normalized state. See
[Princeton PHY 511, Lecture 10, Eqs. (2), (9)–(12)](https://bernevig.lab.princeton.edu/teaching/phy511-week05.pdf#page=15).

`Common.Thermal.CanonicalGrandCanonicalCompatibility` proves
`Pₙ ρ Pₙ = pₙ ρₙ` on nonempty sectors, where `ρₙ` is the canonical density extended
by zero to full Fock space. The compression has trace `pₙ`, not necessarily one.
The operator series `ρ = ∑ₙ pₙ ρₙ` converges in operator norm. The weighted
expectation identity for bounded observables uses an absolutely summable
diagonal series, **not** trace continuity in operator norm. No trace-norm
convergence is asserted here.

The sector-moment identity takes an integrability hypothesis. The
[free-fermion number estimate](completed-space-and-infinite-mode.md#thermal-boundary)
supplies it for the first moment. Neither a mean number nor number conservation
specifies a sharp sector or implies equilibration within sectors.

## Generic pairing recursion

`ExpectationPairingRecursion.bloch_de_dominicis` expands admissible lists of
`2n` operators into weighted pairings. The inputs are an ordered expectation,
pair values, normalization on the empty list, admissibility after deleting a pair,
and a first-pair recurrence. The induction assumes no basis, ensemble or
finite-dimensional representation. It does **not** prove that every Gibbs
state, or each sector of a free grand-canonical mixture, obeys Wick's theorem.

In `Common.Thermal.BlochDeDominicis.GibbsExpectation.Recursion`,
`finiteGibbsExpectation_prod_eq_sum_pairing` permits arbitrary energies on
finite nonempty configurations **provided** the operators transform by scalar
Gibbs rotation factors, have scalar exchange brackets at distinct positions,
and have nonzero exchange denominators. Finiteness ensures summability,
not the rotation or exchange conditions.

## Scalar exchange expansion

`ScalarExchange.peelSum` deletes one position while preserving the remaining
order. `indexedPeel_sum_eq_firstPair` converts the weighted exchange terms to
contractions at the actual tail positions. The concrete representation must
supply exchange, rotation and convergence; see [Gaudin (1960), Eqs. (2)–(3)](https://doi.org/10.1016/0029-5582%2860%2990285-6).

For a field with real energy shift `Δ` and rotation factor `r = exp(−βΔ)`, the
scalar multiplier is `r/(r − ζ) = 1/(1 − ζ exp(βΔ))`. In
`Common.normalizedTsumTrace_comp_eq_div_of_qCommutator` the rotated double
series must be summable and both the partition trace and the exchange
denominator nonzero. No countability assumption on the configurations is needed.

`Common.FieldLabel.kmsFactor_ne_zetaInt_iff` separates the denominator test
from normalization: `r ≠ ζ` always for fermions (`ζ = −1`), and exactly when
`βΔ ≠ 0` for bosons (`ζ = 1`). For a single mode with `β(ε − μ) < 0`,
the denominator is nonzero but the Bose sum diverges. The shared pair kernel is
`Common.freeThermalPairValue` in `Common.Thermal.Occupation`.

## Fermionic implementations

For linearly ordered modes, distinguish the following free grand-canonical results
with `ξᵢ = εᵢ − μ` and `fᵢ = 1/(exp(βξᵢ) + 1)`.

- **Finite modes.** `grandCanonicalFiniteGibbsExpectation_pair` applies the
  finite trace exchange identity directly. The contraction
  `⟨cⱼ† cᵢ⟩ = δᵢⱼ fᵢ` gives
  `finiteGrandCanonicalGibbsDensityOperator_expectation_finiteSecondQuantization`
  by expansion into mode bilinears. `Fermionic.Thermal.FreeEntropy` uses the
  effective energy to obtain the full-Fock sum of binary entropies, not a
  fixed-number entropy.
- **Arbitrary modes.** Under [occupation summability](completed-space-and-infinite-mode.md#thermal-boundary),
  `Fermionic.Thermal.Completed.BlochDeDominicis` derives the first-pair recurrence
  for bounded mode fields via CAR and KMS rotation. The occupation projection
  has mean `fᵢ`. The sector-mixture pairing formula applies to the weighted
  expectation, not to every canonical term separately.

### Imaginary time and response

`Fermionic.grandCanonicalFreeGreenFunction` uses finite modes and Gibbs generator
`K = H − μN`, but evolves the fields with `H`. Thus
`G₀ᴴ(Δτ) = exp(−μΔτ) G₀ᴷ(Δτ)`. For `−β < Δτ < 0` the thermal shift gives
`G₀ᴴ(Δτ + β) = −exp(−βμ) G₀ᴴ(Δτ)`. Compare
[Sasagawa and Tanaka, Eqs. (4), (14)–(15), (25)](https://arxiv.org/pdf/1105.1423#page=3)
with `τ = it`. The factors cancel in a neutral bubble, not a single charged line.

For `β > 0` and `exp(iνβ) = 1`,
`integral_connectedCorrelation_bilinearObservableInsertion_eq_response_add_zeroMode`
gives the finite connected bubble as the Lehmann response at `iν` plus
`β C` **only at** `ν = 0`. Here `C = ∑_{εᵢ=εⱼ} Aᵢⱼ Bⱼᵢ fᵢ(1 − fⱼ)`
includes off-diagonal pairs inside degenerate blocks. This is the free-bilinear
specialization of the static term in [Watzenböck et al., Eqs. (30)–(31)](https://arxiv.org/pdf/2112.02903#page=9),
not a retarded boundary limit.

## Bosonic boundary

A single mode already admits arbitrarily many particles. Only the empty mode
set has just the vacuum. `Bosonic.Thermal.ConvergenceAwareGibbs` defines the
algebraic trace ratio on endomorphisms; linearity is used on the submodule
`grandCanonicalGibbsDomain` of summable numerators. Products and integrals
need their own witnesses. The [completed heat trace](completed-space-and-infinite-mode.md#completed-bosonic-free-thermal-representation)
has separate trace-class hypotheses.

`Bosonic.Thermal.FreeThermalField` realizes common field labels as ordered
algebraic ladder products. The diagonal coefficient in
`diagonalCoeff_evolve_annihilate_comp_create` vanishes for distinct modes,
even at equal energies, without any Gibbs assumption.

`grandCanonicalGibbsExpectation_eq_sum_pairing_concrete` takes **all three**
of the following for arbitrary mode types and an even number of ordered positions:

1. `β(εᵢ − μ) > 0` for every mode;
2. a summable Gibbs numerator for every finite ordered field product;
3. a nonzero algebraic partition trace.

For **finite** modes, the first condition gives the other two via
`FreeThermalField.orderedProduct_mem_grandCanonicalGibbsDomain` and
`grandCanonicalAlgebraicPartition_ne_zero`. For infinite modes a positive
scaled gap at each mode does not even guarantee a finite partition sum.

## Ensemble-parameter dependencies

Algebraic Dyson coefficients and cumulant inversion take no ensemble. The
[physical external-field series](linked-cluster-theorem.md#arbitrary-finite-external-insertions-and-source-cumulants)
uses the shift to `ξ` because its quartic interaction conserves number; the
external fields retain their chemical-potential factors. This argument does
not follow from even vertex width alone. Setting `μ = 0` does not project onto
a fixed particle number.

## Open work

- Establish product and integration domains for further bosonic observable families.
- Specify dynamics and hypotheses for KMS statements on number-preserving subalgebras.
- Realize the proved **formal** source cumulants as an [analytic connected functional](linked-cluster-theorem.md#open-work).
- Control [interacting domains and thermodynamic limits](completed-space-and-infinite-mode.md#open-work).
