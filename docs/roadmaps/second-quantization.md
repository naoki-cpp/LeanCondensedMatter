# Second Quantization roadmap

See [current status](second-quantization-status.md) and [module ownership](../architecture/second-quantization.md).

## Mathematical scope

[Diagonal evolution](second-quantization-status.md#algebraic-imaginary-time-evolution)
acts on finite-support vectors, without requiring a bounded operator on the completion.

Fermionic configurations are finite subsets; concrete CAR signs use a linear order.
`Bosonic.comm_annihilate_create` holds on finite-support states for arbitrary modes.
Bosonic occupations are finitely supported. One mode gives infinitely many
configurations; the empty mode set gives only the vacuum.

## Fermionic line

For finite modes, the [vacuum theorem](linked-cluster-theorem.md#formal-log-partition-theorem)
allows a finite family of even-width vertices. The connected sum equals
`n! [λⁿ] log Z` for normalized `Z`, `n > 0` and real `β`. The same sum gives
[log-partition derivatives at zero coupling](linked-cluster-theorem.md#analytic-log-partition-theorem)
for `β ≥ 0`. Even width implies neither number conservation nor Hermiticity.

The [finite-mode formal source theorem](linked-cluster-theorem.md#arbitrary-finite-external-insertions-and-source-cumulants)
uses number-conserving **quartic** vertices, real `μ` and `β ≥ 0`. Signed moments
and cumulants cover all subsets of `2E` fields; the operator normalization identity
requires a nonempty even subset. The direct two-label cumulant comparison
holds for any real `β`, unlike the theorem for the partition-normalized quotient.

### Quadratic Gibbs response

For a finite energy-mode basis the [quadratic Fock reduction](../../LeanCondensedMatter/SecondQuantization/Fermionic/Transport/QuadraticGibbsResponse.lean)
evolves with `dΓ(h)` and uses the normalized full-Fock Gibbs weights of
`dΓ(h) − μN`. The ordered commutator has weights
`(i/ℏ)(fᵢ−fⱼ) Aᵢⱼ Bⱼᵢ` at gaps `εᵢ−εⱼ`, where the Fermi occupations
`fᵢ` need not sum to one. This uses the Lie property of `dΓ`, not a
product identity or a four-field factorization.

The fixed-positive-rate response is the [finite Lehmann table](../../LeanCondensedMatter/QuantumTheory/LinearResponse/Lehmann/FiniteTable.lean)
plus the Fermi-weighted diagonal mean of the supplied contact. Compare
[Panhans and Ortmann, Eqs. (1)–(3)](https://arxiv.org/pdf/2104.08608#page=2)
for the source sign, and [Calderín et al., Eq. (1)](https://arxiv.org/pdf/1707.08437#page=4)
for the occupation difference, not the electric-field normalization or Drude limit.
A one-body realization of the physical currents and contact, a canonical
static Kubo–Bastin identification, and any continuum disorder limit require
separate arguments.

## Bosonic line

For arbitrary modes with a convergent free grand partition sum, [fixed-order Gibbs summability](../../LeanCondensedMatter/SecondQuantization/Bosonic/Diagrammatics/DysonDiagramExpansion/Pairing.lean)
allows finite label support, arbitrary widths and any imaginary-time endpoint `τ ∈ ℝ`. The [connected logarithm](../../LeanCondensedMatter/SecondQuantization/Bosonic/Diagrammatics/LinkedCluster.lean)
uses a finite label type, even widths and `τ = β`. For the normalized formal
series `Z`, the connected sum equals `n! [λⁿ] log Z` even at order zero.
[Dyson evolution](../../LeanCondensedMatter/SecondQuantization/Bosonic/Perturbation/DysonGibbsSeries.lean)
uses `H₀` while the Gibbs weight uses `H₀ − μN`. Even width alone does not
give number conservation. No interacting partition function or
[convergence in the coupling](completed-space-and-infinite-mode.md#interacting-fock-domains-and-convergence)
follows from the formal logarithm.

## Research directions

- [Analytic insertions](linked-cluster-theorem.md#analytic-thermal-insertion-traces): match signed products
  to finite traces with the correct [equal-time convention](thermal-expectation-architecture.md#imaginary-time-and-response)
  before normalization and the analytic source construction.
- [Two-point chains](linked-cluster-theorem.md#two-point-series-and-self-energy):
  factor through bridge components and amputate external lines to identify the self-energy.
- [Completed Fock theory](completed-space-and-infinite-mode.md#open-work): control interacting
  domains and Dyson convergence; thermodynamic limits need separate estimates.

## Fermionic coherent-state path integral

An independent, longer-term goal is to derive a finite imaginary-time integral
from Fock-space traces. Grassmann coordinates are not CAR operators.

1. Fix an order of the variables and define Berezin integration by extracting
   the top coefficient. Prove the Gaussian determinant identity and recover
   `Ξ = det(I + exp(−β(h − μI)))` for a finite free system with one-body
   Hamiltonian `h`. Check the sign and normalization on one mode.
2. Derive the coherent-state resolution of the identity and distinguish the
   ordinary trace from the supertrace. For an even `K = H − μN` on finitely many
   modes and integer `M > 0`, represent `Tr[(exp(−βK/M))^M]` by exact kernels.
   Derive the antiperiodic boundary condition from the ordinary trace.
3. If a short-time approximation replaces the exact kernel, bound the error
   and prove convergence of the partition function and ordered correlations
   as `M → ∞`. This does not require an infinite-dimensional Grassmann measure.
