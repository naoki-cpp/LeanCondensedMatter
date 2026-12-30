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
`n! [λⁿ] log Z` for normalized `Z`, `n ≥ 0` and real `β`. The same sum gives
[log-partition derivatives at zero coupling](linked-cluster-theorem.md#analytic-log-partition-theorem)
for `β ≥ 0`. Even width implies neither number conservation nor Hermiticity.

The [finite-mode formal source theorem](linked-cluster-theorem.md#arbitrary-finite-external-insertions-and-source-cumulants)
uses number-conserving vertices of any fixed even width `2r` and real `μ`.
Signed moments and cumulants cover all subsets of `2E` fields.
Their comparison requires `β ≥ 0` only for even subsets with at least four fields.
The operator normalization identity requires a nonempty even subset and `β ≥ 0`,
including for the two-point quotient.

### Finite fermionic one-body density

The Pauli bounds hold for every finite Fock density operator. In a diagonal
ensemble the positive [Lehmann weights](../../LeanCondensedMatter/SecondQuantization/Fermionic/Thermal/SpectralWeight.lean)
sum to the identity. Gibbs weights give the full one-body density by Fermi
weighting the transitions, even for interacting Hamiltonians. These are discrete
matrix versions of [Tafuri et al., Eqs. (6.270), (6.272)](https://arxiv.org/pdf/2507.09229#page=213).
A continuous spectral measure and the thermodynamic limit remain outside this result.

### Quadratic Fock response

For finite modes, the [two-time commutator](../../LeanCondensedMatter/SecondQuantization/Fermionic/Transport/QuadraticResponse.lean)
of one-body observables under `dΓ(h)` depends only on the time lag if the
[one-body density matrix](../../LeanCondensedMatter/SecondQuantization/Fermionic/Algebra/OneBodyDensity.lean)
is diagonal in the energy basis. By `oneBodyDensityMatrix_eq_diagonal_iff`,
this is equivalent to `⟨dΓ(A)⟩ = ∑ᵢ nᵢ Aᵢᵢ` for every `A`. The Lie property of
`dΓ` gives weights `(i/ℏ)(nᵢ−nⱼ) Aᵢⱼ Bⱼᵢ` at gaps `εᵢ−εⱼ` without full-state
stationarity or Wick factorization. At positive switching rate, add the
occupation-weighted mean of the supplied contact.

For the [grand-canonical state](../../LeanCondensedMatter/SecondQuantization/Fermionic/Thermal/OneBodyExpectation.lean)
of `dΓ(h) − μN`, the `nᵢ` are Fermi occupations, not normalized one-particle
probabilities. Fixed-number occupations need not be Fermi functions
([Schönhammer, Eqs. (5)–(8), (12)–(15)](https://arxiv.org/pdf/1707.05111#page=2)).
Compare [Panhans and Ortmann, Eqs. (1)–(3)](https://arxiv.org/pdf/2104.08608#page=1)
for the source sign and [Calderín et al., Eqs. (1)–(3)](https://arxiv.org/pdf/1707.08437#page=4)
for the occupation difference. Neither the physical current and contact
nor a static Kubo–Bastin identification or disorder limit follows.

## Bosonic line

For arbitrary modes with a convergent free grand partition sum, [fixed-order Gibbs summability](../../LeanCondensedMatter/SecondQuantization/Bosonic/Perturbation/InteractionExpansion.lean)
allows finite label support, arbitrary widths and any imaginary-time endpoint `τ ∈ ℝ`. The [connected logarithm](../../LeanCondensedMatter/SecondQuantization/Bosonic/Diagrammatics/LinkedCluster.lean)
uses a finite label type, arbitrary widths and `τ = β`. For the normalized formal
series `Z`, the connected sum equals `n! [λⁿ] log Z` even at order zero.
[Dyson evolution](../../LeanCondensedMatter/SecondQuantization/Bosonic/Perturbation/DysonGibbsSeries.lean)
uses `H₀` while the Gibbs weight uses `H₀ − μN`. The interaction need not
conserve particle number. No interacting partition function or
[convergence in the coupling](completed-space-and-infinite-mode.md#interacting-fock-domains-and-convergence)
follows from the formal logarithm.

## Research directions

- [Analytic insertions](linked-cluster-theorem.md#analytic-thermal-insertion-traces): extend the finite neutral bilinear
  calculation to charged fields, keeping the chemical-potential factors and
  [equal-time convention](thermal-expectation-architecture.md#imaginary-time-and-response).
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
