# Second Quantization roadmap

See [current status](second-quantization-status.md) for proved endpoints and
[architecture](../architecture/second-quantization.md) for module ownership.

## Mathematical scope

`Common.particleNumber` sums occupations over the finite support of each configuration.
This does not require finitely many modes or imply finitely many configurations.
Fermionic configurations are finite subsets; the concrete CAR signs use a linear
order on modes. Bosonic configurations are finitely supported natural multiplicities:
even one mode gives infinitely many configurations, while no modes give only the vacuum.

## Fermionic line

For finite modes, distinguish two [linked-cluster results](linked-cluster-theorem.md):

- **Vacuum.** A finite label family of even, possibly different vertex widths gives the
  scaled coefficients `n! [λⁿ]` of the formal normalized logarithm (`n > 0`, real `β`),
  and its local analytic derivatives at zero coupling for `β ≥ 0`. Even width alone
  implies neither number conservation nor Hermiticity.
- **External fields.** The formal signed subset moments and connected source cumulants use
  **number-conserving quartic vertices**, arbitrary real `μ`, `β ≥ 0`, and subsets of
  `2E` external positions, including odd and empty subsets. Vacuum normalization removes
  vacuum bubbles, not all disconnected diagrams. The normalized two-point quotient uses
  `β ≥ 0`; the direct two-label source cumulant identity holds for any real `β`.

For finite configurations, the [one- and two-insertion trace expansions](linked-cluster-theorem.md#analytic-thermal-insertion-traces)
are entire in the coupling for nonnegative interval lengths. These are **unnormalized**
traces, not an analytic source functional. For strictly decreasing interaction times,
`orderedExternalInsertionTimedEvents_two_eq_cut` gives the stable event order at two
ordered cuts, including ties with an external event.

## Bosonic line

For finite modes with `β(εᵢ − μ) > 0` for every mode, each fixed-order Dyson coefficient
of a finite sum of field vertices has a summable Gibbs numerator. The
[formal connected logarithm](linked-cluster-theorem.md#statistics-independent-moment-boundary)
additionally takes a finite label type with even, label-dependent widths. Neither result
proves convergence in the coupling or constructs an interacting Hamiltonian.

## Research directions

- [Analytic insertions](linked-cluster-theorem.md#analytic-thermal-insertion-traces): turn the
  event order into a signed fermionic trace identity, justify division by the partition
  function, and extend to arbitrary insertion counts and a connected analytic source functional.
- [Two-point chains](linked-cluster-theorem.md#arbitrary-finite-external-insertions-and-source-cumulants):
  factor through bridge components and amputate the external propagators to identify the self-energy.
- [Completed Fock theory](completed-space-and-infinite-mode.md#open-work): control interacting
  domains and Dyson convergence, then address thermodynamic limits with uniform estimates.
