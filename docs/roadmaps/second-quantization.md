# Second Quantization roadmap

Second quantization is the many-body, thermal, perturbative, and diagrammatic layer under
`LeanCondensedMatter/SecondQuantization/`.

See also:

- [`second-quantization-status.md`](second-quantization-status.md) for current ownership and proved endpoints;
- [`linked-cluster-theorem.md`](linked-cluster-theorem.md) for connected-diagram results;
- [`completed-space-and-infinite-mode.md`](completed-space-and-infinite-mode.md) for completed-space boundaries.

## Mathematical scope

The algebraic foundations use finite-support occupation states over arbitrary mode types.
A finite-mode assumption is introduced where a theorem enumerates configurations or performs
finite-dimensional trace/operator integration or finite diagram sums. The shared total-number
grade is owned by `Common.OccupationBasis`, with statistics-specific realizations.

Canonical layer direction and import rules are documented in the
[architecture](../architecture/second-quantization.md); proved status is summarized in
[current status](second-quantization-status.md).

## Fermionic line

Fermionic CAR/Fock and free Gibbs/KMS machinery supports the finite-temperature
Bloch–de Dominicis theorem. The finite-mode diagrammatic line proves formal and analytic
log-partition linked-cluster identities for finite label families of even-leg vertices
(formal at arbitrary real `β`, analytic at `0 ≤ β`), the normalized two-point series identity, and
arbitrary-external vacuum-normalized signed moments and connected source cumulants as
formal Dyson series (`0 ≤ β`, arbitrary real `μ`). The direct two-external cumulant theorem
requires no sign restriction on `β`. Finite-configuration unnormalized one- and two-insertion
thermal traces already have entire coupling expansions and Taylor coefficients. Their identification
with mixed external-insertion coefficients, normalization, and the connected analytic source
functional remain separate tasks; see the [analytic insertion boundary](linked-cluster-theorem.md#analytic-thermal-insertion-traces).

The theorem statements and exact hypotheses belong to the
[linked-cluster roadmap](linked-cluster-theorem.md). Completed free-fermion fields,
explicit diagonal operator domains, and the summability-controlled Gibbs/KMS theory
are covered by the [completed-space boundary](completed-space-and-infinite-mode.md).

## Diagrammatics assumptions

Connected formal power-series identities require normalized moments and
component factorization. Concrete fermionic amplitudes supply the statistics-dependent
sign and pairing data; the generic connected-decomposition machinery does not
imply a source-functional higher-point identity. See the
[linked-cluster boundary](linked-cluster-theorem.md#statistics-independent-moment-boundary).

## Completed fermionic line

Bounded completed creation/annihilation fields, CAR, domain-aware diagonal generators,
and summable free Gibbs/KMS results are proved. Interacting completed-space Dyson
theory and thermodynamic limits remain open; see the
[completed-space boundary](completed-space-and-infinite-mode.md).

## Bosonic line

A finite **nonempty** bosonic mode type still has infinitely many occupation configurations; the
empty-mode space has only the vacuum configuration.
Algebraic CCR and convergence-aware free thermal states therefore retain explicit
summability assumptions. The completed representation has self-adjoint free number
and Hamiltonian operators, closed mutually adjoint ladder operators on their
weighted domains, and finite quartic interactions on a dense common domain.

For finite modes under the explicit condition `0 < β * (ε i - μ)` for every mode,
every fixed-order Dyson coefficient of a finite field-interaction family is Gibbs-summable.
For label-dependent even vertex widths, its **formal** logarithm has a connected-diagram
expansion (including quartic interactions as a specialization). This does not establish an analytic interacting partition function.
Remaining tasks include explicit mixed-mode/quartic weighted-domain formulas,
interacting-Hamiltonian control, and all-order Dyson convergence. See the
[completed-space boundary](completed-space-and-infinite-mode.md#completed-bosonic-free-thermal-representation)
and [linked-cluster roadmap](linked-cluster-theorem.md#statistics-independent-moment-boundary).

## Research directions

- [analytic thermal insertion and source-functional bridges](linked-cluster-theorem.md#analytic-thermal-insertion-traces),
  including normalized correlations and arbitrary insertion counts;
- [two-point chain and self-energy identification](linked-cluster-theorem.md#arbitrary-finite-external-insertions-and-source-cumulants);
- bosonic interacting Dyson convergence and analytic linked-cluster theory;
- explicit bosonic mixed-mode/quartic weighted domains and interacting-Hamiltonian control;
- interacting completed-space fermionic perturbation theory;
- infinite-mode and thermodynamic limits under explicit topological and uniform-estimate hypotheses;
- low-order examples only where they clarify the general theorem rather than create wrapper APIs.
