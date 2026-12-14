# Roadmap

<!-- Generated from docs-site/roadmap.json by node scripts/render-roadmap.mjs. -->

Formalization targets and current status. Detailed ownership and open problems live in the per-track
roadmaps; major proved milestones are summarized in [`completed.md`](completed.md).

- `idea` — No stable statement yet
- `stated` — Interface fixed but incomplete
- `proved` — Compiles without sorry

## Tracks

- **A · quantum theory** — states, measurements, entropy, Gibbs theory
- **B · combinatorics** — partitions, cumulants, connected structures
- **C · operator analysis** — compact/spectral/trace/Hilbert–Schmidt tools
- **D · second quantization** — Fock algebra, thermal states, Dyson and diagrams
- **E · transport/disorder** — Kubo–Bastin/Středa, resolvents, disorder, Born/SCBA, models

## Targets

| Target | Track | Status | Details |
|---|---|---|---|
| Atomic orbitals, rotations and cubic crystal fields | A/C/E | `idea` | [atomic orbitals](roadmaps/atomic-orbitals.md) |
| Minimal bounded axiomatic quantum theory | A | `proved` | [quantum-theory foundations](roadmaps/quantum-theory-foundations.md#minimal-bounded-theory) |
| Exact finite-spin spectrum and algebraic Holstein–Primakoff/quadratic-magnon constructions | A/C/D | `proved` — SW1–SW3 | [spin waves](roadmaps/spin-waves.md#implementation-order-and-acceptance-criteria) |
| Free-magnon interactions, macroscopic magnetic response, and dipolar-exchange film modes | A/C/D | `idea` — SW4–SW6 | [spin waves](roadmaps/spin-waves.md#implementation-order-and-acceptance-criteria) |
| Canonical density operators and expectations | A/C | `proved` | [architecture](architecture/quantum-density-theory.md) |
| Canonical purity, bounds, pure-state value, and finite-dimensional trace formula | A/C | `proved` | [quantum-theory foundations](roadmaps/quantum-theory-foundations.md#density-operators-physical-pure-states-expectations-and-purity) |
| Maximal-purity rank-one characterization | A/C | `proved` | [quantum-theory foundations](roadmaps/quantum-theory-foundations.md#density-operators-physical-pure-states-expectations-and-purity) |
| Countable discrete POVMs and Born normalization | A | `proved` | [quantum-theory foundations](roadmaps/quantum-theory-foundations.md#discrete-povms-and-born-probabilities) |
| Von Neumann entropy with finite-dimensional specialization | A/C | `proved` | [quantum-theory foundations](roadmaps/quantum-theory-foundations.md#von-neumann-entropy) |
| Finite free-fermion Gibbs entropy and Fermi–Dirac binary decomposition | A/D | `proved` | [worked example](examples/free-fermion-entropy.md) |
| Bounded Gibbs state, free-energy bound, Gibbs entropy identity, and minimizer uniqueness | A/C | `proved` — in finite dimension | [quantum-theory foundations](roadmaps/quantum-theory-foundations.md#gibbs-states-and-helmholtz-free-energy) |
| Infinite-dimensional pure-point Gibbs density under Boltzmann summability | A/C | `proved` | [quantum-theory foundations](roadmaps/quantum-theory-foundations.md#gibbs-states-and-helmholtz-free-energy) |
| General Gibbs theory for non-pure-point unbounded Hamiltonians | A/C | `idea` | [operator analysis](roadmaps/operator-algebra.md) |
| Partition-lattice refinement and Möbius factorization | B | `proved` | [combinatorics](roadmaps/combinatorics.md#partition-lattice-möbius-theory) |
| Explicit partition-lattice Möbius formula | B | `proved` | [combinatorics](roadmaps/combinatorics.md#partition-lattice-möbius-theory) |
| Moment–cumulant inversion | B | `proved` | [combinatorics](roadmaps/combinatorics.md#moment--cumulant-inversion) |
| Cumulants vanish across independence | B | `proved` | [combinatorics](roadmaps/combinatorics.md#cumulants-and-independence) |
| Formal-log coefficient / finite-set cumulant bridge | B | `proved` | [Math/RingTheory/PowerSeries/Cumulant.lean](../LeanCondensedMatter/Math/RingTheory/PowerSeries/Cumulant.lean) |
| Independent replica-method formal linked-cluster proof | B/C/D | `proved` | [linked-cluster theorem](roadmaps/linked-cluster-theorem.md#replica-method-proof-track) |
| Finite-mode fermionic arbitrary-external signed moments and connected source cumulants (formal Dyson series, 0 ≤ β, arbitrary real μ) | B/D | `proved` | [linked-cluster theorem](roadmaps/linked-cluster-theorem.md#arbitrary-finite-external-insertions-and-source-cumulants) |
| Analytic higher-point generating-functional realization beyond formal Dyson series | B/D | `idea` | [linked-cluster theorem](roadmaps/linked-cluster-theorem.md#open-work) |
| Compact self-adjoint spectral decomposition | C | `proved` | [operator analysis](roadmaps/operator-algebra.md#infinite-sums-and-spectral-analysis) |
| Spectral trace-class theory and trace identities | C | `proved` | [operator analysis](roadmaps/operator-algebra.md#trace-class) |
| Hilbert–Schmidt basic, inner-product, and trace infrastructure | C | `proved` | [operator analysis](roadmaps/operator-algebra.md#hilbert--schmidt-operators) |
| Countable diagonal infinite-dimensional Fredholm determinant | C | `proved` | [Fredholm determinant roadmap](roadmaps/fredholm-determinant.md) |
| General non-self-adjoint trace-class ideal | C | `proved` — Membership closure, left/right norm bounds, and trace cyclicity<br>`idea` — Completeness | [operator analysis](roadmaps/operator-algebra.md#trace-class) |
| General Fredholm determinant | C | `idea` | [Fredholm determinant roadmap](roadmaps/fredholm-determinant.md#requirements-for-a-general-fredholm-determinant) |
| Generic bounded Dyson–Volterra theory | C/D | `proved` | [Math/Analysis/Dyson/](../LeanCondensedMatter/Math/Analysis/Dyson/) |
| Finite-volume Kubo–Bastin and regularized Středa response chain | A/C/E | `proved` | [transport roadmap](roadmaps/transport.md#proved-clean-response-chain) |
| Exact finite-disorder averaged Green invertibility and canonical exact self-energy at nonzero broadening | C/E | `proved` | [transport roadmap](roadmaps/transport.md#proved-disorder-chain) |
| Physical conductivity bridge from response-level Středa data with explicit normalization and limits | E | `stated` | [transport architecture](architecture/transport.md#resolvent-and-response-boundary) |
| Trace-per-unit-volume / thermodynamic-limit transport | C/E | `idea` | [transport roadmap](roadmaps/transport.md#open-targets) |
| Spin Hall response: Rashba model, proper current, disorder vertices, and inverse reciprocity | E | `stated` | [spin Hall roadmap](roadmaps/spin-hall.md) |
| Orbital relaxation: orbital-to-band bridge, perturbative spin-1 benchmark, multipolar disorder crossover, then spin-orbit extension | A/C/E | `proved` — Finite matrix and continuous angular-average identities<br>`proved` — Finite quasistationary decay under a supplied kinetic closure<br>`idea` — Crystal-to-band bridge, microscopic closure derivation, and multipolar crossover | [orbital relaxation roadmap](roadmaps/orbital-relaxation.md) |
| Generic algebraic second-quantization evolution and local-operator layer | D | `proved` | [second-quantization status](roadmaps/second-quantization-status.md) |
| Finite-mode fermionic thermal, Dyson, and partition-function linked-cluster line | D | `proved` | [linked cluster theorem](roadmaps/linked-cluster-theorem.md#formal-log-partition-theorem) |
| Finite-mode fermionic two-point linked-cluster theorem with external legs | D | `proved` | [SecondQuantization/Fermionic/Diagrammatics/ExternalInsertion/ExternalSubsetMoment.lean](../LeanCondensedMatter/SecondQuantization/Fermionic/Diagrammatics/ExternalInsertion/ExternalSubsetMoment.lean) |
| Finite-temperature Bloch–de Dominicis pairing recursion and finite Gibbs instance | A/D | `proved` | [thermal expectation architecture](roadmaps/thermal-expectation-architecture.md) |
| Bosonic algebraic CCR and thermal pairing identities | D | `proved` — under stated summability/admissibility assumptions | [second-quantization status](roadmaps/second-quantization-status.md) |
| Completed free bosonic Fock/domain and Gibbs theory | C/D | `proved` — for the domain-aware free operators and summable Gibbs weights; finite modes with β > 0 and strictly positive energies imply summability | [completed-space boundary](roadmaps/completed-space-and-infinite-mode.md#completed-bosonic-free-thermal-representation) |
| Bosonic finite-order quartic Dyson formal linked-cluster theorem | D | `proved` — for finite mode sets with positive effective mode gaps; not an analytic interacting partition-function theorem | [second quantization](roadmaps/second-quantization.md#bosonic-line) |
| Completed fermionic free Fock/domain and thermal theory | C/D | `proved` — under explicit boundedness, domain, and summability hypotheses | [completed-space boundary](roadmaps/completed-space-and-infinite-mode.md#completed-fermionic-representation) |
| Bosonic interacting analytic Dyson theory, completed interacting-Hamiltonian control, and thermodynamic limits | C/D | `idea` | [completed-space boundary](roadmaps/completed-space-and-infinite-mode.md#open-work) |
| Analytic higher time-ordered correlation functions and source derivatives beyond the finite-mode formal external-insertion theory | D | `idea` | [second quantization](roadmaps/second-quantization.md#research-directions) |
