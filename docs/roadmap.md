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
| Discrete and general measurable POVMs, Born measures and bounded spectral PVMs | A | `proved` — Countable singleton normalization and PMF; general measurable Born measure; bounded spectral PVM<br>`idea` — Measurement instruments, state updates and unbounded spectral resolutions | [quantum-theory foundations](roadmaps/quantum-theory-foundations.md#discrete-povms-and-born-probabilities) |
| Von Neumann entropy with finite-dimensional specialization | A/C | `proved` | [quantum-theory foundations](roadmaps/quantum-theory-foundations.md#von-neumann-entropy) |
| Finite free-fermion Gibbs entropy and Fermi–Dirac binary decomposition | A/D | `proved` | [worked example](examples/free-fermion-entropy.md) |
| Bounded Gibbs state, free-energy bound, Gibbs entropy identity, and minimizer uniqueness | A/C | `proved` — in finite dimension | [quantum-theory foundations](roadmaps/quantum-theory-foundations.md#gibbs-states-and-helmholtz-free-energy) |
| Infinite-dimensional pure-point Gibbs density under Boltzmann summability | A/C | `proved` | [quantum-theory foundations](roadmaps/quantum-theory-foundations.md#gibbs-states-and-helmholtz-free-energy) |
| Domain-aware heat operators and Gibbs theory for general unbounded Hamiltonians | A/C | `idea` — Construct the heat operator and establish trace-class normalization under explicit hypotheses; do not assume a normal Gibbs state for continuous spectrum | [operator analysis](roadmaps/operator-algebra.md) |
| Partition-lattice refinement and Möbius factorization | B | `proved` | [combinatorics](roadmaps/combinatorics.md#partition-lattice-möbius-theory) |
| Explicit partition-lattice Möbius formula | B | `proved` | [combinatorics](roadmaps/combinatorics.md#partition-lattice-möbius-theory) |
| Moment–cumulant inversion | B | `proved` | [combinatorics](roadmaps/combinatorics.md#moment--cumulant-inversion) |
| Cumulants vanish across independence | B | `proved` | [combinatorics](roadmaps/combinatorics.md#cumulants-and-independence) |
| Formal-log coefficient / finite-set cumulant bridge | B | `proved` | [Math/RingTheory/PowerSeries/Cumulant.lean](../LeanCondensedMatter/Math/RingTheory/PowerSeries/Cumulant.lean) |
| Independent replica-method formal linked-cluster proof | B/C/D | `proved` | [linked-cluster theorem](roadmaps/linked-cluster-theorem.md#replica-method-proof-track) |
| Finite-mode fermionic quartic Dyson moments and connected source cumulants with arbitrary external insertions | B/D | `proved` — Formal series for even external field families including odd and empty subsets; physical-H grand-canonical form at 0 ≤ β and arbitrary real μ | [linked-cluster theorem](roadmaps/linked-cluster-theorem.md#arbitrary-finite-external-insertions-and-source-cumulants) |
| Connected analytic fermionic source generating functional | B/D | `idea` — After normalized analytic moment identification (R044), construct the signed source functional and identify its connected coefficients with source cumulants | [linked-cluster theorem](roadmaps/linked-cluster-theorem.md#open-work) |
| Compact self-adjoint spectral decomposition | C | `proved` | [operator analysis](roadmaps/operator-algebra.md#infinite-sums-and-spectral-analysis) |
| Spectral trace-class theory and trace identities | C | `proved` | [operator analysis](roadmaps/operator-algebra.md#trace-class) |
| Hilbert–Schmidt basic, inner-product, and trace infrastructure | C | `proved` | [operator analysis](roadmaps/operator-algebra.md#hilbert--schmidt-operators) |
| Countable diagonal infinite-dimensional Fredholm determinant | C | `proved` | [Fredholm determinant roadmap](roadmaps/fredholm-determinant.md) |
| General non-self-adjoint trace-class ideal | C | `proved` — Membership closure, left/right norm bounds, and trace cyclicity<br>`idea` — Completeness | [operator analysis](roadmaps/operator-algebra.md#trace-class) |
| General Fredholm determinant | C | `idea` | [Fredholm determinant roadmap](roadmaps/fredholm-determinant.md#requirements-for-a-general-fredholm-determinant) |
| Generic bounded Dyson–Volterra theory | C/D | `proved` | [Math/Analysis/Dyson/](../LeanCondensedMatter/Math/Analysis/Dyson/) |
| Finite-volume Kubo–Bastin and regularized Středa response chain | A/C/E | `proved` | [transport roadmap](roadmaps/transport.md#proved-clean-response-chain) |
| Exact finite-disorder averaged Green invertibility and canonical exact self-energy at nonzero broadening | C/E | `proved` | [transport roadmap](roadmaps/transport.md#proved-disorder-chain) |
| Physical conductivity bridge from response-level Středa data with explicit normalization and limits | E | `proved` — Finite-volume causal conductivity normalization and representation-level Středa prefactors<br>`idea` — Identify the regularized traced response with physical conductivity under justified spectral, normalization and limit hypotheses | [transport architecture](architecture/transport.md#resolvent-and-response-boundary) |
| Trace-per-unit-volume / thermodynamic-limit transport | C/E | `idea` | [transport roadmap](roadmaps/transport.md#open-targets) |
| Spin Hall response: Rashba model, proper current, disorder vertices, and inverse reciprocity | E | `proved` — Finite Rashba momentum-grid response; real-space spin-displacement current, contact and fixed-positive-rate Lehmann conductivity<br>`idea` — Exact nonzero model benchmark, local torque-divergence identification, microscopic disorder cancellation, model-specific inverse reciprocity and bulk/device limits | [spin Hall roadmap](roadmaps/spin-hall.md) |
| Orbital relaxation: orbital-to-band bridge, perturbative spin-1 benchmark, multipolar disorder crossover, then spin-orbit extension | A/C/E | `proved` — Finite matrix and continuous angular-average identities<br>`proved` — Finite quasistationary decay under a supplied kinetic closure<br>`idea` — Crystal-to-band bridge, microscopic closure derivation, and multipolar crossover | [orbital relaxation roadmap](roadmaps/orbital-relaxation.md) |
| Generic algebraic second-quantization evolution and local-operator layer | D | `proved` | [second-quantization status](roadmaps/second-quantization-status.md) |
| Finite-mode fermionic even-leg Dyson partition-function linked-cluster theorem | D | `proved` — Formal normalized log at arbitrary real β; analytic local normalized log at 0 ≤ β for finite label families with label-dependent even widths | [linked cluster theorem](roadmaps/linked-cluster-theorem.md#formal-log-partition-theorem) |
| Finite-mode fermionic two-point connected expansion and Dyson self-energy | D | `proved` — Vacuum-normalized connected two-point formal series; unamputated 1PI diagram selection (retaining external propagators) is defined<br>`idea` — Bridge-component chain factorization, amputation and identification with the Dyson self-energy | [two-point and 1PI boundary](roadmaps/linked-cluster-theorem.md#arbitrary-finite-external-insertions-and-source-cumulants) |
| Finite-temperature Bloch–de Dominicis pairing recursion and finite Gibbs instance | A/D | `proved` | [thermal expectation architecture](roadmaps/thermal-expectation-architecture.md) |
| Bosonic algebraic CCR and thermal pairing identities | D | `proved` — under stated summability/admissibility assumptions | [second-quantization status](roadmaps/second-quantization-status.md) |
| Completed free bosonic Fock/domain and Gibbs theory | C/D | `proved` — Domain-aware free operators; occupation Gibbs summability iff positive β(εᵢ − μ) and summable one-particle weights; physical free heat-operator trace for β > 0 at μ = 0 | [completed-space boundary](roadmaps/completed-space-and-infinite-mode.md#completed-bosonic-free-thermal-representation) |
| Bosonic finite-order even-leg Dyson formal linked-cluster theorem | D | `proved` — Finite modes and label-dependent even widths with β(εᵢ − μ) > 0 for every mode; not an analytic interacting partition function | [second quantization](roadmaps/second-quantization.md#bosonic-line) |
| Completed fermionic free Fock/domain and thermal theory | C/D | `proved` — under explicit boundedness, domain, and summability hypotheses | [completed-space boundary](roadmaps/completed-space-and-infinite-mode.md#completed-fermionic-representation) |
| Interacting completed Fock theory and bosonic analytic Dyson convergence | C/D | `proved` — Finite bosonic quartic ladder compositions on a dense common domain, with algebraic-core agreement<br>`idea` — Control of interacting Hamiltonians and product domains, completed interacting Dyson evolution, analytic bosonic Gibbs expansion under stability and convergence hypotheses, and controlled infinite-mode or thermodynamic limits | [completed-space boundary](roadmaps/completed-space-and-infinite-mode.md#open-work) |
| Analytic thermal insertion traces and normalized time-ordered correlations | D | `proved` — Finite configuration type; entire unnormalized one- and two-insertion trace expansions for nonnegative intervals; ordered one- and two-cut sector factorization<br>`idea` — Identify globally time-ordered external-insertion coefficients with interval convolutions, normalize by the nonzero partition function near zero coupling, and extend to arbitrary insertion counts | [analytic insertion boundary](roadmaps/linked-cluster-theorem.md#analytic-thermal-insertion-traces) |
| Crystal symmetry, full translation lattices and crystallographic restriction | A/C | `proved` — Space-symmetry quotient by translations, faithful lattice representation and finite point group for full periodic configurations in finite dimension; planar element orders; Gram characterization and Gauss reduction<br>`idea` — Complete planar and three-dimensional Bravais/space-group classification | [crystal architecture](adr/0017-crystal-from-atomic-configurations.md) |
| Reciprocal lattices and orbital Bloch decomposition | A/C/E | `proved` — Reciprocal membership and phase periodicity, full-lattice double reciprocity, finite-support Fourier intertwining and embedded entry shift<br>`idea` — Unitary completed Fourier/direct-integral decomposition, Brillouin-cell geometry and embedded-matrix covariance | [orbital-to-band bridge](roadmaps/orbital-relaxation.md#missing-orbital-to-band-bridge) |
| Dissipative SCBA and retarded-advanced impurity ladder | C/E | `proved` — Unique dissipative SCBA for positive width and ‖C₂‖η⁻² < 1; centered fixed-regulator error; conditional invertible ladder and clean contraction bound<br>`idea` — Beyond-contraction SCBA, general dressed ladder convergence and controlled continuum/disorder matching | [impurity vertex correction](roadmaps/impurity-vertex-correction.md) |
| Conserving charge vertex and diffuson/DC bridge | C/E | `proved` — Conditional bounded Ward identity for supplied SCBA solutions and invertible ladder; homogeneous insertion divergence with positive jump lower bound<br>`idea` — Microscopic limiting family, finite-momentum diffusion pole, transport lifetime and full vertex-corrected conductivity | [conservation bridge](roadmaps/impurity-vertex-correction.md#conservation-bridge) |
| Scattering from finite-time transitions to the golden rule | A/C/E | `proved` — Bounded Dyson transition-weight weak-coupling coefficient, static sinc² kernel and scalar pole-width lifetime convention<br>`idea` — Unit-mass spectral kernel, continuum long-time rate and on-shell self-energy bridge | [scattering theory](roadmaps/scattering-theory.md) |
| Continuum exchange-driven spin pumping and interface transport | A/D/E | `proved` — Algebraic exchange and localized spin transport, bounded step potential and nonreal interface resolvent equation; separate regularized RA reduction and fixed-width thermal localization<br>`idea` — Completed interacting dynamics, interface kernel and matching, transverse integration, microscopic metallic RA reduction and physical pumped current | [spin-pumping architecture](architecture/linear-response.md) |
| Periodic Bloch projector geometry and topological transport | A/C/E | `proved` — Berry curvature periodicity for supplied smooth periodic orthogonal projectors and local rank-one curvature identity with supplied derivatives<br>`idea` — Construct occupied projector from gapped Hamiltonian; Chern integrality and transport identification | [model checkpoints](roadmaps/transport.md#proved-model-specific-checkpoints) |
