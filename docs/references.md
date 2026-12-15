# References

Annotated reference list. One entry per source: full citation, what it is used for in this project, and any caveats about relying on it.

## Papers and books

### Centrosymmetric orbital and spin relaxation

- **Jeonghun Sohn, Jongjun M. Lee, and Hyun-Woo Lee.** “Dyakonov-Perel-like Orbital and Spin
  Relaxations in Centrosymmetric Systems.” *Physical Review Letters* **132**, 246301 (2024).
  DOI: [10.1103/PhysRevLett.132.246301](https://doi.org/10.1103/PhysRevLett.132.246301).
  - **Project use:** Motivation and model provenance for the proposed finite spin-1 orbital
    relaxation benchmark and later spin-orbit extension. The supplemental material, Sec. I,
    supplies the kinetic-theory calculation and matrix conventions.
  - **Caveat:** The kinetic closure and Fermi-surface replacement are approximations. The
    printed integral ratio for `γ` in supplemental Eqs. (18), (36), and (55) is inverse to
    the ratio obtained from the stated definitions of `τₘ` and `τ*`; the roadmap fixes
    the convention algebraically before any Lean statement.

- **Aurélien Manchon, Xiaobai Ning, Chi Sun, Tetsuya Sato, Takeo Kato, and Tatiana G.
  Rappoport.** “Multipolar orbital relaxation of the t2g states.”
  [arXiv:2512.06355v1](https://arxiv.org/abs/2512.06355) (2025).
  - **Project use:** Second orbital-relaxation benchmark: radial/tangential spectral projectors,
    dipolar and quadrupolar modes, the short-range-disorder crossover between DP-like and
    EY-like scaling, and cylindrical-symmetry dipole–quadrupole coupling.
  - **Caveat:** The claimed nonperturbative dependence is within a short-range-impurity
    Born/ladder kinetic approximation. It neither proves a universal disorder law nor
    identifies its scattering lifetime with the angular collision times of the Sohn model.

### Linear response and Kubo–Bastin–Středa transport

- **Ryogo Kubo.** “Statistical-Mechanical Theory of Irreversible Processes. I. General Theory and
  Simple Applications to Magnetic and Conduction Problems.” *Journal of the Physical Society of
  Japan* **12**(6), 570–586 (1957). DOI:
  [10.1143/JPSJ.12.570](https://doi.org/10.1143/JPSJ.12.570).
  - **Project use:** Foundational provenance for the bounded finite-time response-as-correlation
    principle formalized in `QuantumTheory/LinearResponse/Response/KuboFormula.lean`.
  - **Caveat:** This paper does not supply the project's later finite-dimensional spectral,
    resolvent, contact-term, or conductivity normalizations; those identifications require their
    own hypotheses and references.

- **D. A. Greenwood.** “The Boltzmann Equation in the Theory of Electrical Conduction in Metals.”
  *Proceedings of the Physical Society* **71**(4), 585–596 (1958). DOI:
  [10.1088/0370-1328/71/4/306](https://doi.org/10.1088/0370-1328/71/4/306).
  - **Project use:** Historical source for the Kubo–Greenwood terminology used in
    `Transport/FiniteConductivityTable/Eigenbasis.lean`.
  - **Caveat:** The project's Peierls contact term and finite-rate normalization come from its
    upstream derivation. Greenwood's disordered-metal calculation is not the source of those terms,
    the general Kubo–Bastin formula, or its Středa decomposition.

- **A. Bastin, C. Lewiner, O. Betbeder-Matibet, and P. Nozières.** “Quantum Oscillations of the Hall
  Effect of a Fermion Gas with Random Impurity Scattering.” *Journal of Physics and Chemistry of
  Solids* **32**(8), 1811–1824 (1971). DOI:
  [10.1016/S0022-3697(71)80147-6](https://doi.org/10.1016/S0022-3697(71)80147-6).
  - **Project use:** Primary source for the Green-function form motivating the finite-broadening
    static operator kernel `regularizedBastinOperatorIntegrand` and its downstream trace and
    physical-normalization bridges.
  - **Caveat:** The paper treats a specific random-impurity fermion gas. The project's abstract
    finite-system normalization and general vertex data are extensions rather than a verbatim
    formalization of that model.

- **P. Středa.** “Theory of Quantised Hall Conductivity in Two Dimensions.” *Journal of Physics C:
  Solid State Physics* **15**(22), L717–L721 (1982). DOI:
  [10.1088/0022-3719/15/22/005](https://doi.org/10.1088/0022-3719/15/22/005).
  - **Project use:** Physical source for the Hall-response surface/sea terminology in
    `Transport/Streda/Integration.lean` and its downstream bridge to a physical conductivity
    tensor.
  - **Caveat:** Signs and prefactors depend on charge, orientation, volume, and unit conventions.
    The traditional terms must not be presented as individually unique physical observables
    without the Bonbien–Manchon qualification below.

- **A. Crépieux and P. Bruno.** “Theory of the anomalous Hall effect from the Kubo formula
  and the Dirac equation.” *Physical Review B* **64**, 014416 (2001).
  [Appendix A, Eq. (A10)](https://arxiv.org/pdf/cond-mat/0101376#page=12).
  - **Project use:** The second integral fixes the current order in
    `regularizedStredaIITraceKernel`: the advanced trace is proportional to
    `Tr[X A′ Y A − X A Y A′]`. The project uses a finite trace at fixed broadening,
    not the disorder average or boundary-value limit.

- **Varga Bonbien and Aurélien Manchon.** “Symmetrized Decomposition of the Kubo-Bastin Formula.”
  *Physical Review B* **102**, 085113 (2020). DOI:
  [10.1103/PhysRevB.102.085113](https://doi.org/10.1103/PhysRevB.102.085113).
  - **Project use:** `Streda.TraceKernel` proves the Bastin split with the conventional I
    primitive and identifies the surface, overlap and sea projections
    ([Eqs. (5)–(6), (9)–(11)](https://arxiv.org/pdf/2005.04678#page=2)).
  - **Current order:** In [arXiv:2005.04678v1, Eq. (7)](https://arxiv.org/pdf/2005.04678v1#page=2)
    the advanced pair reads `Tr[Y A′ X A − Y A X A′]`, the negative of the pair in Eq. (A10)
    above by trace cyclicity. The latter agrees with the residual of Eqs. (5)–(6) and the
    [last line of Eq. (A.2)](https://arxiv.org/pdf/2005.04678#page=7).
  - **Caveat:** The conventional I/II integrals are not the overlap-free surface/sea integrals.
    No magnetic-density derivative or zero-broadening limit follows from these trace identities.

### Massive-Dirac mechanisms and the Smrčka–Středa bridge

- **I. A. Ado, I. A. Dmitriev, P. M. Ostrovsky, and M. Titov.** “Anomalous Hall effect with
  massive Dirac fermions.” *EPL* **111**(3), 37004 (2015). DOI:
  [10.1209/0295-5075/111/37004](https://doi.org/10.1209/0295-5075/111/37004).
  - **Project use:** Model-specific provenance for the Eq. (12a–c) non-crossing intrinsic,
    side-jump, and **non-crossing skew** components (respectively). Equation (12c) is
    `σ_xy^(ss-nc)`, not all Gaussian-disorder skew scattering: the crossed `X`/`Psi` contributions
    also enter the skew-scattering mechanism at leading order and are treated separately
    in the paper's Eqs. (17–18) and documented in
    `Models/MassiveDirac/Conductivity/Hall/NonCrossingMechanismClassification.lean`.
  - **Caveat:** The project formalizes ordered finite-cutoff ladder expressions, not the paper's
    full diagrammatic calculation or a general equivalence of mechanism decompositions.
  - **Crossed diagrams:** `Transport.Disorder.GaussianCrossed` gives the finite-matrix X and Ψ
    trace kernels of [Eqs. (13a,b)–(14)](https://arxiv.org/pdf/1504.03658#page=4). The
    insertions are Fourier-transformed current blocks, not local ladder vertices. MassiveDirac
    supplies the two-band realization and its regulators. In the [Rashba calculation,
    Eqs. (6a,b)–(7)](https://arxiv.org/pdf/1511.07413#page=3), the Ψ prefactor is double
    the X prefactor and multiplies a real part: this is the same pairing as `z + conj z`
    with a common prefactor. The physical weights are model-specific.
  - **Benchmark-only bridge:** `Hall/GaussianCrossedBenchmark.lean` checks algebraically that the
    non-crossing skew Eq. (12c) plus the crossed Eq. (17) target gives full skew Eq. (18),
    and that intrinsic Eq. (12a) + side-jump Eq. (12b) + skew Eq. (18) gives total Eq. (4).
    Neither identity evaluates the finite-broadening crossed `X/Ψ` integrals or proves their
    required sequential limits.
  - **Eq. (18) source caveat:** The arXiv v3 PDF as displayed appears to omit the mass
    factor `m` in the numerator of Eq. (18). The project's skew benchmark is instead
    the mass-odd expression derived by adding the paper's Eqs. (12c) and (17). The
    Lean theorem documents this discrepancy and proves mass-reversal parity; it does
    not silently treat the displayed Eq. (18) as an identical formula.

- **L. Smrčka and P. Středa.** “Transport coefficients in strong magnetic fields.” *Journal of
  Physics C: Solid State Physics* **10**(12), 2153–2161 (1977). DOI:
  [10.1088/0022-3719/10/12/021](https://doi.org/10.1088/0022-3719/10/12/021).
  - **Project use:** Primary provenance for the Smrčka–Středa `I`/`II` transport terminology used
    by `Transport/KuboBastin/Finite.lean` at zero driving frequency and
    `Transport/Streda/OperatorKernel.lean`.
  - **Caveat:** The cited declarations retain finite-volume and finite-broadening hypotheses; this
    entry does not supply a DC, thermodynamic-limit, or trace-per-volume theorem for the project.

### Conserving approximations and disorder transport

- **Gordon Baym and Leo P. Kadanoff.** “Conservation Laws and Correlation Functions.” *Physical
  Review* **124**(2), 287–299 (1961). DOI:
  [10.1103/PhysRev.124.287](https://doi.org/10.1103/PhysRev.124.287).
  - **Project use:** Architectural basis for deriving compatible self-energy and response-vertex
    approximations, relevant to `Transport/Disorder/SCBA.lean`, `Transport/Disorder/Ladder.lean`,
    and the [finite charge-vertex Ward bridge](roadmaps/impurity-vertex-correction.md#conservation-bridge).
  - **Caveat:** Sharing a covariance or disorder moment does not by itself prove that the current
    SCBA and ladder constructions form a conserving approximation. Conservation requires an
    explicit compatibility theorem.

- **N. A. Sinitsyn, A. H. MacDonald, T. Jungwirth, V. K. Dugaev, and Jairo Sinova.** “Anomalous
  Hall Effect in a Two-Dimensional Dirac Band: The Link between the Kubo–Středa Formula and the
  Semiclassical Boltzmann Equation Approach.” *Physical Review B* **75**, 045315 (2007). DOI:
  [10.1103/PhysRevB.75.045315](https://doi.org/10.1103/PhysRevB.75.045315).
  - **Project use:** Principal benchmark for bridges between generic Kubo–Středa response, the
    Massive-Dirac model, and intrinsic, side-jump, and skew-scattering contributions.
  - **Caveat:** The equivalence is established for a particular two-dimensional Dirac model and
    perturbative disorder regime, not for arbitrary abstract Kubo and Boltzmann theories.

### Thermal Wick and linked-cluster structure

- **Michel Gaudin.** “Une démonstration simplifiée du théorème de Wick en mécanique statistique.”
  *Nuclear Physics* **15**, 89–91 (1960). DOI:
  [10.1016/0029-5582(60)90285-6](https://doi.org/10.1016/0029-5582(60)90285-6).
  - **Project use:** Primary source motivating the common bosonic/fermionic thermal Wick induction
    specialized to finite configurations by `finiteGibbsExpectation_prod_eq_sum_pairing`.
  - **Caveat:** The argument assumes a Gaussian noninteracting equilibrium state with the required
    mode factorization. The current theorem uses `[Fintype Config]`; a full bosonic expectation needs
    a summability-aware implementation, and this is not an interacting-state Wick theorem without
    further hypotheses.

- **Donald H. Kobe.** “Linked Cluster Theorem and the Green's Function Equations of Motion for a
  Many-Fermion System.” *Journal of Mathematical Physics* **7**(10), 1806–1820 (1966). DOI:
  [10.1063/1.1704829](https://doi.org/10.1063/1.1704829).
  - **Project use:** Reference for vacuum-component cancellation and connected Green-function
    expansions, informing the generating-functional layer and future higher-point extensions.
  - **Caveat:** This is not a direct source for the current formal-log partition-series theorem and
    does not supply the analytic convergence, trace-class, or Fredholm-determinant estimates needed
    by a fully analytic source-functional theorem.

### Bloch–de Dominicis original source

- **C. Bloch and C. de Dominicis.** “Un développement du potentiel de Gibbs d’un système quantique
  composé d’un grand nombre de particules.” *Nuclear Physics* **7**, 459–479 (1958). DOI:
  [10.1016/0029-5582(58)90285-2](https://doi.org/10.1016/0029-5582(58)90285-2).
  - **Project use:** Original linked-diagram and finite-temperature pairing provenance for
    `finiteGibbsExpectation_prod_eq_sum_pairing` in
    `SecondQuantization/Common/Thermal/BlochDeDominicis/GibbsExpectation/Recursion.lean`.
  - **Caveat:** The theorem is a finite noninteracting Gibbs recursion specialization; it does not
    assert the original paper's interacting or infinite-volume analytic generality.

### Current definitions and Berry geometry

- **M. I. Dyakonov and V. I. Perel.** “Current-induced spin orientation of
  electrons in semiconductors.” *Physics Letters* **35A**(6), 459–460 (1971).
  DOI: [10.1016/0375-9601(71)90196-4](https://doi.org/10.1016/0375-9601(71)90196-4).
  - **Project use:** Historical primary source for current-induced spin
    orientation and the spin-orbit-scattering origin of an extrinsic spin Hall
    signal; it motivates the impurity/boundary branch of the spin-Hall roadmap.
  - **Caveat:** This is not a finite Kubo theorem and does not determine the
    project's modern current or conductivity conventions.

- **Jairo Sinova, Dimitrie Culcer, Qian Niu, N. A. Sinitsyn, T. Jungwirth, and
  A. H. MacDonald.** “Universal intrinsic spin Hall effect.” *Physical Review
  Letters* **92**, 126603 (2004). DOI:
  [10.1103/PhysRevLett.92.126603](https://doi.org/10.1103/PhysRevLett.92.126603).
  - **Project use:** Primary clean Rashba benchmark for the intrinsic transverse
    spin response and the R1–R2 finite-model specialization.
  - **Caveat:** The advertised universal value is regime- and limit-dependent;
    the repository must state band occupancy, broadening, and order of limits
    instead of importing it as a generic theorem.

- **Jun-ichiro Inoue, Gerrit E. W. Bauer, and Laurens W. Molenkamp.**
  “Suppression of the persistent spin Hall current by defect scattering.”
  *Physical Review B* **70**, 041303(R) (2004). DOI:
  [10.1103/PhysRevB.70.041303](https://doi.org/10.1103/PhysRevB.70.041303).
  - **Project use:** Primary provenance for the isotropic short-range disorder
    vertex-cancellation benchmark and the forward-scattering exception in R3.
  - **Caveat:** The cancellation is model- and disorder-assumption-specific;
    it is not a universal statement about every spin-orbit system.

- **Junren Shi, Ping Zhang, Di Xiao, and Qian Niu.** “Proper Definition of Spin Current in
  Spin-Orbit Coupled Systems.” *Physical Review Letters* **96**, 076604 (2006). DOI:
  [10.1103/PhysRevLett.96.076604](https://doi.org/10.1103/PhysRevLett.96.076604).
  - **Project use:** Semantic source for treating the proper spin current as the time derivative of
    spin displacement, equivalently a conventional current plus a torque-dipole correction. This
    motivates the corrected-current and explicit ambiguity layers.
  - **Caveat:** An arbitrary exact-differential current equivalence is not automatically the Shi
    proper current unless its model-specific torque-dipole interpretation is established.

- **Naoto Nagaosa, Jairo Sinova, Shigeki Onoda, A. H. MacDonald, and N. P. Ong.** “Anomalous Hall
  Effect.” *Reviews of Modern Physics* **82**(2), 1539–1592 (2010). DOI:
  [10.1103/RevModPhys.82.1539](https://doi.org/10.1103/RevModPhys.82.1539).
  - **Project use:** Standard vocabulary and roadmap reference for intrinsic, skew-scattering, and
    side-jump mechanisms and for relating semiclassical, Kubo, and Keldysh descriptions.
  - **Caveat:** This is a secondary review. Primary papers remain the provenance for individual
    formulas, and the mechanism split is regime- and convention-dependent.

- **Di Xiao, Ming-Che Chang, and Qian Niu.** “Berry Phase Effects on Electronic Properties.”
  *Reviews of Modern Physics* **82**(3), 1959–2007 (2010). DOI:
  [10.1103/RevModPhys.82.1959](https://doi.org/10.1103/RevModPhys.82.1959).
  - **Project use:** Standard reference for Berry connection, Berry curvature, anomalous velocity,
    and semiclassical transport. It supports a specialization bridge from the generic spectral
    Berry API to the Massive-Dirac closed form.
  - **Caveat:** Many formulas assume a smooth isolated nondegenerate band and use local gauges.
    Degeneracies, global gauge patching, and the project's totalized definitions require separate
    hypotheses.

### Spin Hall conversion and validation boundaries

- **Y. K. Kato, R. C. Myers, A. C. Gossard, and D. D. Awschalom.** “Observation
  of the spin Hall effect in semiconductors.” *Science* **306**, 1910–1913
  (2004). DOI: [10.1126/science.1105514](https://doi.org/10.1126/science.1105514).
  - **Project use:** Experimental provenance for edge spin accumulation and for
    deciding which boundary observable a later finite-sample model should expose.
  - **Caveat:** Kerr rotation, sample edges, and strain-dependent spin
    relaxation are validation/device layers, not inputs to the finite algebraic
    response theorems.

- **T. Kimura, Y. Otani, T. Sato, T. Takahashi, and S. Maekawa.** “Room-
  temperature reversible spin Hall effect.” *Physical Review Letters* **98**,
  156601 (2007). DOI:
  [10.1103/PhysRevLett.98.156601](https://doi.org/10.1103/PhysRevLett.98.156601).
  - **Project use:** Experimental direct/inverse-conversion and Onsager-
    reciprocity benchmark for R6.
  - **Caveat:** Device contacts and measurement conventions must be separated
    from the abstract reciprocal response theorem.

- **Y. Niimi, Y. Kawanishi, D. H. Wei, C. Deranlot, H. X. Yang, M. Chshiev,
  T. Valet, A. Fert, and Y. Otani.** “Giant spin Hall effect induced by skew
  scattering from bismuth impurities inside thin film CuBi alloys.” *Physical
  Review Letters* **109**, 156602 (2012). DOI:
  [10.1103/PhysRevLett.109.156602](https://doi.org/10.1103/PhysRevLett.109.156602).
  - **Project use:** Extrinsic skew-scattering sign and scale benchmark for R5.
  - **Caveat:** The material-specific spin Hall angle is not a universal Lean
    constant; only an explicitly declared finite impurity model is in scope.

- **Kazuya Ando and Eiji Saitoh.** “Observation of the inverse spin Hall effect
  in silicon.” *Nature Communications* **3**, 629 (2012). DOI:
  [10.1038/ncomms1640](https://doi.org/10.1038/ncomms1640).
  - **Project use:** Experimental inverse-SHE validation and a reminder that
    spin Hall angle extraction requires geometry, interface, and unit data.
  - **Caveat:** The room-temperature silicon device is not a finite response
    theorem and is intentionally downstream of R6–R7.

- **A. Manchon, H. C. Koo, J. Nitta, S. M. Frolov, and R. A. Duine.** “New
  perspectives for Rashba spin–orbit coupling.” *Nature Materials* **14**,
  871–882 (2015). DOI:
  [10.1038/nmat4360](https://doi.org/10.1038/nmat4360).
  - **Project use:** Secondary vocabulary and synthesis for Rashba spin-orbit
    coupling and spin-to-charge conversion.
  - **Caveat:** Reviews are not primary provenance for the project's theorem
    statements.

- **A. Manchon, J. Železný, I. M. Miron, T. Jungwirth, J. Sinova, A. Thiaville,
  K. Garello, and P. Gambardella.** “Current-induced spin–orbit torques in
  ferromagnetic and antiferromagnetic systems.” *Reviews of Modern Physics*
  **91**, 035004 (2019). DOI:
  [10.1103/RevModPhys.91.035004](https://doi.org/10.1103/RevModPhys.91.035004).
  - **Project use:** Secondary boundary reference for distinguishing spin Hall
    conversion from interface spin-orbit torque in R6–R7.
  - **Caveat:** Torque, spin pumping, and device calibration are separate from
    the bulk spin-current theorem unless a model-specific bridge is proved.

### Analytic foundations and roadmap boundaries

- **J. Bellissard, A. van Elst, and H. Schulz-Baldes.** “The noncommutative geometry of the
  quantum Hall effect.” *Journal of Mathematical Physics* **35**, 5373–5451 (1994). DOI:
  [10.1063/1.530758](https://doi.org/10.1063/1.530758).
  - **Roadmap use:** Primary source for covariant trace per unit volume, noncommutative integration,
    and quantum-Hall response.
  - **Caveat:** The repository's current response APIs are finite-system constructions and do not
    yet provide the covariant observable algebra or thermodynamic trace required by this source.

- **J.-M. Bouclet, F. Germinet, A. Klein, and J. H. Schenker.** “Linear response theory for
  magnetic Schrödinger operators in disordered media.” *Journal of Functional Analysis* **226**(2),
  301–372 (2005). DOI: [10.1016/j.jfa.2005.02.002](https://doi.org/10.1016/j.jfa.2005.02.002).
  - **Roadmap use:** Rigorous covariant magnetic linear response and the localization-regime
    Kubo–Středa formula for trace-per-volume and unbounded magnetic response.
  - **Caveat:** Its ergodic Schrödinger hypotheses and measurable covariant-operator spaces are not
    present in the current finite bounded declarations.

- **Barry Simon.** “Notes on infinite determinants of Hilbert space operators.” *Advances in
  Mathematics* **24**(3), 244–273 (1977). DOI:
  [10.1016/0001-8708(77)90057-3](https://doi.org/10.1016/0001-8708(77)90057-3).
  - **Roadmap use:** Primary analytic reference for Lidskii's theorem, trace ideals, Fredholm
    determinants, and regularized determinants.
  - **Caveat:** Current determinant APIs are finite or explicitly diagonal and are not claimed to
    define a determinant on arbitrary trace-class operators.

- **G. Panati, H. Spohn, and S. Teufel.** “Effective Dynamics for Bloch Electrons: Peierls
  Substitution and Beyond.” *Communications in Mathematical Physics* **242**, 547–578 (2003).
  DOI: [10.1007/s00220-003-0950-1](https://doi.org/10.1007/s00220-003-0950-1).
  - **Roadmap use:** Companion reference for the domain-sensitive, gauge/Peierls-covariant
    effective-dynamics boundary.
  - **Caveat:** No current theorem is attributed to this paper; it identifies the assumptions needed
    before extending finite bounded response to continuum Bloch Hamiltonians.

## Magnetism and spin waves

- **D. D. Stancil and A. Prabhakar.** *Spin Waves: Theory and Applications*.
  Springer (2009). DOI: [10.1007/978-0-387-77865-5](https://doi.org/10.1007/978-0-387-77865-5).
  - **Roadmap use:** Sections 2.5 and 2.7 organize the exact one-magnon benchmark,
    Holstein-Primakoff representation, quadratic model, and quartic interactions.
    Sections 3.7-3.8 and 5.1-5.2 organize macroscopic susceptibility, damping,
    and dipolar-exchange waves; see the [spin-wave roadmap](roadmaps/spin-waves.md).
  - **Caveat:** This textbook supplies model conventions and physical motivation.
    Bond counting, occupation restrictions, approximation errors, and the comparison
    with microscopic response require explicit hypotheses and separate Lean proofs.

## Lean / Mathlib resources

(To be filled)
