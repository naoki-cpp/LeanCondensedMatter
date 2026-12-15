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

## Additional literature used in theorem and implementation audits

The following sources support specific mathematical identities, physical conventions, or scope checks. PR links provide the exact sections and equations discussed. They are provenance, not claims that every result in each source is formalized. Where the original audit supplied only an identifier and no independently confirmed title, the descriptive label is retained pending bibliographic verification.

### Response, transport and orbital currents

- **Seungyun Han, Hye-Won Ko, Jung Hyun Oh, Hyun-Woo Lee, Kyung-Jin Lee, and Kyoung-Whan Kim.** [Orbital Pumping Incorporating Both Orbital Angular Momentum and Position](https://doi.org/10.1103/PhysRevLett.134.036305). *Physical Review Letters* **134**, 036305 (2025).
  - **Project use:** Orbital pumping and dimensionless orbital multipole conventions. ([PR #6269](https://github.com/naoki-cpp/LeanCondensedMatter/pull/6269)).
  - **Caveat:** The source motivates the orbital variables; it does not establish every identity for the repository's finite operators.

- **Allen.** [Electron Self-Energy and Generalized Drude Formula for Infrared Conductivity of Metals](https://arxiv.org/abs/cond-mat/0407777).
  - **Project use:** Fourier and regulator convention ([PR #7123](https://github.com/naoki-cpp/LeanCondensedMatter/pull/7123)).
  - **Caveat:** The cited audit uses the specified identity or convention; it does not by itself establish broader analytic, physical, or limit claims.

- **Watzenböck et al..** [Long-term memory magnetic correlations in the Hubbard model: A dynamical mean-field theory analysis](https://doi.org/10.21468/SciPostPhys.12.6.184).
  - **Project use:** Equal-energy and disconnected zero-frequency terms ([PR #6697](https://github.com/naoki-cpp/LeanCondensedMatter/pull/6697), [PR #6972](https://github.com/naoki-cpp/LeanCondensedMatter/pull/6972), [PR #7183](https://github.com/naoki-cpp/LeanCondensedMatter/pull/7183)).
  - **Caveat:** The cited audit uses the specified identity or convention; it does not by itself establish broader analytic, physical, or limit claims.

- **Nourafkan and Tremblay.** [Hall and Faraday effects in interacting multi-band systems with arbitrary band topology and spin-orbit coupling](https://doi.org/10.1103/PhysRevB.98.165130).
  - **Project use:** Source derivatives of current and contact terms ([PR #6699](https://github.com/naoki-cpp/LeanCondensedMatter/pull/6699), [PR #7026](https://github.com/naoki-cpp/LeanCondensedMatter/pull/7026), [PR #6539](https://github.com/naoki-cpp/LeanCondensedMatter/pull/6539)).
  - **Caveat:** The cited audit uses the specified identity or convention; it does not by itself establish broader analytic, physical, or limit claims.

- **Seemann, Ködderitzsch, Wimmer and Ebert.** [Symmetry-imposed shape of linear response tensors](https://arxiv.org/abs/1507.04947).
  - **Project use:** Unitary transformation of response tensors ([PR #6960](https://github.com/naoki-cpp/LeanCondensedMatter/pull/6960), [PR #6986](https://github.com/naoki-cpp/LeanCondensedMatter/pull/6986), [PR #6526](https://github.com/naoki-cpp/LeanCondensedMatter/pull/6526)).
  - **Caveat:** The cited audit uses the specified identity or convention; it does not by itself establish broader analytic, physical, or limit claims.

- **Shimizu and Yuge.** [Sum Rules and Asymptotic Behaviors for Optical Conductivity of Nonequilibrium Many-Electron Systems](https://arxiv.org/abs/1101.1585).
  - **Project use:** Instantaneous and delayed response separation ([PR #6986](https://github.com/naoki-cpp/LeanCondensedMatter/pull/6986), [PR #7085](https://github.com/naoki-cpp/LeanCondensedMatter/pull/7085)).
  - **Caveat:** The cited audit uses the specified identity or convention; it does not by itself establish broader analytic, physical, or limit claims.

- **Benfatto et al..** [Ward identity and optical-conductivity sum rule in the d-density wave state](https://arxiv.org/abs/cond-mat/0407443).
  - **Project use:** Contact-term sign and static residual ([PR #7027](https://github.com/naoki-cpp/LeanCondensedMatter/pull/7027)).
  - **Caveat:** The cited audit uses the specified identity or convention; it does not by itself establish broader analytic, physical, or limit claims.

- **Calderín et al..** [Kubo-Greenwood Electrical Conductivity Formulation and Implementation for Projector Augmented Wave Datasets](https://arxiv.org/abs/1707.08437).
  - **Project use:** Shifted and unshifted energy denominators ([PR #7027](https://github.com/naoki-cpp/LeanCondensedMatter/pull/7027)).
  - **Caveat:** The cited audit uses the specified identity or convention; it does not by itself establish broader analytic, physical, or limit claims.

- **Jacquod et al..** [Onsager Relations in Coupled Electric, Thermoelectric and Spin Transport: The Ten-Fold Way](https://arxiv.org/abs/1207.1629).
  - **Project use:** Time-reversal parities in reciprocal conductances ([PR #6509](https://github.com/naoki-cpp/LeanCondensedMatter/pull/6509)).
  - **Caveat:** The cited audit uses the specified identity or convention; it does not by itself establish broader analytic, physical, or limit claims.

- **Go et al..** [Theory of Current-Induced Angular Momentum Transfer Dynamics in Spin-Orbit Coupled Systems](https://doi.org/10.1103/PhysRevResearch.2.033401).
  - **Project use:** Symmetrized angular-momentum flux and balance ([PR #6180](https://github.com/naoki-cpp/LeanCondensedMatter/pull/6180), [PR #6522](https://github.com/naoki-cpp/LeanCondensedMatter/pull/6522)).
  - **Caveat:** The cited audit uses the specified identity or convention; it does not by itself establish broader analytic, physical, or limit claims.

- **Go et al..** [Local and Global Reciprocity in Orbital-Charge-Coupled Transport](https://arxiv.org/abs/2407.00517).
  - **Project use:** Orbital displacement and proper current ([PR #6695](https://github.com/naoki-cpp/LeanCondensedMatter/pull/6695), [PR #6502](https://github.com/naoki-cpp/LeanCondensedMatter/pull/6502), [PR #6180](https://github.com/naoki-cpp/LeanCondensedMatter/pull/6180)).
  - **Caveat:** The cited audit uses the specified identity or convention; it does not by itself establish broader analytic, physical, or limit claims.

- **Aase et al..** [Orbital currents in lattice multiorbital systems: Continuity equation, torques, and RKKY interaction](https://doi.org/10.1103/PhysRevB.110.104423).
  - **Project use:** Gauge-derived lattice currents and torque ([PR #6180](https://github.com/naoki-cpp/LeanCondensedMatter/pull/6180)).
  - **Caveat:** The cited audit uses the specified identity or convention; it does not by itself establish broader analytic, physical, or limit claims.

- **Valet and Raimondi.** [Semiclassical kinetic theory for systems with non-trivial quantum geometry and the expectation value of physical quantities](https://arxiv.org/abs/2210.09905).
  - **Project use:** Complete-band curvature sum rule ([PR #6553](https://github.com/naoki-cpp/LeanCondensedMatter/pull/6553)).
  - **Caveat:** The cited audit uses the specified identity or convention; it does not by itself establish broader analytic, physical, or limit claims.

- **Mitscherling, Avdoshkin and Moore.** [Gauge-invariant projector calculus for quantum state geometry and applications to observables in crystals](https://arxiv.org/abs/2412.03637).
  - **Project use:** Projector curvature formula and sign convention ([PR #6485](https://github.com/naoki-cpp/LeanCondensedMatter/pull/6485), [PR #6987](https://github.com/naoki-cpp/LeanCondensedMatter/pull/6987)).
  - **Caveat:** The cited audit uses the specified identity or convention; it does not by itself establish broader analytic, physical, or limit claims.

- **Cayssol and Fuchs.** [Topological and geometrical aspects of band theory](https://doi.org/10.1088/2515-7639/abf0b5).
  - **Project use:** Two-band Berry curvature ([PR #6488](https://github.com/naoki-cpp/LeanCondensedMatter/pull/6488), [PR #6479](https://github.com/naoki-cpp/LeanCondensedMatter/pull/6479)).
  - **Caveat:** The cited audit uses the specified identity or convention; it does not by itself establish broader analytic, physical, or limit claims.

- [Quantum geometry in condensed matter](https://doi.org/10.1093/nsr/nwae334).
  - **Project use:** Two-band geometry and scalar Hamiltonian shifts ([PR #6488](https://github.com/naoki-cpp/LeanCondensedMatter/pull/6488)).
  - **Caveat:** The cited audit uses the specified identity or convention; it does not by itself establish broader analytic, physical, or limit claims.

- **Monaco, Panati, Pisante and Teufel.** [Optimal decay of Wannier functions in Chern and Quantum Hall insulators](https://arxiv.org/abs/1612.09552).
  - **Project use:** Periodic projector versus covariant operator ([PR #6987](https://github.com/naoki-cpp/LeanCondensedMatter/pull/6987)).
  - **Caveat:** The cited audit uses the specified identity or convention; it does not by itself establish broader analytic, physical, or limit claims.

- **Zhang and Liu.** [Fermi's golden rule: its derivation and breakdown by an ideal model](https://arxiv.org/abs/1604.06916).
  - **Project use:** Transition probability and golden-rule limit ([PR #7124](https://github.com/naoki-cpp/LeanCondensedMatter/pull/7124)).
  - **Caveat:** The cited audit uses the specified identity or convention; it does not by itself establish broader analytic, physical, or limit claims.

### Disorder, kinetic theory and model benchmarks

- **Ado, Dmitriev, Ostrovsky and Titov.** [Sensitivity of anomalous Hall effect to disorder correlations](https://arxiv.org/abs/1710.09354).
  - **Project use:** Fermi-circle kinematics and angular scattering moments ([PR #6985](https://github.com/naoki-cpp/LeanCondensedMatter/pull/6985), [PR #7074](https://github.com/naoki-cpp/LeanCondensedMatter/pull/7074), [PR #7138](https://github.com/naoki-cpp/LeanCondensedMatter/pull/7138), [PR #6523](https://github.com/naoki-cpp/LeanCondensedMatter/pull/6523), [PR #7045](https://github.com/naoki-cpp/LeanCondensedMatter/pull/7045), [PR #7190](https://github.com/naoki-cpp/LeanCondensedMatter/pull/7190)).
  - **Caveat:** The cited audit uses the specified identity or convention; it does not by itself establish broader analytic, physical, or limit claims.

- **Culcer, Sekine and MacDonald.** [Inter-band coherence response to electric fields in crystals](https://doi.org/10.1103/PhysRevB.96.035106).
  - **Project use:** Collision operator and gain-loss conservation ([PR #6393](https://github.com/naoki-cpp/LeanCondensedMatter/pull/6393), [PR #6240](https://github.com/naoki-cpp/LeanCondensedMatter/pull/6240), [PR #6244](https://github.com/naoki-cpp/LeanCondensedMatter/pull/6244), [PR #7155](https://github.com/naoki-cpp/LeanCondensedMatter/pull/7155)).
  - **Caveat:** The cited audit uses the specified identity or convention; it does not by itself establish broader analytic, physical, or limit claims.

- **Alt, Erdős and Krüger.** [The Dyson equation with linear self-energy: spectral bands, edges and cusps](https://arxiv.org/abs/1804.07752).
  - **Project use:** Matrix Dyson equation and retarded sign convention ([PR #6504](https://github.com/naoki-cpp/LeanCondensedMatter/pull/6504), [PR #6991](https://github.com/naoki-cpp/LeanCondensedMatter/pull/6991)).
  - **Caveat:** The cited audit uses the specified identity or convention; it does not by itself establish broader analytic, physical, or limit claims.

- **Akzyanov.** [Bulk spin conductivity of three-dimensional topological insulator](https://arxiv.org/abs/2012.15109).
  - **Project use:** Ordering of SCBA self-energy and Dyson products ([PR #6991](https://github.com/naoki-cpp/LeanCondensedMatter/pull/6991)).
  - **Caveat:** The cited audit uses the specified identity or convention; it does not by itself establish broader analytic, physical, or limit claims.

- **Pokorný and Janiš.** [Vertex corrections to the mean-field electrical conductivity in strongly disordered electron systems](https://arxiv.org/abs/1209.6128).
  - **Project use:** Disconnected propagation versus vertex corrections ([PR #7021](https://github.com/naoki-cpp/LeanCondensedMatter/pull/7021), [PR #7162](https://github.com/naoki-cpp/LeanCondensedMatter/pull/7162)).
  - **Caveat:** The cited audit uses the specified identity or convention; it does not by itself establish broader analytic, physical, or limit claims.

- **Šipr et al..** [Transport properties of doped permalloy via ab-initio calculations: effect of the host disorder](https://arxiv.org/abs/1909.06066).
  - **Project use:** Ordered two-Green covariance and vertex contributions ([PR #7090](https://github.com/naoki-cpp/LeanCondensedMatter/pull/7090)).
  - **Caveat:** The cited audit uses the specified identity or convention; it does not by itself establish broader analytic, physical, or limit claims.

- **Das Sarma and Hwang.** [Mobility versus quality in 2D semiconductor structures](https://arxiv.org/abs/1403.4256).
  - **Project use:** Quantum lifetime distinguished from transport relaxation ([PR #7007](https://github.com/naoki-cpp/LeanCondensedMatter/pull/7007), [PR #7062](https://github.com/naoki-cpp/LeanCondensedMatter/pull/7062)).
  - **Caveat:** The cited audit uses the specified identity or convention; it does not by itself establish broader analytic, physical, or limit claims.

- **Horsell et al..** [Mesoscopic conductance fluctuations in graphene](https://arxiv.org/abs/0902.0904).
  - **Project use:** Thermal energy weighting by the Fermi derivative ([PR #6909](https://github.com/naoki-cpp/LeanCondensedMatter/pull/6909)).
  - **Caveat:** The cited audit uses the specified identity or convention; it does not by itself establish broader analytic, physical, or limit claims.

- **Lenz and Veselić.** [Hamiltonians on discrete structures: Jumps of the integrated density of states and uniform convergence](https://arxiv.org/abs/0709.2836).
  - **Project use:** Right-continuous integrated density of states ([PR #7057](https://github.com/naoki-cpp/LeanCondensedMatter/pull/7057)).
  - **Caveat:** The cited audit uses the specified identity or convention; it does not by itself establish broader analytic, physical, or limit claims.

- **Efrat and Schwartz.** [Full reduction of large finite random Ising systems by RSRG](https://arxiv.org/abs/cond-mat/0212602).
  - **Project use:** Connected correlations before disorder averaging ([PR #6907](https://github.com/naoki-cpp/LeanCondensedMatter/pull/6907), [PR #7052](https://github.com/naoki-cpp/LeanCondensedMatter/pull/7052)).
  - **Caveat:** The cited audit uses the specified identity or convention; it does not by itself establish broader analytic, physical, or limit claims.

- **Onoda, Sugimoto and Nagaosa.** [Intrinsic vs. extrinsic anomalous Hall effect in ferromagnets](https://arxiv.org/abs/cond-mat/0605580).
  - **Project use:** Transport regime and anomalous Hall mechanisms ([PR #7141](https://github.com/naoki-cpp/LeanCondensedMatter/pull/7141)).
  - **Caveat:** The cited audit uses the specified identity or convention; it does not by itself establish broader analytic, physical, or limit claims.

- **Onoda, Sugimoto and Nagaosa.** [Quantum transport theory of anomalous electric, thermoelectric, and thermal Hall effects in ferromagnets](https://arxiv.org/abs/0712.0210).
  - **Project use:** Transport formula and model-specific conventions ([PR #7009](https://github.com/naoki-cpp/LeanCondensedMatter/pull/7009)).
  - **Caveat:** The cited audit uses the specified identity or convention; it does not by itself establish broader analytic, physical, or limit claims.

- **Marsiglio and Pavelich.** [The tight-binding formulation of the Kronig-Penney model](https://doi.org/10.1038/s41598-017-17223-2).
  - **Project use:** Above-barrier continuation and sign of the transfer relation ([PR #6910](https://github.com/naoki-cpp/LeanCondensedMatter/pull/6910)).
  - **Caveat:** The cited audit uses the specified identity or convention; it does not by itself establish broader analytic, physical, or limit claims.

- **Piraud, Pezzé and Sanchez-Palencia.** [Quantum transport of atomic matter waves in anisotropic two-dimensional and three-dimensional disorder](https://doi.org/10.1088/1367-2630/15/7/075007). *New Journal of Physics* **15**, 075007 (2013). [arXiv:1211.5872](https://arxiv.org/abs/1211.5872).
  - **Project use:** Configuration resolvent versus disorder average ([PR #6981](https://github.com/naoki-cpp/LeanCondensedMatter/pull/6981), [PR #7138](https://github.com/naoki-cpp/LeanCondensedMatter/pull/7138)).
  - **Caveat:** The cited audit uses the specified identity or convention; it does not by itself establish broader analytic, physical, or limit claims.

- **Grimaldi, Cappelluti and Marsiglio.** [Off-Fermi surface cancellation effects in spin-Hall conductivity of a two-dimensional Rashba electron gas](https://doi.org/10.1103/PhysRevB.73.081303). *Physical Review B* **73**, 081303(R) (2006). [arXiv:cond-mat/0512210](https://arxiv.org/abs/cond-mat/0512210).
  - **Project use:** Bare versus dressed current vertex ([PR #7059](https://github.com/naoki-cpp/LeanCondensedMatter/pull/7059)).
  - **Caveat:** The cited audit uses the specified identity or convention; it does not by itself establish broader analytic, physical, or limit claims.

### Quantum statistics, Fock spaces and quantum information

- **van Dongen.** [1976 dissertation, Ch. I §8](https://www.ilorentz.org/IL-publications/dissertations/sources/vanDongen_1976.pdf#page=53).
  - **Project use:** First-pair contraction in thermodynamic fermionic Wick expansion. ([PR #7180](https://github.com/naoki-cpp/LeanCondensedMatter/pull/7180)).
  - **Caveat:** The bibliographic title is not independently verified; the cited equations (8.10)–(8.12) identify the relevant passage.

- **Marcos Kruczenski.** [Quantum Mechanics II lecture notes, §9.2](https://web.ics.purdue.edu/~markru/courses/QMII/qmii_lecv0c.pdf#page=65).
  - **Project use:** First-order interaction-picture amplitude and transition probability. ([PR #7124](https://github.com/naoki-cpp/LeanCondensedMatter/pull/7124)).
  - **Caveat:** Finite-time perturbation coefficients do not by themselves establish an infinite-time golden-rule limit.

- **Dereziński.** [Introduction to Representations of the CCR and CAR](https://arxiv.org/abs/math-ph/0511030).
  - **Project use:** CAR, CCR, additive second quantization and creation commutators ([PR #7170](https://github.com/naoki-cpp/LeanCondensedMatter/pull/7170), [PR #7139](https://github.com/naoki-cpp/LeanCondensedMatter/pull/7139), [PR #6508](https://github.com/naoki-cpp/LeanCondensedMatter/pull/6508), [PR #7176](https://github.com/naoki-cpp/LeanCondensedMatter/pull/7176), [PR #7181](https://github.com/naoki-cpp/LeanCondensedMatter/pull/7181), [PR #7182](https://github.com/naoki-cpp/LeanCondensedMatter/pull/7182)).
  - **Caveat:** The cited audit uses the specified identity or convention; it does not by itself establish broader analytic, physical, or limit claims.

- **Bravyi and Kitaev.** [Fermionic quantum computation](https://arxiv.org/abs/quant-ph/0003137).
  - **Project use:** Ordered occupation action and fermionic signs ([PR #6917](https://github.com/naoki-cpp/LeanCondensedMatter/pull/6917)).
  - **Caveat:** The cited audit uses the specified identity or convention; it does not by itself establish broader analytic, physical, or limit claims.

- **Schönhammer.** [Deviations from Wick's theorem in the canonical ensemble](https://arxiv.org/abs/1707.05111).
  - **Project use:** Grand-canonical KMS ratio and canonical Wick boundary ([PR #7186](https://github.com/naoki-cpp/LeanCondensedMatter/pull/7186), [PR #7199](https://github.com/naoki-cpp/LeanCondensedMatter/pull/7199), [PR #7157](https://github.com/naoki-cpp/LeanCondensedMatter/pull/7157)).
  - **Caveat:** The cited audit uses the specified identity or convention; it does not by itself establish broader analytic, physical, or limit claims.

- **Tsutsui and Kita.** [Quantum Correlations of Ideal Bose and Fermi Gases in the Canonical Ensemble](https://arxiv.org/abs/1610.03617).
  - **Project use:** Canonical to grand-canonical sector weighting ([PR #6704](https://github.com/naoki-cpp/LeanCondensedMatter/pull/6704)).
  - **Caveat:** The cited audit uses the specified identity or convention; it does not by itself establish broader analytic, physical, or limit claims.

- **Dierckx, Fannes and Pogorzelska.** [Fermionic Quasi-free States and Maps in Information Theory](https://arxiv.org/abs/0709.1061).
  - **Project use:** One-particle symbol and creation-annihilation order ([PR #7091](https://github.com/naoki-cpp/LeanCondensedMatter/pull/7091)).
  - **Caveat:** The cited audit uses the specified identity or convention; it does not by itself establish broader analytic, physical, or limit claims.

- **Lewin, Nam and Rougerie.** [Derivation of nonlinear Gibbs measures from many-body quantum mechanics](https://arxiv.org/abs/1410.0335).
  - **Project use:** Occupation-sector bounds and falling factorials ([PR #7143](https://github.com/naoki-cpp/LeanCondensedMatter/pull/7143), [PR #7175](https://github.com/naoki-cpp/LeanCondensedMatter/pull/7175), [PR #7184](https://github.com/naoki-cpp/LeanCondensedMatter/pull/7184), [PR #7181](https://github.com/naoki-cpp/LeanCondensedMatter/pull/7181), [PR #7182](https://github.com/naoki-cpp/LeanCondensedMatter/pull/7182)).
  - **Caveat:** The cited audit uses the specified identity or convention; it does not by itself establish broader analytic, physical, or limit claims.

- **Robinson.** [Creator-annihilator domains and the number operator](https://arxiv.org/abs/1204.0712) (2012).
  - **Project use:** Creation norms and particle-number cutoff ([PR #7146](https://github.com/naoki-cpp/LeanCondensedMatter/pull/7146), [PR #7175](https://github.com/naoki-cpp/LeanCondensedMatter/pull/7175), [PR #7176](https://github.com/naoki-cpp/LeanCondensedMatter/pull/7176), [PR #7184](https://github.com/naoki-cpp/LeanCondensedMatter/pull/7184)).
  - **Caveat:** The cited audit uses the specified identity or convention; it does not by itself establish broader analytic, physical, or limit claims.

- **König and Hucht.** [Newton series expansion of bosonic operator functions](https://arxiv.org/abs/2008.11139).
  - **Project use:** Number-operator functions and falling factorials ([PR #6978](https://github.com/naoki-cpp/LeanCondensedMatter/pull/6978)).
  - **Caveat:** The cited audit uses the specified identity or convention; it does not by itself establish broader analytic, physical, or limit claims.

- **Kugler, Lee and von Delft.** [Multipoint correlation functions: spectral representation and numerical evaluation](https://arxiv.org/abs/2101.00707).
  - **Project use:** Imaginary-time ordering and fermionic permutation signs ([PR #7185](https://github.com/naoki-cpp/LeanCondensedMatter/pull/7185)).
  - **Caveat:** The cited audit uses the specified identity or convention; it does not by itself establish broader analytic, physical, or limit claims.

- **Ruskai.** [Inequalities for Quantum Entropy: A Review with Conditions for Equality](https://arxiv.org/abs/quant-ph/0205064).
  - **Project use:** Klein inequality and equality criterion ([PR #6956](https://github.com/naoki-cpp/LeanCondensedMatter/pull/6956)).
  - **Caveat:** The cited audit uses the specified identity or convention; it does not by itself establish broader analytic, physical, or limit claims.

- **Jakšić, Ogata, Pautrat and Pillet.** [Entropic Fluctuations in Quantum Statistical Mechanics](https://web.ma.utexas.edu/mp_arc/c/11/11-99.pdf#page=43).
  - **Project use:** Gibbs variational principle and uniqueness ([PR #6984](https://github.com/naoki-cpp/LeanCondensedMatter/pull/6984)).
  - **Caveat:** The cited audit uses the specified identity or convention; it does not by itself establish broader analytic, physical, or limit claims.

- **Facchi, Ferro, Marmo and Pascazio.** [Defining quantumness via the Jordan product](https://arxiv.org/abs/1309.4635).
  - **Project use:** Jordan associator and Lie bracket conventions ([PR #6442](https://github.com/naoki-cpp/LeanCondensedMatter/pull/6442)).
  - **Caveat:** The cited audit uses the specified identity or convention; it does not by itself establish broader analytic, physical, or limit claims.

- **Ciaglia et al..** [Differential Geometric Aspects of Parametric Estimation Theory for States on Finite-Dimensional C*-Algebras](https://pmc.ncbi.nlm.nih.gov/articles/PMC7712486/).
  - **Project use:** Positive normalized states versus arbitrary functionals ([PR #6452](https://github.com/naoki-cpp/LeanCondensedMatter/pull/6452)).
  - **Caveat:** The cited audit uses the specified identity or convention; it does not by itself establish broader analytic, physical, or limit claims.

- **Haapasalo and Pellonpää.** [Optimal quantum observables](https://arxiv.org/abs/1705.03636).
  - **Project use:** Coarse-graining of observables ([PR #6992](https://github.com/naoki-cpp/LeanCondensedMatter/pull/6992)).
  - **Caveat:** The cited audit uses the specified identity or convention; it does not by itself establish broader analytic, physical, or limit claims.

- **Gudder.** [Coarse-Graining of Observables](https://arxiv.org/abs/2109.07019).
  - **Project use:** Observable coarse-graining ([PR #6992](https://github.com/naoki-cpp/LeanCondensedMatter/pull/6992)).
  - **Caveat:** The cited audit uses the specified identity or convention; it does not by itself establish broader analytic, physical, or limit claims.

- **Watrous.** [The Theory of Quantum Information](https://cs.uwaterloo.ca/~watrous/TQI/TQI.double.pdf).
  - **Project use:** Finite quantum-information operator identities ([PR #7024](https://github.com/naoki-cpp/LeanCondensedMatter/pull/7024)).
  - **Caveat:** The cited audit uses the specified identity or convention; it does not by itself establish broader analytic, physical, or limit claims.

- **Preskill.** [Quantum Information, Chapter 2](https://www.preskill.caltech.edu/ph219/chap2_15.pdf).
  - **Project use:** Orthogonal spectral mixtures ([PR #7063](https://github.com/naoki-cpp/LeanCondensedMatter/pull/7063)).
  - **Caveat:** The cited audit uses the specified identity or convention; it does not by itself establish broader analytic, physical, or limit claims.

- **Arovas.** [Lecture Notes on Thermodynamics and Statistical Mechanics, Chapter 5](https://courses.physics.ucsd.edu/2025/Spring/physics210a/LECTURES/CH05.pdf).
  - **Project use:** Ideal gas occupations, chemical potential and sector traces ([PR #7091](https://github.com/naoki-cpp/LeanCondensedMatter/pull/7091), [PR #7023](https://github.com/naoki-cpp/LeanCondensedMatter/pull/7023), [PR #6550](https://github.com/naoki-cpp/LeanCondensedMatter/pull/6550)).
  - **Caveat:** The cited audit uses the specified identity or convention; it does not by itself establish broader analytic, physical, or limit claims.

- **Tong.** [Statistical Physics](https://www.damtp.cam.ac.uk/user/tong/statphys/sp.pdf).
  - **Project use:** Canonical free-energy convention ([PR #7023](https://github.com/naoki-cpp/LeanCondensedMatter/pull/7023)).
  - **Caveat:** The cited audit uses the specified identity or convention; it does not by itself establish broader analytic, physical, or limit claims.

- [Quantum Statistics, Chapter 4](https://www.nhn.ou.edu/~milton/p5163/chap4.pdf).
  - **Project use:** Stationary states and Heisenberg/Liouville pictures ([PR #7116](https://github.com/naoki-cpp/LeanCondensedMatter/pull/7116)).
  - **Caveat:** The cited audit uses the specified identity or convention; it does not by itself establish broader analytic, physical, or limit claims.

- [Second Quantization of Identical Bosons](https://web2.ph.utexas.edu/~vadim/Classes/2022f/bosons.pdf).
  - **Project use:** Normal-ordered two-body interaction and coefficient conventions ([PR #7126](https://github.com/naoki-cpp/LeanCondensedMatter/pull/7126)).
  - **Caveat:** The cited audit uses the specified identity or convention; it does not by itself establish broader analytic, physical, or limit claims.

### Combinatorics, diagrams and mathematical foundations

- **Louis Comtet.** *Advanced Combinatorics: The Art of Finite and Infinite Expansions*. Reidel (1974), §3.3.
  - **Project use:** Partial exponential Bell polynomials and block-size weights. ([PR #6401](https://github.com/naoki-cpp/LeanCondensedMatter/pull/6401)).
  - **Caveat:** Distinguish weighted set partitions from ordered block lists.

- **Encyclopedia of Mathematics.** [Bell polynomial](https://encyclopediaofmath.org/wiki/Bell_polynomial).
  - **Project use:** Standard partial Bell polynomial terminology. ([PR #6401](https://github.com/naoki-cpp/LeanCondensedMatter/pull/6401)).
  - **Caveat:** Secondary reference; the partition-sum normalization is fixed in Lean.

- **Eric W. Weisstein.** [Partial Bell Polynomial](https://mathworld.wolfram.com/PartialBellPolynomial.html), MathWorld.
  - **Project use:** Partial Bell polynomial normalization. ([PR #6401](https://github.com/naoki-cpp/LeanCondensedMatter/pull/6401)).
  - **Caveat:** Secondary reference; distinguish ordinary and exponential conventions.

- **Peter McCullagh and John Kolassa.** [Cumulants](https://www.scholarpedia.org/article/Cumulants), *Scholarpedia* (2009).
  - **Project use:** Moment–cumulant relations and partition inversion. ([PR #6379](https://github.com/naoki-cpp/LeanCondensedMatter/pull/6379)).
  - **Caveat:** The audit addresses finite algebra, not probabilistic existence of arbitrary moments.

- **Philippe Flajolet and Robert Sedgewick.** [Analytic Combinatorics](https://ac.cs.princeton.edu/home/). Cambridge University Press (2009), Chapter II.
  - **Project use:** Labelled SET construction and exponential formula. ([PR #6370](https://github.com/naoki-cpp/LeanCondensedMatter/pull/6370)).
  - **Caveat:** Formal counting does not require analytic convergence.

- **T. Kyle Petersen and Bridget Eileen Tenner.** [The depth of a permutation](https://arxiv.org/abs/1202.4765). *Journal of Combinatorics* **6** (2015).
  - **Project use:** Reflection length and cycle count, including fixed points. ([PR #6282](https://github.com/naoki-cpp/LeanCondensedMatter/pull/6282)).
  - **Caveat:** Distinguish reflection length from inversion length and depth.

- **Brian C. Hall.** [Lie Groups, Lie Algebras, and Representations: An Elementary Introduction](https://arxiv.org/abs/math-ph/0005032).
  - **Project use:** Differential representations and exponential map. ([PR #6320](https://github.com/naoki-cpp/LeanCondensedMatter/pull/6320)).
  - **Caveat:** The finite-dimensional representation setting is not an unrestricted unbounded-operator theorem.

- **Eric W. Weisstein.** [Graph Bridge](https://mathworld.wolfram.com/GraphBridge.html), MathWorld.
  - **Project use:** Graph bridge and endpoint connectivity after deletion. ([PR #6361](https://github.com/naoki-cpp/LeanCondensedMatter/pull/6361)).
  - **Caveat:** Projected simple graphs can lose multiplicity; the pairing graph requires line-level deletion.

- **PlanetMath.** [(p,q)-shuffle](https://planetmath.org/pqshuffle).
  - **Project use:** Monotone order within consecutive shuffle blocks. ([PR #6354](https://github.com/naoki-cpp/LeanCondensedMatter/pull/6354)).
  - **Caveat:** The sign convention is separately determined by inversion parity.

- **Graph theory lecture notes.** [Lemma 2.1.3](https://mathweb.ucsd.edu/~jverstra/342.pdf#page=8).
  - **Project use:** Cut parity from the handshaking identity. ([PR #6500](https://github.com/naoki-cpp/LeanCondensedMatter/pull/6500)).
  - **Caveat:** The repository counts edges with their original multiplicities.

- **Angus Alexander.** [Topological Levinson's theorem via index pairings and spectral flow](https://angusalexander.me/pdf/thesis.pdf). PhD thesis, University of Wollongong (2024), Cor. 2.2.13.
  - **Project use:** Free resolvent Fourier-transform conventions and two-dimensional kernel. ([PR #7152](https://github.com/naoki-cpp/LeanCondensedMatter/pull/7152)).
  - **Caveat:** The resolvent sign and Fourier normalization must be matched; no general boundary-value theorem is imported.

- **University of Chicago, STAT 244.** [Chapter 3, §3.8](https://www.stat.uchicago.edu/~stigler/Stat244/ch3withfigs.pdf#page=16).
  - **Project use:** Scalar covariance identity as a comparison for a bilinear weighted pairing. ([PR #7090](https://github.com/naoki-cpp/LeanCondensedMatter/pull/7090)).
  - **Caveat:** The project's pairing need not be a positive or sesquilinear covariance.

- **Eric W. Weisstein.** [Companion Matrix](https://mathworld.wolfram.com/CompanionMatrix.html), MathWorld.
  - **Project use:** Companion-matrix terminology for the lattice rotation normal form. ([PR #6399](https://github.com/naoki-cpp/LeanCondensedMatter/pull/6399)).
  - **Caveat:** The metric-preserving property is an additional hypothesis.

- **Rota.** [On the Foundations of Combinatorial Theory I. Theory of Möbius Functions](https://webhomes.maths.ed.ac.uk/~v1ranick/papers/rota1.pdf).
  - **Project use:** Möbius inversion and interval transport ([PR #6965](https://github.com/naoki-cpp/LeanCondensedMatter/pull/6965), [PR #6402](https://github.com/naoki-cpp/LeanCondensedMatter/pull/6402)).
  - **Caveat:** The cited audit uses the specified identity or convention; it does not by itself establish broader analytic, physical, or limit claims.

- **Speed.** [Cumulants and partition lattices](https://doi.org/10.1111/j.1467-842X.1983.tb00391.x).
  - **Project use:** Partition-lattice cumulants ([PR #6407](https://github.com/naoki-cpp/LeanCondensedMatter/pull/6407), [PR #6447](https://github.com/naoki-cpp/LeanCondensedMatter/pull/6447), [PR #6370](https://github.com/naoki-cpp/LeanCondensedMatter/pull/6370), [PR #6379](https://github.com/naoki-cpp/LeanCondensedMatter/pull/6379)).
  - **Caveat:** The cited audit uses the specified identity or convention; it does not by itself establish broader analytic, physical, or limit claims.

- **Zwiernik.** [L-cumulants, L-cumulant embeddings and algebraic statistics](https://arxiv.org/abs/1011.1722).
  - **Project use:** Upper partition intervals ([PR #6549](https://github.com/naoki-cpp/LeanCondensedMatter/pull/6549)).
  - **Caveat:** The cited audit uses the specified identity or convention; it does not by itself establish broader analytic, physical, or limit claims.

- **Ardila.** [Algebraic and Geometric Methods in Enumerative Combinatorics](https://fardila.com/Clase/AC/algmethods.pdf).
  - **Project use:** Product decomposition of partition intervals ([PR #6389](https://github.com/naoki-cpp/LeanCondensedMatter/pull/6389)).
  - **Caveat:** The cited audit uses the specified identity or convention; it does not by itself establish broader analytic, physical, or limit claims.

- **Sagan.** [Combinatorics: The Art of Counting](https://users.math.msu.edu/users/bsagan/Books/Aoc/GSM210.pdf).
  - **Project use:** Finite combinatorial counting identities ([PR #7077](https://github.com/naoki-cpp/LeanCondensedMatter/pull/7077)).
  - **Caveat:** The cited audit uses the specified identity or convention; it does not by itself establish broader analytic, physical, or limit claims.

- **Chen, Deng, Du, Stanley and Yan.** [Crossings and Nestings of Matchings and Partitions](https://arxiv.org/abs/math/0501230).
  - **Project use:** Maximum crossing family versus pairwise crossing statistic ([PR #6356](https://github.com/naoki-cpp/LeanCondensedMatter/pull/6356), [PR #6448](https://github.com/naoki-cpp/LeanCondensedMatter/pull/6448), [PR #6279](https://github.com/naoki-cpp/LeanCondensedMatter/pull/6279)).
  - **Caveat:** The cited audit uses the specified identity or convention; it does not by itself establish broader analytic, physical, or limit claims.

- **Eisenkölbl, Ishikawa and Zeng.** [A one-parameter generalization of Pfaffians](https://arxiv.org/abs/1311.6691).
  - **Project use:** Pairwise crossing count ([PR #6356](https://github.com/naoki-cpp/LeanCondensedMatter/pull/6356)).
  - **Caveat:** The cited audit uses the specified identity or convention; it does not by itself establish broader analytic, physical, or limit claims.

- **K.-T. Chen.** [Iterated Integrals and Exponential Homomorphisms](https://doi.org/10.1112/plms/s3-4.1.502).
  - **Project use:** Shuffle identities for iterated integrals ([PR #6354](https://github.com/naoki-cpp/LeanCondensedMatter/pull/6354)).
  - **Caveat:** The cited audit uses the specified identity or convention; it does not by itself establish broader analytic, physical, or limit claims.

- **Stanley.** [Some remarks on sign-balanced and maj-balanced posets](https://arxiv.org/abs/math/0211113).
  - **Project use:** Inversion parity ([PR #6354](https://github.com/naoki-cpp/LeanCondensedMatter/pull/6354)).
  - **Caveat:** The cited audit uses the specified identity or convention; it does not by itself establish broader analytic, physical, or limit claims.

- **Polyak.** [Feynman diagrams for pedestrians and mathematicians](https://arxiv.org/abs/math/0406251).
  - **Project use:** Half-edge pairing, loops and parallel lines ([PR #6361](https://github.com/naoki-cpp/LeanCondensedMatter/pull/6361)).
  - **Caveat:** The cited audit uses the specified identity or convention; it does not by itself establish broader analytic, physical, or limit claims.

- **Kaufmann and Ward.** [Feynman Categories](https://arxiv.org/abs/1312.1269).
  - **Project use:** Flags, incidence and disjoint unions ([PR #7109](https://github.com/naoki-cpp/LeanCondensedMatter/pull/7109), [PR #7100](https://github.com/naoki-cpp/LeanCondensedMatter/pull/7100), [PR #7187](https://github.com/naoki-cpp/LeanCondensedMatter/pull/7187)).
  - **Caveat:** The cited audit uses the specified identity or convention; it does not by itself establish broader analytic, physical, or limit claims.

- **Lin and Lindsey.** [Bold Feynman diagrams and the Luttinger–Ward formalism, Part I](https://math.berkeley.edu/~linlin/publications/BoldDiagram_Part1.pdf).
  - **Project use:** One-particle irreducibility under line deletion ([PR #7187](https://github.com/naoki-cpp/LeanCondensedMatter/pull/7187)).
  - **Caveat:** The cited audit uses the specified identity or convention; it does not by itself establish broader analytic, physical, or limit claims.

- **Laenen, Magnea, Stavenga and White.** [On next-to-eikonal exponentiation](https://arxiv.org/abs/1007.0624).
  - **Project use:** Replica assignments to disconnected components ([PR #7173](https://github.com/naoki-cpp/LeanCondensedMatter/pull/7173)).
  - **Caveat:** The cited audit uses the specified identity or convention; it does not by itself establish broader analytic, physical, or limit claims.

- **Effros and Popa.** [Feynman Diagrams and Wick Products Associated with q-Fock spaces](https://arxiv.org/abs/math/0303045).
  - **Project use:** Crossing-weighted pairing ([PR #7032](https://github.com/naoki-cpp/LeanCondensedMatter/pull/7032)).
  - **Caveat:** The cited audit uses the specified identity or convention; it does not by itself establish broader analytic, physical, or limit claims.

- **Stembridge.** [Nonintersecting paths, Pfaffians, and plane partitions](https://www.mat.univie.ac.at/~kratt/bedlewo/stemb-nonint.pdf).
  - **Project use:** Matching sign from crossing edge pairs ([PR #7128](https://github.com/naoki-cpp/LeanCondensedMatter/pull/7128)).
  - **Caveat:** The cited audit uses the specified identity or convention; it does not by itself establish broader analytic, physical, or limit claims.

- **Etingof.** [Geometry and Quantum Field Theory, MIT 18.238, week 3](https://ocw.mit.edu/courses/18-238-geometry-and-quantum-field-theory-spring-2023/mit18_238_s23_week03.pdf).
  - **Project use:** Connected vacuum diagrams in the formal logarithm ([PR #6694](https://github.com/naoki-cpp/LeanCondensedMatter/pull/6694), [PR #6500](https://github.com/naoki-cpp/LeanCondensedMatter/pull/6500)).
  - **Caveat:** The cited audit uses the specified identity or convention; it does not by itself establish broader analytic, physical, or limit claims.

- **Nayak.** [Quantum Condensed Matter Physics](https://muellergroup.lassp.cornell.edu/Basic_Training_Spring_2013/Field_Theory_files/nayak_notes.pdf).
  - **Project use:** Disconnected-component factorization ([PR #7127](https://github.com/naoki-cpp/LeanCondensedMatter/pull/7127)).
  - **Caveat:** The cited audit uses the specified identity or convention; it does not by itself establish broader analytic, physical, or limit claims.

- **Diestel.** [Graph Theory, 3rd ed. (2005)](https://bpb-us-w2.wpmucdn.com/u.osu.edu/dist/0/72768/files/2020/02/Reinhard_Diestel2005III.pdf).
  - **Project use:** Walks, components and bridges ([PR #6361](https://github.com/naoki-cpp/LeanCondensedMatter/pull/6361), [PR #7109](https://github.com/naoki-cpp/LeanCondensedMatter/pull/7109)).
  - **Caveat:** The cited audit uses the specified identity or convention; it does not by itself establish broader analytic, physical, or limit claims.

- **Spielman.** [Spectral and Algebraic Graph Theory](https://cs-www.cs.yale.edu/homes/spielman/sagt/sagt.pdf).
  - **Project use:** Weighted edge-difference forms and cycle graph ([PR #6989](https://github.com/naoki-cpp/LeanCondensedMatter/pull/6989)).
  - **Caveat:** The cited audit uses the specified identity or convention; it does not by itself establish broader analytic, physical, or limit claims.

- **Vignat and Bhatnagar.** [An extension of Wick's theorem](https://arxiv.org/abs/0709.1999).
  - **Project use:** Uniform-sphere pairing moments ([PR #7070](https://github.com/naoki-cpp/LeanCondensedMatter/pull/7070)).
  - **Caveat:** The cited audit uses the specified identity or convention; it does not by itself establish broader analytic, physical, or limit claims.

- **NIST.** [Digital Library of Mathematical Functions](https://dlmf.nist.gov/).
  - **Project use:** Bessel identities (§§5.4, 10.4, 10.8, 10.9) and Stirling numbers (§26.8) ([PR #6970](https://github.com/naoki-cpp/LeanCondensedMatter/pull/6970), [PR #7152](https://github.com/naoki-cpp/LeanCondensedMatter/pull/7152), [PR #6408](https://github.com/naoki-cpp/LeanCondensedMatter/pull/6408), [PR #6382](https://github.com/naoki-cpp/LeanCondensedMatter/pull/6382), [PR #6387](https://github.com/naoki-cpp/LeanCondensedMatter/pull/6387), [PR #6287](https://github.com/naoki-cpp/LeanCondensedMatter/pull/6287), [PR #7173](https://github.com/naoki-cpp/LeanCondensedMatter/pull/7173)).
  - **Caveat:** The cited audit uses the specified identity or convention; it does not by itself establish broader analytic, physical, or limit claims.

- **Teschl.** [Mathematical Methods in Quantum Mechanics](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe.pdf).
  - **Project use:** Unbounded operator domains and adjoints ([PR #6437](https://github.com/naoki-cpp/LeanCondensedMatter/pull/6437), [PR #7126](https://github.com/naoki-cpp/LeanCondensedMatter/pull/7126), [PR #7084](https://github.com/naoki-cpp/LeanCondensedMatter/pull/7084)).
  - **Caveat:** The cited audit uses the specified identity or convention; it does not by itself establish broader analytic, physical, or limit claims.

- **Teschl.** [Ordinary Differential Equations and Dynamical Systems](https://www.mat.univie.ac.at/~gerald/ftp/book-ode/ode.pdf).
  - **Project use:** Scalar linear flow and uniqueness ([PR #7073](https://github.com/naoki-cpp/LeanCondensedMatter/pull/7073)).
  - **Caveat:** The cited audit uses the specified identity or convention; it does not by itself establish broader analytic, physical, or limit claims.

- **Engel and Nagel.** [One-Parameter Semigroups for Linear Evolution Equations](https://www.math.uni-tuebingen.de/de/forschung/agfa/members/engel-nagel_one-parameter-semigroups.pdf).
  - **Project use:** Shifted semigroup bounds and Laplace resolvent ([PR #7078](https://github.com/naoki-cpp/LeanCondensedMatter/pull/7078)).
  - **Caveat:** The cited audit uses the specified identity or convention; it does not by itself establish broader analytic, physical, or limit claims.

- **Neeb.** [Operator Algebras](https://www.math.fau.de/wp-content/uploads/2024/01/opalg.pdf).
  - **Project use:** Operator algebra identities ([PR #6977](https://github.com/naoki-cpp/LeanCondensedMatter/pull/6977)).
  - **Caveat:** The cited audit uses the specified identity or convention; it does not by itself establish broader analytic, physical, or limit claims.

- **Garcia, Prodan and Putinar.** [Mathematical and physical aspects of complex symmetric operators](https://arxiv.org/abs/1404.1304).
  - **Project use:** Conjugations and polarization ([PR #6998](https://github.com/naoki-cpp/LeanCondensedMatter/pull/6998)).
  - **Caveat:** The cited audit uses the specified identity or convention; it does not by itself establish broader analytic, physical, or limit claims.

- **Uhlmann.** [Anti- (Conjugate) Linearity](https://arxiv.org/abs/1507.06545).
  - **Project use:** Antilinear adjoints and compositions ([PR #6998](https://github.com/naoki-cpp/LeanCondensedMatter/pull/6998)).
  - **Caveat:** The cited audit uses the specified identity or convention; it does not by itself establish broader analytic, physical, or limit claims.

- **Kriegl.** [Lecture notes (2008), §1.5, Testing with functionals](https://www.mat.univie.ac.at/~kriegl/Skripten/2008SSa.pdf).
  - **Project use:** Scalarwise testing and differentiability ([PR #6446](https://github.com/naoki-cpp/LeanCondensedMatter/pull/6446)).
  - **Caveat:** The cited audit uses the specified identity or convention; it does not by itself establish broader analytic, physical, or limit claims.

- [General weak topologies and duality, §VI.1](https://www.karlin.mff.cuni.cz/~kalenda/data/fa116e-6.pdf).
  - **Project use:** Weak topology induced by a dual ([PR #6446](https://github.com/naoki-cpp/LeanCondensedMatter/pull/6446)).
  - **Caveat:** The cited audit uses the specified identity or convention; it does not by itself establish broader analytic, physical, or limit claims.

- **Kobayashi et al..** [Information geometry of dynamics on graphs and hypergraphs](https://doi.org/10.1007/s41884-023-00125-w).
  - **Project use:** Graph and hypergraph dynamics ([PR #6454](https://github.com/naoki-cpp/LeanCondensedMatter/pull/6454)).
  - **Caveat:** The cited audit uses the specified identity or convention; it does not by itself establish broader analytic, physical, or limit claims.

- [Calculus, Gauge Theory and Noncommutative Worlds](https://doi.org/10.3390/sym14030430).
  - **Project use:** Commutator derivation and Leibniz rule ([PR #6268](https://github.com/naoki-cpp/LeanCondensedMatter/pull/6268)).
  - **Caveat:** The cited audit uses the specified identity or convention; it does not by itself establish broader analytic, physical, or limit claims.

### Crystallography, lattice models and magnetism

- [From symmetry operations to dimensional restrictions: a mathematical formalization of unit-cell constraints for the seven crystal systems in crystallography](https://journals.iucr.org/j/issues/2026/01/00/dv5028/). *Journal of Applied Crystallography* (2026).
  - **Project use:** Unit-cell metric invariance and crystallographic constraints. ([PR #6399](https://github.com/naoki-cpp/LeanCondensedMatter/pull/6399)).
  - **Caveat:** The seven-system classification requires the relevant crystallographic setting.

- **Michael Baake and John A. G. Roberts.** [Reversing symmetry group of Gl(2, Z) and PGl(2, Z) matrices](https://web.maths.unsw.edu.au/~jagr/BR97.pdf). *Journal of Physics A* **30**, 1549–1573 (1997).
  - **Project use:** Integral conjugacy of determinant-minus-one trace-zero involutions. ([PR #6455](https://github.com/naoki-cpp/LeanCondensedMatter/pull/6455)).
  - **Caveat:** Integral conjugacy is stronger than real diagonalization.

- **Magma Handbook.** [Reduction of Matrices and Lattices](https://docs.magma-maths.org/v2.30-1/LatticesQuadraticForms/Lattices/reduction.html).
  - **Project use:** Lattice reduction and reduced Gram matrices. ([PR #6415](https://github.com/naoki-cpp/LeanCondensedMatter/pull/6415)).
  - **Caveat:** Algorithm documentation is not an independent proof of termination of the Lean construction.

- [Gauss Lattice Reduction in Two Dimensions](https://www.lattices.io/guides/gauss-reduction).
  - **Project use:** Two-dimensional size reduction and length ordering. ([PR #6415](https://github.com/naoki-cpp/LeanCondensedMatter/pull/6415)).
  - **Caveat:** Secondary explanatory reference; exact inequalities and termination are separate.

- **KU Leuven COSIC.** [Lattice reduction](https://www.esat.kuleuven.be/cosic/blog/lattice-reduction/).
  - **Project use:** Nearest-integer size reduction. ([PR #6419](https://github.com/naoki-cpp/LeanCondensedMatter/pull/6419)).
  - **Caveat:** Rounding conventions and integral basis changes are explicit in the project.

- [CP2 skyrmions and skyrmion crystals in realistic quantum magnets](https://doi.org/10.1038/s41467-023-39232-8). *Nature Communications* **14**, 3626 (2023).
  - **Project use:** Spin-1 multipole and quadrupole conventions. ([PR #6269](https://github.com/naoki-cpp/LeanCondensedMatter/pull/6269)).
  - **Caveat:** The skyrmion model is not itself formalized by a local operator normalization identity.

- **Ashcroft and Mermin.** [Solid State Physics (1976), Chapter 5](https://www.eg.bucknell.edu/~phys310/experiments/xray/ASHCROFT.pdf).
  - **Project use:** Reciprocal lattice pairing convention ([PR #6499](https://github.com/naoki-cpp/LeanCondensedMatter/pull/6499)).
  - **Caveat:** The cited audit uses the specified identity or convention; it does not by itself establish broader analytic, physical, or limit claims.

- **IUCr.** [International Tables for Crystallography, Vol. A](https://it.iucr.org/Ac/ch1o3v0001/sec1o3o2o5/).
  - **Project use:** Reciprocal lattices, crystallographic pairing and allowed rotation traces (§§1.3.2.5, 1.3.3) ([PR #6482](https://github.com/naoki-cpp/LeanCondensedMatter/pull/6482), [PR #6477](https://github.com/naoki-cpp/LeanCondensedMatter/pull/6477), [PR #6988](https://github.com/naoki-cpp/LeanCondensedMatter/pull/6988), [PR #7011](https://github.com/naoki-cpp/LeanCondensedMatter/pull/7011), [PR #7025](https://github.com/naoki-cpp/LeanCondensedMatter/pull/7025)).
  - **Caveat:** The cited audit uses the specified identity or convention; it does not by itself establish broader analytic, physical, or limit claims.

- **IUCr.** [Metric tensor and symmetry operations in crystallography](https://www.iucr.org/what-we-do/education/pamphlets/metric-tensor-and-symmetry-operations-in-crystallography).
  - **Project use:** Metric and lattice symmetry conventions ([PR #6375](https://github.com/naoki-cpp/LeanCondensedMatter/pull/6375)).
  - **Caveat:** The cited audit uses the specified identity or convention; it does not by itself establish broader analytic, physical, or limit claims.

- **Janssen et al..** [IUCr nomenclature report, Part II, Acta Cryst. A58 (2002)](https://doi.org/10.1107/S010876730201379X).
  - **Project use:** Arithmetic holohedry and lattice symmetry terminology ([PR #6468](https://github.com/naoki-cpp/LeanCondensedMatter/pull/6468), [PR #6980](https://github.com/naoki-cpp/LeanCondensedMatter/pull/6980)).
  - **Caveat:** The cited audit uses the specified identity or convention; it does not by itself establish broader analytic, physical, or limit claims.

- **Bright, Cooper and Kurlin.** [Geographic style maps for two-dimensional lattices](https://doi.org/10.1107/S2053273322010075).
  - **Project use:** Reduced non-acute cells ([PR #6464](https://github.com/naoki-cpp/LeanCondensedMatter/pull/6464)).
  - **Caveat:** The cited audit uses the specified identity or convention; it does not by itself establish broader analytic, physical, or limit claims.

- **Kurlin.** [Mathematics of 2-dimensional lattices](https://arxiv.org/abs/2201.05150).
  - **Project use:** Mirror symmetry of reduced lattice invariants ([PR #6950](https://github.com/naoki-cpp/LeanCondensedMatter/pull/6950)).
  - **Caveat:** The cited audit uses the specified identity or convention; it does not by itself establish broader analytic, physical, or limit claims.

- [Involutions of the general linear group GL₂ over a subring of the field Q (2019)](https://geodesic.mathdoc.fr/item/VTGU_2019_62_a1/).
  - **Project use:** Integral conjugacy of involutions ([PR #6392](https://github.com/naoki-cpp/LeanCondensedMatter/pull/6392)).
  - **Caveat:** The cited audit uses the specified identity or convention; it does not by itself establish broader analytic, physical, or limit claims.

- **Kannan.** [Algorithmic geometry of numbers (1987)](https://cs-www.cs.yale.edu/homes/kannan/Papers/annualreviews.pdf).
  - **Project use:** Gauss lattice reduction ([PR #6419](https://github.com/naoki-cpp/LeanCondensedMatter/pull/6419)).
  - **Caveat:** The cited audit uses the specified identity or convention; it does not by itself establish broader analytic, physical, or limit claims.

- **TU Delft.** [Open Solid State Notes: X-ray solutions](https://solidstate.quantumtinkerer.tudelft.nl/10_xray_solutions/).
  - **Project use:** First Brillouin zone and Wigner–Seitz cell ([PR #6477](https://github.com/naoki-cpp/LeanCondensedMatter/pull/6477)).
  - **Caveat:** The cited audit uses the specified identity or convention; it does not by itself establish broader analytic, physical, or limit claims.

- **Liu, Xiong and Wang.** [Projected Holstein-Primakoff boson representation of quantum spins for spin wave theory](https://arxiv.org/abs/2509.26607).
  - **Project use:** Exchange bond count, Fourier convention and projected bosons ([PR #6696](https://github.com/naoki-cpp/LeanCondensedMatter/pull/6696), [PR #7056](https://github.com/naoki-cpp/LeanCondensedMatter/pull/7056), [PR #6538](https://github.com/naoki-cpp/LeanCondensedMatter/pull/6538)).
  - **Caveat:** The cited audit uses the specified identity or convention; it does not by itself establish broader analytic, physical, or limit claims.

- **Littlejohn.** [Physics 221A, Notes 12: Spin rotations](https://bohr.physics.berkeley.edu/classes/221/notes/spinrot.pdf).
  - **Project use:** Determinant-one spin rotation ([PR #6995](https://github.com/naoki-cpp/LeanCondensedMatter/pull/6995)).
  - **Caveat:** The cited audit uses the specified identity or convention; it does not by itself establish broader analytic, physical, or limit claims.

- **Karbach and Müller.** [Introduction to the Bethe ansatz I](https://arxiv.org/abs/cond-mat/9809162).
  - **Project use:** Heisenberg ring conventions ([PR #7014](https://github.com/naoki-cpp/LeanCondensedMatter/pull/7014)).
  - **Caveat:** The cited audit uses the specified identity or convention; it does not by itself establish broader analytic, physical, or limit claims.

- **Karbach, Hu and Müller.** [Introduction to the Bethe ansatz II](https://arxiv.org/abs/cond-mat/9809163).
  - **Project use:** Bethe ansatz continuation ([PR #7014](https://github.com/naoki-cpp/LeanCondensedMatter/pull/7014)).
  - **Caveat:** The cited audit uses the specified identity or convention; it does not by itself establish broader analytic, physical, or limit claims.

## Lean / Mathlib resources

(To be filled)
