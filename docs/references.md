# References

Annotated reference list. One entry per source: full citation, what it is used for in this project, and any caveats about relying on it.

## Papers and books

### Centrosymmetric orbital and spin relaxation

- **Seungyun Han, Hyun-Woo Lee, and Kyoung-Whan Kim.** [Orbital Dynamics in
  Centrosymmetric Systems](https://doi.org/10.1103/PhysRevLett.128.176601).
  *Physical Review Letters* **128**, 176601 (2022).
  - **Project use:** [Eqs. (1)–(2)](https://arxiv.org/pdf/2112.04659) motivate the
    spinless Cartesian p-shell decomposition and the coherent conversion of
    orbital angular momentum into orbital angular position.
  - **Normalization:** The Lean quadrupole is the traceless half-anticommutator
    in dimensionless units. An off-diagonal OAP in the paper is twice this
    quadrupole for ℏ = 1. The finite matrix statements require no collision model.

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

- **Aurélien Manchon, Chi Sun, Xiaobai Ning, Tetsuya Sato, Takeo Kato, and Tatiana G.
  Rappoport.** “Multipolar Orbital Relaxation of the t2g States.”
  *Physical Review Letters* **136**, 226801 (2026).
  DOI: [10.1103/h17x-qg4y](https://doi.org/10.1103/h17x-qg4y);
  [arXiv preprint v1](https://arxiv.org/abs/2512.06355v1).
  - **Project use:** Second orbital-relaxation benchmark: radial/tangential spectral projectors,
    dipolar and quadrupolar modes, the short-range-disorder crossover between DP-like and
    EY-like scaling, and cylindrical-symmetry dipole–quadrupole coupling.
  - **Caveat:** The claimed nonperturbative dependence is within a short-range-impurity
    Born/ladder kinetic approximation. It neither proves a universal disorder law nor
    identifies its scattering lifetime with the angular collision times of the Sohn model.

- **Li Chen, Yunbo Zhang, and Han Pu.** [Spin-Nematic Vortex States in Cold Atoms](https://doi.org/10.1103/PhysRevLett.125.195303). *Physical Review Letters* **125**, 195303 (2020).
  - **Basis and significance:** [Supplemental Eqs. (S13)–(S14)](https://arxiv.org/pdf/2005.08498v2#page=4) fix the Cartesian spin-1 and traceless quadrupole matrix signs and normalization.
  - **Scope and assumptions:** This representation identifies the local matrices, not a crystal-field projection or a cold-atom mechanism for orbital relaxation in solids.

- **R. H. Hardin and N. J. A. Sloane.** [Spherical Designs](https://neilsloane.com/sphdesigns/), three-dimensional table, six points.
  - **Basis and significance:** The signed coordinate axes form an octahedral spherical 3-design, motivating the finite angular grid.
  - **Scope and assumptions:** Equal weights integrate cubics, not general quartics: the grid mean of `x²y²` is zero rather than `1/15`. Weighted collision moments are proved separately.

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
    physical-normalization bridges. The [finite interband bridge](../LeanCondensedMatter/Transport/Streda/LehmannLimit.lean)
    uses this trace prefactor for the finite-window non-equal-energy sum; it does not identify
    a finite-width energy integral with an adiabatically switched conductivity.
  - **Caveat:** The paper treats a specific random-impurity fermion gas. The project's abstract
    finite-system normalization and general vertex data are extensions rather than a verbatim
    formalization of that model.

- **J. H. García, L. Covaci, and T. G. Rappoport.** “Real-Space Calculation of the Conductivity
  Tensor for Disordered Topological Matter.” *Physical Review Letters* **114**, 116602 (2015).
  [DOI:10.1103/PhysRevLett.114.116602](https://doi.org/10.1103/PhysRevLett.114.116602).
  - **Project use:** [Eq. (1)](https://arxiv.org/pdf/1410.8140v2#page=1) puts the occupation
    outside the ordinary trace. The [supplement, Eq. (8)](https://arxiv.org/pdf/1410.8140v2#page=6)
    resolves spectral functions along eigenvectors. `Streda.TraceSpectral` uses this resolution
    directly, with multiplicity, not a normalized state or a truncated Chebyshev expansion.
  - **Convention:** With the explicit denominators `G± = (E−H±i0)⁻¹`, set `G+ = R`, `G− = A`
    and `δ = (A−R)/(2πi)`. By cyclicity the order in (1) corresponds to the project's
    `(vβ,vα)`, not `(vα,vβ)`. The Lean trace has fixed positive broadening and does not include
    the paper's volume factor, configuration average or boundary-value limit.

- **E. Cappelluti, C. Grimaldi, and F. Marsiglio.** “Topological Change of the Fermi Surface in
  Low-Density Rashba Gases: Application to Superconductivity.” *Physical Review Letters* **98**,
  167002 (2007). [DOI:10.1103/PhysRevLett.98.167002](https://doi.org/10.1103/PhysRevLett.98.167002).
  - **Project use:** [Eqs. (4), (6)](https://arxiv.org/pdf/cond-mat/0612107#page=2) distinguish the
    density-of-states factor of a regular radial shell from the sum over all Fermi circles.
    The inner boundary of the occupied annulus has negative radial velocity but contributes with
    its absolute speed. The project’s radial Jacobian is per shell and in physical momentum
    `p = ℏk`; it assumes nonzero slope and does not derive the Rashba dispersion or pairing.

- **P. Středa.** “Theory of Quantised Hall Conductivity in Two Dimensions.” *Journal of Physics C:
  Solid State Physics* **15**(22), L717–L721 (1982). DOI:
  [10.1088/0022-3719/15/22/005](https://doi.org/10.1088/0022-3719/15/22/005).
  - **Project use:** Physical source for the Hall-response surface/sea terminology in
    `Transport/Streda/TraceRepresentation.lean`: the finite-window trace retains
    its occupation-weighted endpoint term.
  - **Caveat:** Signs and prefactors depend on charge, orientation, volume, and unit conventions.
    The traditional terms must not be presented as individually unique physical observables
    without the Bonbien–Manchon qualification below.

- **A. Crépieux and P. Bruno.** “Theory of the anomalous Hall effect from the Kubo formula
  and the Dirac equation.” *Physical Review B* **64**, 014416 (2001).
  [DOI:10.1103/PhysRevB.64.014416](https://doi.org/10.1103/PhysRevB.64.014416).
  [Appendix A, Eqs. (A10), (A14)](https://arxiv.org/pdf/cond-mat/0101376#page=12).
  - **Project use:** The second integral fixes the current order in
    `regularizedStredaIITraceKernel`: the advanced trace is proportional to
    `Tr[X A′ Y A − X A Y A′]`. The project uses a finite trace at fixed broadening,
    not the disorder average or boundary-value limit. For a strict Fermi step, (A14)
    motivates the upper endpoint `P(μ)`; the finite window also contributes `−P(a)`.
    The RA-only reduction in [Eq. (29)](https://arxiv.org/pdf/cond-mat/0101376#page=6)
    uses weak-disorder and model-specific cancellations, not broadening alone.

- **Varga Bonbien and Aurélien Manchon.** “Symmetrized Decomposition of the Kubo-Bastin Formula.”
  *Physical Review B* **102**, 085113 (2020). DOI:
  [10.1103/PhysRevB.102.085113](https://doi.org/10.1103/PhysRevB.102.085113).
  - **Project use:** `Streda.TraceKernel` proves the Bastin split with the conventional I
    primitive and identifies the surface, overlap and sea projections
    ([Eqs. (5)–(6), (9)–(11)](https://arxiv.org/pdf/2005.04678#page=2)).
    The ordered kernel in Eq. (5) also supplies the input to
    [`tendsto_finiteInterbandBastinSum_eq_lehmannDCSpectralCoefficient`](../LeanCondensedMatter/Transport/Streda/LehmannLimit.lean):
    the entire finite-window limit for non-equal-energy pairs with continuous occupation.
    For the full ordinary trace, a sufficient extra condition is that the measured vertex
    vanish within every equal-energy block. The quenched quadratic Fock comparison in
    [`QuadraticResponse`](../LeanCondensedMatter/SecondQuantization/Fermionic/Transport/QuadraticResponse.lean)
    also requires cancellation of the sample's static response and supplied contact for a single ordering.
    For the difference of the two orderings ([Eq. (15)](https://arxiv.org/pdf/2005.04678#page=3)),
    index exchange cancels the equal-energy trace and the static Lehmann difference. A common
    contact cancels without assuming either sampled response vanishes.
    The switching rate and resolvent width tend to zero independently, not at fixed equal regulators.
  - **Current order:** In [arXiv:2005.04678v1, Eq. (7)](https://arxiv.org/pdf/2005.04678v1#page=2)
    the advanced pair reads `Tr[Y A′ X A − Y A X A′]`, the negative of the pair in Eq. (A10)
    above by trace cyclicity. The latter agrees with the residual of Eqs. (5)–(6) and the
    [last line of Eq. (A.2)](https://arxiv.org/pdf/2005.04678#page=7).
  - **Surface sign:** For `U = Tr[J(R−A)K(R−A)]`, cyclicity makes the left side of
    [arXiv:2005.04678v1, Eq. (17)](https://arxiv.org/pdf/2005.04678v1#page=4) equal to
    `∫ f U′ = [f U] − ∫ f′ U`. The printed right side misses the minus even for zero
    boundary term. With `H = 0` and scalar `J = K = γ = 1`, take `f = E(1−E)(1+E²)³/2`
    on `[0,1]`. Then `U = −4/(1+E²)²`, so `∫ f U′ = 2/3` but `∫ f′ U = −2/3`.
    Eq. (9) applies with zero projected boundary term. At finite cutoff,
    `Streda.PermutationDecomposition` retains `−[f U]ₐᵇ/2`. For the same scalar system
    with `f = 1` on `[0,1]`, this gives `−3/2` although both I and II vanish.
  - **Caveat:** The conventional I/II integrals are not the overlap-free surface/sea integrals.
    No magnetic-density derivative or zero-broadening limit follows from these trace identities.

- **V. Bonbien and A. Manchon.** “Theory of Perturbatively Nonlinear Quantum Transport I:
  General Formulation and Structure of the Retarded Correlator.”
  [DOI:10.48550/arXiv.2202.05379](https://doi.org/10.48550/arXiv.2202.05379).
  - **Project use:** [Appendix E, Eqs. (E1)–(E5)](https://arxiv.org/pdf/2202.05379#page=43)
    gives the spectral side convention, the Fourier relation and the retarded/advanced adjoint
    pairing. At a fixed real regulator, `Streda.TraceKernel` uses this pairing and the cyclic trace
    to preserve real Bastin weights for self-adjoint vertices.
  - **Scope:** Exchanging the resolvent sides transposes the Bastin vertices without magnetic-field
    reversal. No nonlinear response theorem, distributional boundary value or DC limit is used.

### Static disorder moments

- **L. Isserlis.** “On a Formula for the Product-Moment Coefficient of Any Order of a Normal
  Frequency Distribution in Any Number of Variables.” *Biometrika* **12**(1–2), 134–139
  (1918). [DOI:10.1093/biomet/12.1-2.134](https://doi.org/10.1093/biomet/12.1-2.134).
  - **Project use:** [Page 134, Eq. (1)](https://zenodo.org/records/1431593/files/article.pdf#page=1)
    gives the standardized three-term fourth moment; undoing the standardization
    expresses it as three covariance products. The
    [finite-site impurity expansion](../LeanCondensedMatter/Transport/Disorder/FiniteSiteTrace.lean)
    takes the corresponding fourth-moment identity as a separate hypothesis, without
    assuming that the finite-support ensemble is Gaussian or that its covariance
    determines higher moments. These contractions are not the signed fermionic pairings.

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
  - **Finite topology:** [Eq. (1b) and Eqs. (13a,b)–(14)](https://arxiv.org/pdf/1504.03658)
    supply the local pair weight and the X/Ψ trace order; Eq. (2) fixes the conductivity convention. In the
    [finite trace comparison](../LeanCondensedMatter/Transport/Disorder/FiniteSiteTrace.lean),
    Kronecker deltas replace Dirac deltas and the fourth Wick moment is an independent
    hypothesis. The `(13)(24)` impurity pairing is not a fermionic pairing.
  - **Caveat:** The project formalizes ordered finite-cutoff ladder expressions, not the paper's
    full diagrammatic calculation or a general equivalence of mechanism decompositions.
  - **Crossed diagrams:** `Transport.Disorder.GaussianCrossed` gives the finite-matrix X and Ψ
    trace kernels of [Eqs. (13a,b)–(14)](https://arxiv.org/pdf/1504.03658#page=4). The
    insertions are Fourier-transformed current blocks, not local ladder vertices. MassiveDirac
    supplies the two-band realization and its regulators. Its finite circular-cutoff Dirac
    Fourier transform reverses the Green legs by a reflected transpose, not by equating
    the two orientations. The paragraph following Eq. (14) justifies retaining the
    diagonal dressed vertex at *leading weak disorder*, not in a bare finite-width bubble.
    In the [Rashba calculation,
    Eqs. (6a,b)–(7)](https://arxiv.org/pdf/1511.07413#page=3), the Ψ prefactor is double
    the X prefactor and multiplies a real part: this is the same pairing as `z + conj z`
    with a common prefactor. The physical weights are model-specific.
  - **White-noise benchmark:** [Eq. (18)](https://arxiv.org/pdf/1504.03658v3#page=5) displays
    no mass factor in the numerator. Adding Eqs. (12c) and (17) instead gives an odd skew
    contribution with that factor. This also follows by setting α₁=α₂=0 in the later
    [Eq. (B2)](https://arxiv.org/pdf/1710.09354#page=12) and adding
    [Eq. (47)](https://arxiv.org/pdf/1710.09354#page=8). The resulting total agrees with
    Eq. (48) for α(φ)=α₀, not a general correlated disorder kernel.
    The Bessel integral in Eq. (16a) is a reference limit, not a proven reduction of the
    finite-broadening crossed conductivity. The Ψ integral in Eq. (16b) reduces on a positive
    annulus to an endpoint difference by the Bessel recurrences. Its zero benchmark needs
    radial endpoint data; it does not make the finite-width Ψ kernel zero.

- **L. Smrčka and P. Středa.** “Transport coefficients in strong magnetic fields.” *Journal of
  Physics C: Solid State Physics* **10**(12), 2153–2161 (1977). DOI:
  [10.1088/0022-3719/10/12/021](https://doi.org/10.1088/0022-3719/10/12/021).
  - **Project use:** The conventional I primitive and II trace kernel belong to
    `Transport/Streda/OperatorKernel.lean` and `Transport/Streda/TraceKernel.lean`. Evaluating
    the Lehmann resolvent at zero frequency does not by itself give this decomposition.
  - **Caveat:** The cited declarations retain finite-volume and finite-broadening hypotheses; this
    entry does not supply a DC, thermodynamic-limit, or trace-per-volume theorem for the project.

### Conserving approximations and disorder transport

- **L. Levitov.** [Quantum Transport, MIT 8.513, Lectures 5–7](https://www.mit.edu/~levitov/8513/lec567.pdf) (2008).
  - **Project use:** Sections 4–5 identify the density and current harmonics of the Boltzmann equation
    and derive the shell coefficient `D = v_F² τ_tr/2` at leading spatial gradient.
    The uniform-kernel Lean calculation solves the streaming equation before taking a positive-real Laplace
    scaling limit; it is not a microscopic finite-wavevector Ward or real-frequency result.

- **Aoki, Tsuji, Eckstein, Kollar, Oka and Werner.** [Nonequilibrium dynamical mean-field theory and its applications](https://doi.org/10.1103/RevModPhys.86.779). *Reviews of Modern Physics* **86**, 779–837 (2014). [arXiv:1310.5329](https://arxiv.org/abs/1310.5329).
  - **Basis and significance:** [Eqs. (38a,b)](https://arxiv.org/pdf/1310.5329#page=10) place the dressed propagator on opposite sides of the self-energy. One substitution gives the corresponding ordered quadratic remainders.
  - **Scope and assumptions:** The paper uses contour convolution. The finite-disorder application uses ordinary operator multiplication; the algebraic iteration neither constructs a contour convolution nor assumes convergence of a Dyson series.

- **Gordon Baym and Leo P. Kadanoff.** “Conservation Laws and Correlation Functions.” *Physical
  Review* **124**(2), 287–299 (1961). DOI:
  [10.1103/PhysRev.124.287](https://doi.org/10.1103/PhysRev.124.287).
  - **Project use:** Architectural basis for deriving compatible self-energy and response-vertex
    approximations, relevant to `Transport/Disorder/SCBA.lean`, `Transport/Disorder/Ladder.lean`,
    and the [finite charge-vertex Ward bridge](roadmaps/impurity-vertex-correction.md#conservation-bridge).
  - **Caveat:** Sharing a covariance or disorder moment does not by itself prove that the current
    SCBA and ladder constructions form a conserving approximation. Conservation requires an
    explicit compatibility theorem.

- **N. A. Sinitsyn, Q. Niu and A. H. MacDonald.** [Coordinate shift in the semiclassical Boltzmann
  equation and the anomalous Hall effect](https://doi.org/10.1103/PhysRevB.73.075318).
  *Physical Review B* **73**, 075318 (2006). [Eqs. (16), (21)–(22)](https://arxiv.org/pdf/cond-mat/0511310#page=4)
  specify the Born expansion and gauge-invariant scattering coordinate shift. The finite
  spin-orbit impurity benchmark uses a constant spin frame, not a general-band conductivity.

- **N. A. Sinitsyn, A. H. MacDonald, T. Jungwirth, V. K. Dugaev, and Jairo Sinova.** “Anomalous
  Hall Effect in a Two-Dimensional Dirac Band: The Link between the Kubo–Středa Formula and the
  Semiclassical Boltzmann Equation Approach.” *Physical Review B* **75**, 045315 (2007). DOI:
  [10.1103/PhysRevB.75.045315](https://doi.org/10.1103/PhysRevB.75.045315).
  - **Project use:** Principal benchmark for bridges between generic Kubo–Středa response, the
    Massive-Dirac model, and intrinsic, side-jump, and skew-scattering contributions.
  - **Caveat:** The equivalence is established for a particular two-dimensional Dirac model and
    perturbative disorder regime, not for arbitrary abstract Kubo and Boltzmann theories.

### Thermal Wick and linked-cluster structure

- **Alexander Shnirman.** [*Statistical Physics (Part II)*](https://www.tkm.kit.edu/downloads/ss2018_theof_2/script.pdf#page=5),
  Karlsruhe Institute of Technology lecture notes (2018).
  - **Project use:** §II, Eqs. (7)–(8) and the zeroth-order formulas after (12), give the normalized
    Gibbs operator and partition trace used in `Common.Thermal.FiniteGibbsCoordinate`; Eqs. (17)–(20)
    exhibit their first-order trace application in the imaginary-time Dyson expansion.
  - **Scope:** The formalization uses finite configurations and does not infer analytic convergence
    of an infinite Dyson series from these identities.

- **Michel Gaudin.** “Une démonstration simplifiée du théorème de Wick en mécanique statistique.”
  *Nuclear Physics* **15**, 89–91 (1960). DOI:
  [10.1016/0029-5582(60)90285-6](https://doi.org/10.1016/0029-5582(60)90285-6).
  - **Project use:** Thermal Wick induction by cyclicity and exchange. The finite-configuration
    theorem is `finiteGibbsExpectation_prod_eq_sum_pairing`; free bosons use
    `grandCanonicalGibbsExpectation_eq_sum_pairing_concrete` under free partition summability.
  - **Scope:** Cyclicity must be justified for unbounded fields. Neither an arbitrary interacting
    Gibbs state nor projection to fixed particle number preserves this factorization in general.

- **Donald H. Kobe.** “Linked Cluster Theorem and the Green's Function Equations of Motion for a
  Many-Fermion System.” *Journal of Mathematical Physics* **7**(10), 1806–1820 (1966). DOI:
  [10.1063/1.1704829](https://doi.org/10.1063/1.1704829).
  - **Project use:** Reference for vacuum-component cancellation and connected Green-function
    expansions, informing the generating-functional layer and future higher-point extensions.
  - **Caveat:** This is not a direct source for the current formal-log partition-series theorem and
    does not supply the analytic convergence, trace-class, or Fredholm-determinant estimates needed
    by a fully analytic source-functional theorem.

- **Manfred Salmhofer.** “Clustering of Fermionic Truncated Expectation Values via Functional
  Integration.” [Journal article](https://doi.org/10.1007/s10955-009-9698-0);
  [arXiv:0809.3517v2](https://arxiv.org/abs/0809.3517v2).
  - **Basis:** §2.1 gives charge selection after (3); §2.3 defines truncated expectations by
    logarithmic source derivatives in (10)–(11).
  - **Scope:** The subset-series parity proof uses only vanishing odd moments. It neither proves
    the analytic Grassmann representation nor needs the clustering estimates.

- **Philipp Benjamin Aretz and Manfred Salmhofer.** “A rigorous Keldysh functional integral for
  fermions.” *Journal of Statistical Physics* **193**, 28 (2026).
  [Published article](https://doi.org/10.1007/s10955-026-03583-5);
  [arXiv:2508.01787](https://arxiv.org/abs/2508.01787).
  - **Basis and significance:** In Eqs. (2.6)–(2.7), connected coefficients are ordered
    source derivatives of `log(Z(c⁻, c⁺)/Z₀)`. Equation (2.6) uses the forward order
    of the listed creation labels and the reverse order of the listed annihilation labels.
  - **Scope:** This is a comparison of finite source conventions. The algebraic
    exterior product uses increasing abstract source labels and does not identify its
    coefficients directly with those derivatives or prove the Keldysh functional integral.

### Bloch–de Dominicis original source

- **C. Bloch and C. de Dominicis.** “Un développement du potentiel de Gibbs d’un système quantique
  composé d’un grand nombre de particules.” *Nuclear Physics* **7**, 459–479 (1958). DOI:
  [10.1016/0029-5582(58)90285-2](https://doi.org/10.1016/0029-5582(58)90285-2).
  - **Project use:** Original linked-diagram and finite-temperature pairing provenance for
    `finiteGibbsExpectation_prod_eq_sum_pairing` in
    `SecondQuantization/Common/Thermal/BlochDeDominicis/GibbsExpectation/Recursion.lean`.
  - **Caveat:** The finite Gibbs theorem assumes thermal rotation and scalar exchange at the
    positions used for recursion. It does not give Wick factorization for arbitrary interacting states.

### Current definitions and Berry geometry

- **Diez, Fulga, Pikulin, Wimmer, Akhmerov, and Beenakker.** [Phase-locked magnetoconductance oscillations as a probe of Majorana edge states](https://arxiv.org/pdf/1301.4400v2#page=9), Appendix B, Eqs. (B8)–(B9).
  Equation (B8) supplies the site-phase conjugation of hopping; (B9) writes the phase as an oriented bond integral. The one-particle exact-difference theorem corresponds to site phases, not to a claim that arbitrary magnetic flux is diagonal conjugation or that superconducting pairing is included.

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
  - **Project use:** Vertex cancellation for isotropic short-range scattering in the
    linear Rashba 2DEG.
  - **Caveat:** The [forward-scattering estimate in Eq. (30)](https://arxiv.org/pdf/cond-mat/0402442#page=3)
    omits part of the anisotropy and does not establish a stationary exception.

- **Oleg Chalaev and Daniel Loss.** “Spin-Hall conductivity due to Rashba spin-orbit
  interaction in disordered systems.” *Physical Review B* **71**, 245318 (2005).
  DOI: [10.1103/PhysRevB.71.245318](https://doi.org/10.1103/PhysRevB.71.245318).
  - **Project use:** [Eqs. (42)–(45)](https://arxiv.org/pdf/cond-mat/0407342#page=5)
    relate uniform conventional spin current to spin precession for static,
    spin-independent disorder. For nonzero pure Rashba coupling, cancellation assumes
    stationarity of the spin, not isotropy of the disorder.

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

- **Xiong-Jun Liu, Xin Liu and Jairo Sinova.** [Scaling of the anomalous Hall effect in the insulating regime](https://doi.org/10.1103/PhysRevB.84.165304). *Phys. Rev. B* **84**, 165304 (2011).
  - **Basis and significance:** [Eqs. (40)–(41) of the preprint](https://arxiv.org/pdf/1104.1473#page=10)
    combine activated longitudinal transport with a triad contribution proportional to its square
    times an exponential enhancement. The effective model leaves the enhancement coefficient free.
  - **Scope and assumptions:** The network estimates use approximate configuration averages.
    Neither their numerical values nor a microscopic hopping mechanism follow from the log ratio.

- **M. V. Berry.** [Quantal phase factors accompanying adiabatic changes](https://doi.org/10.1098/rspa.1984.0023). *Proc. R. Soc. Lond. A* **392**, 45–57 (1984).
  - **Project use:** [p. 47, Eqs. (8)–(10)](https://www.physics.mcgill.ca/~keshav/551/berryphase2.pdf#page=4) relate derivatives of a nondegenerate eigenstate to off-diagonal Hamiltonian derivatives. The phase is the *negative* flux of Berry's field; reversing the order of the matrix elements conjugates the numerator.
  - **Scope:** The project's pointwise curvature formula uses a finite complete eigenbasis and gaps to the selected band. It does not prove adiabatic evolution or extend the single-band denominator across a degeneracy.

- **Di Xiao, Ming-Che Chang, and Qian Niu.** “Berry Phase Effects on Electronic Properties.”
  *Reviews of Modern Physics* **82**(3), 1959–2007 (2010). DOI:
  [10.1103/RevModPhys.82.1959](https://doi.org/10.1103/RevModPhys.82.1959).
  - **Project use:** Standard reference for Berry connection, Berry curvature, anomalous velocity,
    and semiclassical transport. It supports a specialization bridge from the generic spectral
    Berry API to the Massive-Dirac closed form.
  - **Caveat:** Many formulas assume a smooth isolated nondegenerate band and use local gauges.
    Degeneracies, global gauge patching, and the project's totalized definitions require separate
    hypotheses.

- **Shengyuan A. Yang, Hui Pan and Fan Zhang.** [Chirality Hall Effect in Weyl Semimetals](https://doi.org/10.1103/PhysRevLett.115.156603), *Phys. Rev. Lett.* **115**, 156603 (2015).
  - **Basis and significance:** [Eq. (1)](https://arxiv.org/pdf/1504.00732#page=1) gives the anisotropic cone. The curvature
    [after Eq. (6)](https://arxiv.org/pdf/1504.00732#page=3) uses signed band energy.
    With positive energy magnitude instead, the band sign multiplies the numerator.
  - **Scope and assumptions:** The local calculation selects one node and sets the energy
    offset to zero. Abelian band curvature excludes the crossing.

- **J. F. Steiner, A. V. Andreev and D. A. Pesin.** [Anomalous Hall Effect in Type-I Weyl Metals](https://doi.org/10.1103/PhysRevLett.119.036601), *Phys. Rev. Lett.* **119**, 036601 (2017).
  - **Basis and significance:** [Eq. (3) and p. 2](https://arxiv.org/pdf/1704.04258#page=1) identify
    chirality with the sign of the velocity determinant. With positive ℏ and diagonal
    velocities this is the sign of the product of the three wave-vector slopes.
  - **Scope and assumptions:** The benchmark has no tilt. Its finite-width box regulator
    is a model choice, not the paper’s optical Hall calculation.

### Spin Hall scattering and boundaries

- **H.-A. Engel, B. I. Halperin and E. I. Rashba.** [Theory of Spin Hall Conductivity in n-Doped GaAs](https://doi.org/10.1103/PhysRevLett.95.166605). *Phys. Rev. Lett.* **95**, 166605 (2005).
  - [Eqs. (8) and (10)](https://arxiv.org/pdf/cond-mat/0505535v1#page=3) separate
    skew and side-jump currents at charged impurities in bulk n-GaAs.
    The side-jump result includes velocity and coordinate corrections; it
    does not fix a coefficient for the finite impurity benchmark.

- **A. Khaetskii.** [Intrinsic spin current for an arbitrary Hamiltonian and scattering potential](https://doi.org/10.1103/PhysRevB.73.115323). *Phys. Rev. B* **73**, 115323 (2006).
  - [Eqs. (24), (25) and (30)](https://arxiv.org/pdf/cond-mat/0510815v2#page=5)
    distinguish delta-correlated from very smooth scattering in the ballistic
    cubic model; Eq. (25) treats the separate linear cancellation.

- **S. Y. Liu and X. L. Lei.** [Spin Hall effect in infinitely large and finite-size diffusive Rashba two-dimensional electron systems: A helicity-basis nonequilibrium Green's function approach](https://doi.org/10.1103/PhysRevB.73.205327). *Phys. Rev. B* **73**, 205327 (2006).
  - [Sec. III.B](https://arxiv.org/pdf/cond-mat/0605687v1#page=6) compares discrete
    square momentum sampling, at modeled collisional broadening, with bulk
    cancellation in the diffusive SCBA calculation. This is not an
    open-boundary spin-density calculation.

- **E. B. Sonin.** [Edge spin accumulation: Spin Hall effect without bulk spin current](https://doi.org/10.1103/PhysRevB.81.113304). *Phys. Rev. B* **81**, 113304 (2010).
  - [Eqs. (15)–(18)](https://arxiv.org/pdf/0909.3156v1#page=3) combine the
    collisional Boltzmann distribution with hard-wall interference to obtain
    edge spin accumulation without bulk out-of-plane spin current.
    The published treatment assumes a mean free path longer than the
    spin-orbit length.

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

- **John W. Lee and Donal O'Regan.** [Existence results for differential equations in Banach spaces](https://dml.cz/handle/10338.dmlcz/118577), *Comment. Math. Univ. Carolin.* **34** (1993), 239–251.
  - **Basis and significance:** [p. 240, Theorem 1.1 and the preceding paragraph](https://dml.cz/bitstream/handle/10338.dmlcz/118577/CommentatMathUnivCarolRetro_34-1993-2_7.pdf#page=3) give absolute continuity of indefinite Bochner integrals and the fundamental theorem for Banach-valued absolutely continuous curves with a supplied integrable derivative.
  - **Scope and assumptions:** The derivative must exist almost everywhere and be Bochner integrable. Absolute continuity alone is not asserted to imply differentiability in every Banach space; no uniform derivative bound is required.

- **Feynman, Leighton and Sands.** [*The Feynman Lectures on Physics*, Vol. III, §21–2](https://www.feynmanlectures.caltech.edu/III_21.html#Ch21-S2), Eqs. (21.8)–(21.9), (21.11)–(21.12).
  The local probability balance uses the mechanically coupled momentum `p − qA` in the probability current.
  The one-dimensional weak form keeps both endpoint fluxes; compact support of the test function, not a global zero-flux assumption, removes them.

- **David Tong.** [*Applications of Quantum Mechanics*, §1.1.2](https://www.damtp.cam.ac.uk/user/tong/aqm/aqm.pdf#page=14), Eqs. (1.6)–(1.8).
  The pointwise minimally coupled Schrödinger equation transforms with the wavefunction phase
  only when both potentials are transformed: `A ↦ A + ∂ₓχ` and `φ ↦ φ - ∂ₜχ` in one dimension.
  This comparison does not assert equivalence of unbounded operator domains or propagators.

- **Mond and Pečarić.** [Convex inequalities in Hilbert space](https://citeseerx.ist.psu.edu/document?doi=994defb646b9348ce0e4bcf6192ed44f29733448&repid=rep1&type=pdf#page=2).
  [*Houston Journal of Mathematics* **19**, 405–420 (1993)](https://www.math.uh.edu/~hjm/vol19-3.html), Theorem 1, Eq. (2), p. 406:
  scalar convex Jensen inequality for a unit-vector state of a self-adjoint operator.
  See also S. S. Dragomir, [*Inequalities for Functions of Selfadjoint Operators on Hilbert Spaces*](https://rgmia.org/monographs/InFuncOp.pdf#page=25), Theorem 31.

- **J. Bellissard, A. van Elst, and H. Schulz-Baldes.** “The noncommutative geometry of the
  quantum Hall effect.” *Journal of Mathematical Physics* **35**, 5373–5451 (1994). DOI:
  [10.1063/1.530758](https://doi.org/10.1063/1.530758).
  - **Source:** In two dimensions, with magnetic-translation covariance and an invariant
    ergodic disorder law, [Prop. 1, Eq. (32)](https://arxiv.org/pdf/cond-mat/9411052#page=27)
    identifies the disorder trace of a test observable in `A₀` with its almost-sure trace
    per area over expanding centered squares. In Thm. 1 the noninteracting Hall formula
    takes infinite volume, infinite relaxation time and zero temperature; quantization
    requires the Fermi projection in the noncommutative Sobolev space. The authors give
    the full proof for the lattice, not for the continuum.
  - **R032 interpretation:** Their `∂ⱼ A = −i[Xⱼ,A]` (Eq. (18)) and trace per area enter the
    Hall conductance in units of `e²/h`. Compressing a fixed infinite-volume observable is
    not the same as constructing it from the finite-box Hamiltonian in the
    [transport roadmap](roadmaps/transport.md#open-targets).

- **J.-M. Bouclet, F. Germinet, A. Klein, and J. H. Schenker.** “Linear response theory for
  magnetic Schrödinger operators in disordered media.” *Journal of Functional Analysis* **226**(2),
  301–372 (2005). DOI: [10.1016/j.jfa.2005.02.002](https://doi.org/10.1016/j.jfa.2005.02.002).
  - **Source:** On `L²(ℝᵈ)` with ergodic `ℤᵈ` action and covariant magnetic Schrödinger
    Hamiltonians satisfying the Leinfelder–Simader conditions (Assumption 4.1),
    [Prop. 3.20](https://arxiv.org/pdf/math-ph/0408028#page=37) gives the almost-sure cube
    average for `A ∈ 𝒦₁`: `𝒯(A) = 𝔼 Tr(χ₀ A χ₀)` with `χ₀` the unit-cell projection.
    Thms. 1.2–1.3 differentiate current at zero field and fixed switching rate `η > 0`
    under Assumption 5.1. For the zero-temperature Fermi projection satisfying
    `𝔼 ‖x P_F χ₀‖²_HS < ∞` (Eq. (5.2)), the subsequent `η → 0⁺` gives Eq. (1.25).
  - **Domains and gauge:** Eqs. (2.23)–(2.25) define velocity as twice the closure of
    `−i∇−A` on smooth compactly supported functions, controlled on the shifted form
    domain. Position has multiplication domain `{ψ : xⱼψ ∈ L²}`. For spatially uniform
    continuous electric field `E = F′`, Prop. 2.5 gives a common Hamiltonian domain
    in the vector gauge. Multiplication by `exp(−iF(t)·x)` sends its solutions to
    length-gauge **weak** solutions tested on that core (Eqs. (2.56)–(2.64)), not
    necessarily strong solutions in both gauges.
  - **R032 interpretation:** `𝒯` is not a finite Hilbert-space trace, and switching
    `η` is not spectral broadening. Neither the [bounded Kubo formula](../LeanCondensedMatter/QuantumTheory/LinearResponse/Response/KuboFormula.lean)
    nor finite traced Středa identities verify these domain or localization estimates.

- **Barry Simon.** “Notes on infinite determinants of Hilbert space operators.” *Advances in
  Mathematics* **24**(3), 244–273 (1977). DOI:
  [10.1016/0001-8708(77)90057-3](https://doi.org/10.1016/0001-8708(77)90057-3).
  - **Source:** For operators in the trace ideal on a separable complex Hilbert space,
    [Thms. 3.5, 3.8–3.9 and Cor. 4.3](https://math.caltech.edu/SimonPapers/74.pdf#page=12)
    give trace-norm continuity, multiplication of determinants of `I+A` and `I+B`
    (the correction is `A+B+AB`), nonvanishing iff invertible, and equality of the
    trace to the sum of eigenvalues with algebraic multiplicity.
  - **R025–R027 interpretation:** The ideal condition is summability of the singular
    values, not just square summability. A finite Grassmann coefficient identity
    supplies neither an operator in this ideal nor convergence of an analytic expansion.

- **Folkmar Bornemann.** [On the Numerical Evaluation of Fredholm Determinants](https://arxiv.org/abs/0804.2543).
  - **Source:** For trace-class `A`, [§3, Eqs. (3.1)–(3.5)](https://arxiv.org/pdf/0804.2543#page=10)
    identify `det(I+zA)` with the eigenvalue product, the locally uniform limit of
    finite-rank determinants under trace-norm approximation, and the exterior-power
    series. The trace-log expansion is local about zero; the Hilbert–Schmidt
    regularization `det₂` instead omits the linear trace term.
  - **R025–R027 interpretation:** [`diagonalDet`](roadmaps/fredholm-determinant.md)
    at summable diagonal coefficients is the product at `z=1`. Neither it nor a
    finite matrix determinant constructs this analytic function for a general kernel.

- **J. Ibañez-Azpiroz, F. de Juan, and I. Souza.** [Assessing the role of interatomic position matrix elements in tight-binding calculations of optical properties](https://doi.org/10.21468/SciPostPhys.12.2.070). *SciPost Phys.* **12**, 070 (2022).
  - **Project use:** [Eqs. (2)–(3)](https://arxiv.org/pdf/1910.06172v4#page=2) distinguish the on-site position from the full Wannier position matrix. The diagonal site operator in `SiteGeometry` keeps only the former.
  - **Scope:** Dropping the remaining position matrix elements is an approximation, not a change of basis that preserves every optical response.

- **G. Panati, H. Spohn, and S. Teufel.** “Effective Dynamics for Bloch Electrons: Peierls
  Substitution and Beyond.” *Communications in Mathematical Physics* **242**, 547–578 (2003).
  DOI: [10.1007/s00220-003-0950-1](https://doi.org/10.1007/s00220-003-0950-1).
  - **Source:** The unitary Zak transform maps maximal-domain position `Q` to
    `i∇ₖ` on the equivariant Sobolev domain, not on arbitrary periodic functions
    ([§2, Eqs. (9), (12)–(13)](https://arxiv.org/pdf/math-ph/0212041#page=6)).
    Assumption A1 makes the full Hamiltonian self-adjoint on `H²(ℝᵈ)`; Thm. 3 treats
    effective dynamics for an isolated band family with the frame condition A2.
  - **R032 interpretation:** This is a periodic Bloch representation and effective-band
    comparison, not the time-dependent gauge equivalence for disordered Kubo response
    above. A finite position matrix carries neither the equivariant boundary condition
    nor an error estimate for Peierls dynamics.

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

- **J. S. Pratt.** [Universality in the entanglement structure of ferromagnets](https://doi.org/10.1103/PhysRevLett.93.237205) (2004).
  - **Basis and significance:** [Eq. (3) and the Appendix](https://arxiv.org/pdf/quant-ph/0411125#page=2) identify the symmetric ground space of a connected spin-1/2 ferromagnet, with one amplitude for each spin count.
  - **Scope and assumptions:** On the zero-field ring, nonzero nearest-neighbor bonds connect all sites. The paper's ferromagnetic coupling is `Jᵢⱼ = −2J` for our `J > 0`. This does not determine a thermal state or a spectral gap.

- **F. S. M. Guimarães, J. R. Suckert, J. Chico, J. Bouaziz, M. dos Santos Dias and S. Lounis.**
  [Comparative study of methodologies to compute the intrinsic Gilbert damping: interrelations, validity and physical consequences](https://doi.org/10.1088/1361-648X/ab1239) (2019).
  - **Basis and significance:** [Eq. (1)](https://arxiv.org/pdf/1807.11808v3#page=1) fixes the negative precession sign and the Landau–Lifshitz rescaling `γ/(1+α²)` for scalar Gilbert damping.
  - **Scope and assumptions:** This conversion at fixed nonzero moment magnitude takes `α` as input; it does not predict microscopic damping.

- **Y. Zhang, X. S. Wang, H. Y. Yuan, S. S. Kang, H. W. Zhang and X. R. Wang.**
  [Dynamic magnetic susceptibility and electrical detection of ferromagnetic resonance](https://doi.org/10.1088/1361-648X/aa547e) (2017).
  - **Basis and significance:** [Eqs. (25)–(30)](https://arxiv.org/pdf/1512.01913v1#page=5) give `m = χ_P (h + D m)` for the linearized anisotropy field `D m`. The applied-field tensor solves `(I − χ_P D) χ = χ_P`.
  - **Scope and assumptions:** [Eqs. (31)–(33)](https://arxiv.org/pdf/1512.01913v1#page=6) show why uniform saturation alone does not imply `χ_xy = −χ_yx` or `χ_xx = χ_yy` in fixed transverse axes.

## Further theoretical foundations and model references

The sources below identify mathematical results, physical modeling choices and notation conventions relevant to the project. Each entry distinguishes the motivating construction or identity from the conditions required for a corresponding formal statement. Equation and section numbers refer to the linked source or cited edition; they are not claims that the entire work is formalized. Some bibliographic metadata for lecture notes and dissertations remains incomplete.

### Response, transport and orbital currents

- **Kai Chen and Shufeng Zhang.** [Spin Pumping in the Presence of Spin-Orbit Coupling](https://doi.org/10.1103/PhysRevLett.114.126602). *Physical Review Letters* **114**, 126602 (2015).
  - **Basis and significance:** The interface model motivates a spin-current response to an exchange drive and a comparison with a Fermi-surface Green-function expression.
  - **Scope and assumptions:** The collinear potential step without spin-orbit coupling tests the longitudinal resolvent, not spin backflow or interfacial spin-memory loss.

- **Jalil Varela Manjarres and Branislav K. Nikolić.** [High-harmonic generation in spin and charge current pumping at ferromagnetic or antiferromagnetic resonance in the presence of spin-orbit coupling](https://arxiv.org/abs/2112.14685).
  - **Basis and significance:** [Eqs. (1)–(2) and the precession profile](https://arxiv.org/pdf/2112.14685#page=2) motivate decomposing the exchange drive into a static component and the two first harmonics.
  - **Scope and assumptions:** This decomposition transfers to smooth spatial profiles. It does not bound the harmonics of the current generated by the drive.

- **Seungyun Han, Hye-Won Ko, Jung Hyun Oh, Hyun-Woo Lee, Kyung-Jin Lee, and Kyoung-Whan Kim.** [Orbital Pumping Incorporating Both Orbital Angular Momentum and Position](https://doi.org/10.1103/PhysRevLett.134.036305). *Physical Review Letters* **134**, 036305 (2025).
  - **Basis and significance:** Orbital pumping distinguishes orbital angular momentum from orbital-position degrees of freedom. This motivates separate local orbital multipoles rather than one spin-like vector.
  - **Scope and assumptions:** A local operator normalization alone does not establish a pumped current or device conversion coefficient.

- **Leon A. Takhtajan.** [Quantum Mechanics for Mathematicians, Chapter 2, §1](https://www.math.stonybrook.edu/~leontak/Chapters1-3.pdf#page=92).
  - **Basis and significance:** Propositions 1.1 and 1.5 relate the trace pairing in the two pictures. Eqs. (1.10)–(1.11) characterize stationary densities by commutation with the Hamiltonian; Lemma 1.3 identifies stationary pure states with eigenvectors.
  - **Scope and assumptions:** The Lean equivalence uses a bounded self-adjoint generator, positive ℏ and invariance of all bounded-operator expectations at every time. A stationary density need not be a Gibbs state or scalar on a degenerate energy subspace.

- **Andrei Tokmakoff.** [Time-Dependent Quantum Mechanics and Spectroscopy, §14.1](https://chem.libretexts.org/Bookshelves/Physical_and_Theoretical_Chemistry_Textbook_Maps/Time-Dependent_Quantum_Mechanics_and_Spectroscopy_2025e_%28Tokmakoff%29/14%3A_Linear_Response_Theory/14.01%3A_Classical_Linear_Response_Theory).
  - **Basis and significance:** The causal impulse response gives a one-sided Fourier transform in the time lag.
  - **Scope and assumptions:** In the [quantum derivation](https://chem.libretexts.org/Bookshelves/Physical_and_Theoretical_Chemistry_Textbook_Maps/Time-Dependent_Quantum_Mechanics_and_Spectroscopy_2025e_%28Tokmakoff%29/14%3A_Linear_Response_Theory/14.04%3A_Quantum_Linear_Response_Functions), use the time shift under the stationary average. The unaveraged two-time commutator generally retains a unitary conjugation.

- **Allen.** [Electron Self-Energy and Generalized Drude Formula for Infrared Conductivity of Metals](https://arxiv.org/abs/cond-mat/0407777).
  - **Basis and significance:** Section II, Eq. (5), uses the Fourier weight exp(iωt−ηt), fixing the retarded regulator sign and the generalized Drude convention.
  - **Scope and assumptions:** A finite observation window is not the infinite-time boundary value; a frequency-dependent memory function is not a constant relaxation time.

- **Habib Rostami, Mikhail I. Katsnelson, Giovanni Vignale and Marco Polini.** [Gauge invariance and Ward identities in nonlinear response theory](https://doi.org/10.1016/j.aop.2021.168523). *Annals of Physics* **431**, 168523 (2021).
  - **Basis and significance:** [Eqs. (5), (7)](https://arxiv.org/pdf/2102.04425#page=4) and [Eqs. (39)–(41)](https://arxiv.org/pdf/2102.04425#page=12) fix the coupling sign and the order of the Lehmann matrix elements. Changing the linear perturbation from `+F B` to `−F B` gives the project's numerator `(pₙ − pₘ) Aₘₙ Bₙₘ` over `z + Eₘ − Eₙ`.
  - **Scope and assumptions:** The stationarity argument [after Eq. (B.1)](https://arxiv.org/pdf/2102.04425#page=32) uses `[ρ,H] = 0`. A common eigenbasis suffices for this step; stationarity alone implies neither Gibbs weights nor equal populations within a degenerate energy level.

- **Watzenböck et al.** [Long-term memory magnetic correlations in the Hubbard model: A dynamical mean-field theory analysis](https://doi.org/10.21468/SciPostPhys.12.6.184).
  - **Basis and significance:** Eqs. (9), (25), (27), (30)–(32) distinguish equal-energy contributions to the zero Matsubara mode from the continued dynamical susceptibility. The connected correction subtracts β⟨A⟩⟨B⟩.
  - **Scope and assumptions:** The whole degenerate energy block matters, not only diagonal entries. Continuation of the regular part cannot recover the static term.

- **Aaron Welters, Yehuda Avniel and Steven G. Johnson.** [Speed-of-light limitations in passive linear media](https://doi.org/10.1103/PhysRevA.90.023847). [arXiv:1405.0238](https://arxiv.org/abs/1405.0238).
  - **Basis and significance:** Section II.B, Eqs. (6)–(8), gives the Herglotz sign for frequency times susceptibility, not for the susceptibility itself.
  - **Scope and assumptions:** The source treats passive electromagnetic convolution operators. The scalar Lehmann inequality uses an adjoint probe pair and ordered populations on addressed transitions; it does not establish electromagnetic passivity or physical linewidths.

- **A. E. Allahverdyan, R. Balian and Th. M. Nieuwenhuizen.** [Maximal work extraction from finite quantum systems](https://doi.org/10.1209/epl/i2004-10101-2). [arXiv:cond-mat/0401574](https://arxiv.org/abs/cond-mat/0401574).
  - **Basis and significance:** Eqs. (5)–(6) order finite-system populations oppositely to energies in a passive state. This orders the signed Lehmann weights for a probe and its adjoint.
  - **Scope and assumptions:** The probe-specific inequality only tests nonzero matrix elements and does not characterize passivity with respect to all cyclic perturbations.

- **Alessandro Giuliani, Vieri Mastropietro and Marcello Porta.** [Universality of the Hall conductivity in interacting electron systems](https://doi.org/10.1007/s00220-016-2714-8), *Communications in Mathematical Physics* **349**, 1107–1161 (2017). [arXiv:1511.04047](https://arxiv.org/abs/1511.04047).
  - **Basis and significance:** The interacting Hall proof combines fermionic cluster expansion, lattice Ward identities and reconstruction from imaginary-time correlations. The grouped current cumulant and reconstruction steps motivate the separation between finite thermal diagram coefficients and real-time conductivity.
  - **Scope and assumptions:** Weak interactions and a gapped periodic two-dimensional lattice are essential to the cited quantization result; it does not supply disorder averaging, metallic AHE, or an unrestricted DC limit.

- **Nourafkan and Tremblay.** [Hall and Faraday effects in interacting multi-band systems with arbitrary band topology and spin-orbit coupling](https://doi.org/10.1103/PhysRevB.98.165130).
  - **Basis and significance:** Eqs. (11), (12), (14) relate bare current to the negative source derivative of the Hamiltonian and contact response to its second derivative. This fixes the relative signs.
  - **Scope and assumptions:** A general parameter-dependent Hamiltonian is not automatically electromagnetic minimal coupling; the source convention must be specified.

- **H. B. G. Casimir.** [On Onsager's Principle of Microscopic Reversibility](https://doi.org/10.1103/RevModPhys.17.343). *Reviews of Modern Physics* **17**, 343–350 (1945).
  - **Basis and significance:** §2(b), Eqs. (8), (10), (12), and the paragraph following (12) distinguish equal and opposite time-reversal parity and reverse the magnetic field. The final page separates even symmetric and odd antisymmetric parts of the resistance tensor.
  - **Scope and assumptions:** The fluctuation and steady transport arguments are not a bounded quantum response-channel proof. The force/displacement theorem in [OnsagerCasimir](../LeanCondensedMatter/Transport/OnsagerCasimir.lean) independently uses a signed antiunitary relation for the stationary state and retains positive switching rate.

- **Seemann, Ködderitzsch, Wimmer and Ebert.** [Symmetry-imposed shape of linear response tensors](https://arxiv.org/abs/1507.04947).
  - **Basis and significance:** Eqs. (3), (12), (37), (39) give transformation laws for response tensors, with each observable carrying its own representation. Selection rules follow from covariance.
  - **Scope and assumptions:** Eqs. (4), (13)–(22) treat antiunitary conjugation and slot exchange. The Kubo susceptibility here uses diagonal time-reversal parities and a stationary density; it does not require the full Gibbs correlation formula.

- **Michel Panhans and Frank Ortmann.** [Efficient Time-Domain Approach for Linear Response Functions](https://doi.org/10.1103/PhysRevLett.127.016601). *Physical Review Letters* **127**, 016601 (2021).
  - **Basis and significance:** For a perturbation `−F(t)B`, [Eqs. (1)–(3)](https://arxiv.org/pdf/2104.08608#page=1) give the response as `−(i/ℏ)⟨[B(0), A(t)]⟩`. Putting the measured observable first reverses the commutator, giving the project's `+(i/ℏ)⟨[A(t), B(0)]⟩`.
  - **Scope and assumptions:** The finite switch-on time and regularity conditions belong to the bounded Kubo derivation. An explicit field dependence of the observable contributes separately from this commutator.

- **Shimizu and Yuge.** [Sum Rules and Asymptotic Behaviors for Optical Conductivity of Nonequilibrium Many-Electron Systems](https://arxiv.org/abs/1101.1585).
  - **Basis and significance:** Eqs. (16)–(18) separate instantaneous variation of the measured observable from its delayed response. A current response can therefore contain more than the retarded commutator.
  - **Scope and assumptions:** The nonequilibrium response construction does not establish every equilibrium or finite-window specialization.

- **Benfatto et al.** [Ward identity and optical-conductivity sum rule in the d-density wave state](https://arxiv.org/abs/cond-mat/0407443).
  - **Basis and significance:** Eqs. (2.8)–(2.11), (2.20) relate electromagnetic contact and paramagnetic response through gauge consistency, motivating Ward cancellation.
  - **Scope and assumptions:** The static residual is not identically zero for an arbitrary finite kernel without gauge and limit hypotheses.

- **H. Geng, G. Y. Qi, L. Sheng, W. Chen and D. Y. Xing.** [Theoretical study of the three-dimensional quantum Hall effect in a periodic electron system](https://doi.org/10.1103/PhysRevB.104.205305). *Physical Review B* **104**, 205305 (2021).
  - **Basis and significance:** The definitions following [Eq. (14)](https://arxiv.org/pdf/2105.12461#page=4) use `G(z) = (z − H)⁻¹` and `ΔG = G⁺ − G⁻`. For a single level with detuning `x` and width `η > 0`, this fixes the sign of the Lorentzian difference `−2iη/(x² + η²)`.
  - **Scope and assumptions:** At resonance the resolvents are finite for nonzero width. This algebraic identity does not justify taking the zero-width limit under an energy integral.

- **Calderín et al.** [Kubo-Greenwood Electrical Conductivity Formulation and Implementation for Projector Augmented Wave Datasets](https://arxiv.org/abs/1707.08437).
  - **Basis and significance:** Eq. (2) and §2.2.1 distinguish transition denominators before and after frequency shifting, motivating separate spectral weights and broadening.
  - **Scope and assumptions:** Numerical smearing is not by itself microscopic scattering or a proof of the DC limit.

- **Jacquod et al.** [Onsager Relations in Coupled Electric, Thermoelectric and Spin Transport: The Ten-Fold Way](https://arxiv.org/abs/1207.1629).
  - **Basis and significance:** Table IV, class A, illustrates reciprocal conductance signs determined by the product of time-reversal parities and reversal of magnetic fields.
  - **Scope and assumptions:** Conjugate forces and observables must be matched; reciprocity does not imply spin conservation.

- **Go et al.** [Theory of Current-Induced Angular Momentum Transfer Dynamics in Spin-Orbit Coupled Systems](https://doi.org/10.1103/PhysRevResearch.2.033401).
  - **Basis and significance:** Appendix F, Eqs. (F1)–(F6), supplies symmetrized tight-binding angular-momentum flux and separates divergence from torque. This motivates a generic internal-observable balance law.
  - **Scope and assumptions:** Spin and orbital torques need not vanish separately; lattice projector balance is not automatically continuum bulk current.

- **Go et al.** [Local and Global Reciprocity in Orbital-Charge-Coupled Transport](https://arxiv.org/abs/2407.00517).
  - **Basis and significance:** Eqs. (3)–(5) motivate proper orbital current through the derivative of symmetrized orbital displacement. The torque-dipole correction arises from differentiating displacement.
  - **Scope and assumptions:** Position domains, boundaries and averaging must be controlled before identifying the derivative with measured transport.

- **Berkolaiko.** [Nodal count of graph eigenfunctions via magnetic perturbation](https://doi.org/10.2140/apde.2013.6.1213).
  - **Basis and significance:** [Section 2, Eqs. (6)–(7)](https://arxiv.org/pdf/1110.5373#page=3) uses antisymmetric edge phases and defines the cycle flux modulo 2π. Exact site differences sum to zero around a cycle.
  - **Scope and assumptions:** A finite-site scalar conjugation cannot model a nontrivial loop flux. The physical gauge comparison assumes real phases on a graph with Hermitian hopping.

- **Aase et al.** [Orbital currents in lattice multiorbital systems: Continuity equation, torques, and RKKY interaction](https://doi.org/10.1103/PhysRevB.110.104423).
  - **Basis and significance:** Eqs. (5)–(8) distinguish a gauge-derived site-centered current from local torque in multiorbital hopping.
  - **Scope and assumptions:** Site-centered and oriented-bond conventions require an explicit comparison in the continuity equation.

- **Valet and Raimondi.** [Semiclassical kinetic theory for systems with non-trivial quantum geometry and the expectation value of physical quantities](https://arxiv.org/abs/2210.09905).
  - **Basis and significance:** The sum rule following Eq. (13) uses complete band states. Interchanging paired band indices reverses the imaginary curvature contribution, so the complete finite sum cancels.
  - **Scope and assumptions:** A subset of bands may have nonzero curvature; degeneracies require subspace projectors.

- **Mera and Mitscherling.** [Nontrivial quantum geometry of degenerate flat bands](https://doi.org/10.1103/PhysRevB.106.165133).
  - **Basis and significance:** For the orthogonal splitting in Eq. (10), the paragraph following Eq. (11) states that the traced Berry curvature adds. The quantum metric instead has a mixed term.
  - **Scope and assumptions:** The projector groups must vary smoothly and remain mutually orthogonal. The trace identity does not require flat dispersion or imply Hall quantization.

- **Mitscherling, Avdoshkin and Moore.** [Gauge-invariant projector calculus for quantum state geometry and applications to observables in crystals](https://arxiv.org/abs/2412.03637).
  - **Basis and significance:** Eq. (19) gives curvature i Tr(P[∂μP,∂νP]) for the connection convention A=i⟨u,du⟩, independently of eigenvector phase.
  - **Scope and assumptions:** Smooth projector derivatives are needed; the sign depends on connection convention and higher-rank curvature needs care.

- **Qi, Wu and Zhang.** [Topological quantization of the spin Hall effect in two-dimensional paramagnetic semiconductors](https://doi.org/10.1103/PhysRevB.74.085308).
  - **Basis and significance:** [Eqs. (1), (7)](https://arxiv.org/pdf/cond-mat/0505308#page=2) give the two-band lattice model. Drop the scalar dispersion, set V = 1, c = −1, eₛ = m + 2 and rotate the Pauli vector by +π/2 about z.
  - **Scope and assumptions:** The gap at zero refers to the traceless Hamiltonian. A scalar dispersion leaves the same-momentum projectors invariant but may close the indirect gap in Eq. (5), needed to fill only the lower band. At fixed `eₛ`, changing from the positive `c` used for Eq. (8) to negative `c` reverses the degree in Eq. (6). No inner-phase Chern value or transport quantization is inferred.

- **Sticlet, Piéchon, Fuchs, Kalugin and Simon.** [Geometrical engineering of a two-band Chern insulator in two dimensions with arbitrary topological index](https://arxiv.org/abs/1201.6613).
  - **Basis and significance:** [Eqs. (4), (6)](https://arxiv.org/pdf/1201.6613#page=2) compute the two-band degree from oriented regular preimages. [Eqs. (12)–(13) and Table I](https://arxiv.org/pdf/1201.6613#page=4) specialize it to the square-lattice BHZ block.
  - **Scope and assumptions:** The Pauli vector is nonzero and the transverse-component zeros have nonzero Jacobian. Match the signed degree to the repository's occupied projector convention; it is not a fixed-grid quadrature or an independent Kubo derivation.

- **Bernevig, Hughes and Zhang.** [Quantum Spin Hall Effect and Topological Phase Transition in HgTe Quantum Wells](https://arxiv.org/abs/cond-mat/0611399).
  - **Basis and significance:** [Eq. (2)](https://arxiv.org/pdf/cond-mat/0611399#page=4) pairs H(k) with the entrywise conjugate of H(−k). In [Eq. (5)](https://arxiv.org/pdf/cond-mat/0611399#page=6), A = 1, B = 1/2, M = m + 2 and C = D = 0 give the project's QWZ coefficients.
  - **Scope and assumptions:** For uncoupled blocks at the same filling, compare the sum and difference [after Eq. (6)](https://arxiv.org/pdf/cond-mat/0611399#page=8). The projector calculation concerns Chern integrals, not a derivation of the physical spin Hall response.

- **Fuchs and Piéchon.** [Orbital embedding and topology of one-dimensional two-band insulators](https://doi.org/10.1103/PhysRevB.104.235428).
  - **Basis and significance:** [Appendix A](https://arxiv.org/pdf/2106.03595#page=8) distinguishes Fourier phases based on cell positions from phases based on the full orbital positions.
  - **Scope and assumptions:** The embedded matrix changes by diagonal conjugation under a reciprocal shift. The one-dimensional example does not provide a general unitary Bloch decomposition.

- **Cayssol and Fuchs.** [Topological and geometrical aspects of band theory](https://doi.org/10.1088/2515-7639/abf0b5).
  - **Basis and significance:** For H=d₀I+d·σ the isolated projector depends on d/|d|. With A=i⟨u,du⟩ the curvature is −s d·(∂ₓd×∂ᵧd)/(2|d|³) for band sign s.
  - **Scope and assumptions:** Requires d≠0 and differentiability; totalizing the denominator does not extend the geometry through a touching.

- [Quantum geometry in condensed matter](https://doi.org/10.1093/nsr/nwae334).
  - **Basis and significance:** The two-band discussion separates energies from eigenprojectors: adding d₀I shifts eigenvalues without changing eigenstate curvature or metric.
  - **Scope and assumptions:** Occupations and velocities can still change, so conductivity need not remain invariant.

- **Monaco, Panati, Pisante and Teufel.** [Optimal decay of Wannier functions in Chern and Quantum Hall insulators](https://arxiv.org/abs/1612.09552).
  - **Project use:** [Eq. (3.10), Prop. 3.3](https://arxiv.org/pdf/1612.09552#page=16)
    distinguish an isolated band cluster and its projector from individual eigenvectors.
    A common Fermi energy in the resolvent at every momentum gives a uniform gap on a compact cell.
    [Assumption 4.3](https://arxiv.org/pdf/1612.09552#page=20) uses a strictly periodic projector
    and [Lemma 5.2](https://arxiv.org/pdf/1612.09552#page=22) uses its complement; the code does not assume a global periodic frame or derive
    the projector by a Riesz contour.
  - **Basis and significance:** Assumption 4.3 and §7 distinguish periodic projectors on the covering space from the topology of Bloch frames, motivating separate periodicity and covariance hypotheses.
  - **Scope and assumptions:** A smooth periodic projector need not admit a globally smooth periodic frame; Wannier localization needs additional regularity and topology.

- **Gianluca Panati.** [Triviality of Bloch and Bloch–Dirac bundles](https://arxiv.org/abs/math-ph/0601034), *Ann. Henri Poincaré* **8**, 995–1011 (2007), [DOI](https://doi.org/10.1007/s00023-007-0326-8).
  - **Project use:** [§2.2, Eqs. (3), (6)–(8)](https://arxiv.org/pdf/math-ph/0601034#page=8) gives the projector trace and its sign under time reversal.
    Two momentum-derivative signs cancel, and antiunitary conjugation changes the sign of the purely imaginary trace.
  - **Scope:** The code compares a smooth periodic projector with its antiunitary partner; it does not require equality of the two families or that the square of the antiunitary is the identity. It proves neither a global frame nor Chern quantization.

- **J. M. Zhang and Y. Liu.** [Fermi's golden rule: its derivation and breakdown by an ideal model](https://doi.org/10.1088/0143-0807/37/6/065406), *Eur. J. Phys.* **37**, 065406 (2016).
  - **Basis and significance:** [Eqs. (8)–(13)](https://arxiv.org/pdf/1604.06916v2#page=4) use the coupling-weighted density `ρ_DOS(E)|g(E)|²` and separate the sampling condition from the narrowing energy window. [Eq. (22)](https://arxiv.org/pdf/1604.06916v2#page=6) gives the sinc-square normalization at zero Fourier frequency.
  - **Scope and assumptions:** [Eqs. (23)–(26)](https://arxiv.org/pdf/1604.06916v2#page=7) concern first-order probabilities for the ideal equal-spacing model, not uniform weak-coupling control of exact bounded Dyson dynamics. See the [finite-time and continuum boundary](roadmaps/scattering-theory.md#regulated-and-on-shell-rates).

### Disorder, kinetic theory and model benchmarks

- **Ado, Dmitriev, Ostrovsky and Titov.** [Sensitivity of anomalous Hall effect to disorder correlations](https://doi.org/10.1103/PhysRevB.96.235148).
  - **Basis and significance:** [§II.B, Eqs. (6)–(13)](https://arxiv.org/pdf/1710.09354v1#page=3) give the quadratic denominator width Γ, the pole half-width Γ/(2ε) and the Dirac factor. §III.B, Eqs. (18)–(22), distinguish the normalized first harmonic, transport rate and Drude conductivity.
  - **Scope and assumptions:** The on-shell reduction uses p₀=√(ε²−m²) in the metallic regime, not an exact finite-cutoff identity. For white noise α₁=0 in Eq. (6).
  - **Sign convention:** In arXiv v1, Eq. (9) prints only +i/(2τ) under both labels. Use the retarded plus and advanced minus signs of Eq. (7), consistent with the adjoint relation after [Eq. (8) of the earlier paper](https://arxiv.org/pdf/1504.03658#page=3).

- **Culcer, Sekine and MacDonald.** [Inter-band coherence response to electric fields in crystals](https://doi.org/10.1103/PhysRevB.96.035106).
  - **Basis and significance:** [Sections IV.A–B](https://arxiv.org/pdf/1612.06865#page=5) give the Born double commutator (24) and resolve the switched integral (26) into on-shell (27) and principal-value (28) terms. [Eq. (48)](https://arxiv.org/pdf/1612.06865#page=8) gives the on-shell interband source, not the finite-width decoupling criterion.
  - **Scope and assumptions:** The finite gain-minus-loss sum conserves occupation for balanced row and column sums. This does not imply detailed balance or a continuum Boltzmann limit.

- **Belinschi, Mai and Speicher.** [Analytic subordination theory of operator-valued free additive convolution and the solution of a general random matrix problem](https://arxiv.org/abs/1303.3196).
  - **Basis and significance:** [Eqs. (2)–(4)](https://arxiv.org/pdf/1303.3196#page=6) compare the imaginary part of the reciprocal averaged resolvent to that of its argument. With `b = zI − H₀`, their `F_V(b) − b` is minus the exact self-energy.
  - **Scope and assumptions:** The finite-disorder proof uses normalized nonnegative weights and expresses the sign through the variance of resolvent vectors at fixed nonzero width. It does not use freeness or analytic subordination.

- **Ajanki, Erdős and Krüger.** [Stability of the matrix Dyson equation and random matrices with correlations](https://arxiv.org/abs/1604.08188).
  - **Basis and significance:** [Eqs. (1.2)–(1.3)](https://arxiv.org/pdf/1604.08188#page=2) use one unknown `M = −G` and a fixed centered self-energy map. Its adjoint compatibility (§2.1) lets the same map act on both spectral sides.
  - **Scope and assumptions:** The finite ensemble's raw map `C₂(X) = E[V X V]` agrees with this covariance for `E[V] = 0`. The resulting Green operator need not equal the exact finite average.

- **Helton, Rashidi Far and Speicher.** [Operator-valued semicircular elements: solving a quadratic matrix equation with positivity constraints](https://arxiv.org/abs/math/0703510).
  - **Basis and significance:** With `W = iGᴿ` and `V = −i(zI − H₀)`, [Eqs. (2.1)–(2.2) and Theorem 2.1](https://arxiv.org/pdf/math/0703510#page=4) give a Green-operator iteration and the bound `‖Gᴿ‖ ≤ 1/Im z`.
  - **Scope and assumptions:** Their analytic map preserves the strict right half-plane. The finite ensemble can have singular `C₂(I)`; the project instead contracts the self-energy on a closed dissipative set when `‖C₂‖ < (Im z)²`.

- **Alt, Erdős and Krüger.** [The Dyson equation with linear self-energy: spectral bands, edges and cusps](https://arxiv.org/abs/1804.07752).
  - **Basis and significance:** Eq. (1.1) writes −m⁻¹=zI−a+S[m]. With m=−G this becomes G⁻¹=zI−H₀−S[G], separating the linear self-energy map from the nonlinear fixed point.
  - **Scope and assumptions:** Existence, uniqueness and spectral properties need positivity and half-plane hypotheses.

- **Akzyanov.** [Bulk spin conductivity of three-dimensional topological insulator](https://arxiv.org/abs/2012.15109).
  - **Basis and significance:** Section III orders the SCBA equations G=G₀+G₀ΣG and Σ=⟨VGV⟩, distinguishing noncommuting Dyson products and covariance closure.
  - **Scope and assumptions:** Replacing the exact disorder-dependent propagator by an averaged effective propagator is an approximation, not a consequence of centering.

- **N. A. Sinitsyn, J. E. Hill, Hongki Min, Jairo Sinova and A. H. MacDonald.** [Charge and Spin Hall Conductivity in Metallic Graphene](https://doi.org/10.1103/PhysRevLett.97.106804). *Physical Review Letters* **97**, 106804 (2006).
  - **Basis and significance:** [Fig. 2 and Eq. (11)](https://arxiv.org/pdf/cond-mat/0602598#page=2) place the vertex between retarded and advanced propagators in the order `Gᴿ Υ Gᴬ`. With bare source `J` and ladder map `L`, the dressed vertex is `Υ = J + L(Υ)`; the connected comparison uses only the correction `Υ − J`.
  - **Scope and assumptions:** The finite-ensemble norm and covariance bounds are derived in the project. They do not establish convergence of the paper's continuum ladder integral or identify clean propagators with disorder-dressed ones.

- **Václav Janiš.** [Parquet approach to nonlocal vertex functions and electrical conductivity of disordered electrons](https://doi.org/10.1103/PhysRevB.64.115115). *Physical Review B* **64**, 115115 (2001).
  - **Basis and significance:** The Velický identity in [Eq. (26a)](https://arxiv.org/pdf/cond-mat/0010044#page=10) fixes the sign: multiplying the contracted two-particle propagator by `zᴬ − zᴿ` gives `Gᴿ − Gᴬ`.
  - **Scope and assumptions:** This is an exact disorder identity. The finite SCBA charge insertion reproduces its form for unit charge with a common second-moment map and invertible ladder shift, not by identifying the ladder with the exact average.

- **Václav Janiš.** [Integrability of the diffusion pole in the diagrammatic description of noninteracting electrons in a random potential](https://doi.org/10.1088/0953-8984/21/48/485501). *Journal of Physics: Condensed Matter* **21**, 485501 (2009).
  - **Basis and significance:** [Eqs. (6)–(7)](https://arxiv.org/pdf/0901.3057#page=3) connect the resolvent identity to the homogeneous (`q = 0`) charge response.
  - **Scope and assumptions:** A Green jump bounded away from zero forces the insertion norm to diverge as the spectral separation vanishes. This does not determine the frequency residue or the spatial dependence of a diffusion pole.

- **Pokorný and Janiš.** [Vertex corrections to the mean-field electrical conductivity in strongly disordered electron systems](https://arxiv.org/abs/1209.6128).
  - **Basis and significance:** Eq. (3) separates uncorrelated two-particle propagation from the full vertex contribution; the bare source differs from the dressed vertex.
  - **Scope and assumptions:** Irreducible and full vertices are distinct. Finite ladder sums alone do not prove convergence or a diffusion pole.

- **Šipr et al.** [Transport properties of doped permalloy via ab-initio calculations: effect of the host disorder](https://arxiv.org/abs/1909.06066).
  - **Basis and significance:** Section II.A, Eq. (6), motivates the connected disorder term as the average of an ordered product minus the product of averages.
  - **Scope and assumptions:** The operator product is ordered; this is not a scalar variance or an independence assertion.

- **Das Sarma and Hwang.** [Mobility versus quality in 2D semiconductor structures](https://arxiv.org/abs/1403.4256).
  - **Basis and significance:** [Eqs. (1)–(2)](https://arxiv.org/pdf/1403.4256#page=4) weight the scattering kernel by `1 − cos θ` for the transport rate and by unity for the quantum rate. The pole half-width Γ=ℏ/(2τq) uses the latter (Fig. 11 discussion).
  - **Scope and assumptions:** Identifying a regulator with Γ is a physical assumption; anisotropic scattering need not satisfy τq=τtr.

- **Horsell et al.** [Mesoscopic conductance fluctuations in graphene](https://arxiv.org/abs/0902.0904).
  - **Basis and significance:** Thermal conductance averaging samples energies with −∂f/∂E rather than f. This fixes the sign and broadening convention.
  - **Scope and assumptions:** The zero-temperature delta limit requires appropriate regularity of the sampled energy function.

- **Lenz and Veselić.** [Hamiltonians on discrete structures: Jumps of the integrated density of states and uniform convergence](https://arxiv.org/abs/0709.2836).
  - **Basis and significance:** Section 2 defines the integrated density of states N(λ)=ν((−∞,λ]), fixing the closed endpoint and right continuity.
  - **Scope and assumptions:** Finite spectral counting can jump; thermodynamic convergence needs additional assumptions.

- **Efrat and Schwartz.** [Full reduction of large finite random Ising systems by RSRG](https://arxiv.org/abs/cond-mat/0212602).
  - **Basis and significance:** Section III, Eq. (5), subtracts one-point products inside each disorder realization before averaging, distinguishing two possible connected correlators.
  - **Scope and assumptions:** Their difference is the disorder covariance of the one-point functions, which need not vanish.

- **Václav Špička, Pavel Lipavský and Klaus Morawetz.** [Quasiparticle transport equation with collision delay. II. Microscopic theory](https://doi.org/10.1103/PhysRevB.55.5095). *Physical Review B* **55**, 5095 (1997).
  - **Basis and significance:** [Eq. (41)](https://arxiv.org/pdf/cond-mat/9803076#page=8) gives the single-site amplitude `T = v(1 − vG)⁻¹`. For two loops at the same strength, the project derives `T₁ − T₂ = T₁(G₁ − G₂)T₂` without commuting the loops.
  - **Scope and assumptions:** Both inverses must exist. For real strength and conjugate scalar retarded and advanced loops, division by `2i` recovers the optical theorem [after Eq. (59)](https://arxiv.org/pdf/cond-mat/9803076#page=9). The ordered identity alone does not determine a scattering rate.

- **Onoda, Sugimoto and Nagaosa.** [Intrinsic vs. extrinsic anomalous Hall effect in ferromagnets](https://arxiv.org/abs/cond-mat/0605580).
  - **Basis and significance:** [Eq. (2) and Fig. 1](https://arxiv.org/pdf/cond-mat/0605580#page=2)
    fix the scalar-quadratic clean Hamiltonian at fixed longitudinal momentum. Figure 1 labels
    the upper branch ε₋ and measures its minimum from the lower-band bottom to define the resonance energy.
  - **Scope and assumptions:** The clean two-band spectrum does not imply cancellation between
    longitudinal slices, the Keldysh disorder closure or transport scaling.

- **Onoda, Sugimoto and Nagaosa.** [Quantum transport theory of anomalous electric, thermoelectric, and thermal Hall effects in ferromagnets](https://arxiv.org/abs/0712.0210).
  - **Basis and significance:** [Eqs. (10b), (11)](https://arxiv.org/pdf/0712.0210#page=4)
    give the quadratic avoided crossing and its momentum-space curvature. In the
    [connection convention of Eq. (3)](https://arxiv.org/pdf/0712.0210#page=2),
    compare the band sign in Eq. (11) only after translating the reversed branch labels.
    [Eqs. (17), (25)–(26)](https://arxiv.org/pdf/0712.0210#page=6) couple the zero-field
    Dyson loop to the impurity T-matrix. [Eqs. (A4), (B1a–c)](https://arxiv.org/pdf/0712.0210#page=17)
    fix the momentum measure and scalar and axial self-energy numerators.
  - **Scope and assumptions:** Zero field does not mean a clean loop. The finite-cutoff
    channel equations assume an axial trial self-energy; they establish neither a solution
    nor a Hall response.

- **G. F. Torres del Castillo and I. Rubalcava García.** [Transfer matrices for piecewise constant potentials](https://arxiv.org/abs/0706.1036). *Rev. Mex. Fís. E* **52**, 172 (2006).
  - **Project use:** [Eqs. (12)–(13)](https://arxiv.org/pdf/0706.1036#page=5) propagate the wave function and its derivative right to left. Inverting their matrix gives the left-to-right convention of `KronigPenney.regionTransfer`; at zero wave number the upper-right entry is the positive segment width.
  - **Scope:** This is a single constant segment; periodic matching and the band condition are separate steps.

- **B. K. Nikolić and L. P. Zârbo.** [Extrinsically vs. intrinsically driven spin Hall effect in disordered mesoscopic multiterminal bars](https://doi.org/10.1209/0295-5075/77/47004). *EPL* **77**, 47004 (2007).
  - **Project use:** [Eq. (5)](https://arxiv.org/pdf/cond-mat/0603595#page=3) fixes the two square-lattice nearest-neighbor Rashba hopping matrices. Its spin-orbit hopping is α/(2a); with the project's velocity parameter this is ℏα_R/(2a).
  - **Scope:** This comparison fixes bond and unit conventions, not a continuum equivalence for arbitrary site geometries or a proof of the paper's disordered transport response.

- **E. I. Rashba.** [Spin currents in thermodynamic equilibrium: The challenge of discerning transport currents](https://doi.org/10.1103/PhysRevB.68.241315). *Phys. Rev. B* **68**, 241315(R) (2003).
  - **Project use:** [Eqs. (1), (3), (6)](https://arxiv.org/pdf/cond-mat/0311110#page=1) specify the wave-vector Hamiltonian, velocity and symmetrized Pauli-current tensor. The project's conventional spin current instead uses the spin operator ℏₛσ/2.
  - **Scope:** This does not identify an equilibrium Pauli-current expectation with transported spin or with a conserved spin-displacement current.

- **Marsiglio and Pavelich.** [The tight-binding formulation of the Kronig-Penney model](https://doi.org/10.1038/s41598-017-17223-2).
  - **Basis and significance:** The square-barrier relation continues κ→ik above the barrier, converting hyperbolic terms to trigonometric terms and fixing the coefficient sign.
  - **Scope and assumptions:** At κ=0 a limiting or separate formula is necessary; division by zero wave number is invalid.

- **Pasek, Zhao, Delande and Orso.** [Phase diagram of the 3D Anderson model for uncorrelated speckle potentials](https://arxiv.org/abs/1509.05650).
  - **Basis and significance:** [Eq. (9)](https://arxiv.org/pdf/1509.05650#page=3) retains momentum in the exact self-energy. Eqs. (10)–(12) contrast the momentum-independent Born and self-consistent Born approximations with the coherent potential approximation.
  - **Scope and assumptions:** Translation invariance of the average makes it diagonal in momentum, not momentum-independent. The vanishing mean single-site T-matrix in Eq. (12) is an effective-medium closure, not general finite-ensemble Dyson algebra.

- **Piraud, Pezzé and Sanchez-Palencia.** [Quantum transport of atomic matter waves in anisotropic two-dimensional and three-dimensional disorder](https://doi.org/10.1088/1367-2630/15/7/075007). *New Journal of Physics* **15**, 075007 (2013). [arXiv:1211.5872](https://arxiv.org/abs/1211.5872).
  - **Basis and significance:** Sections 2.2–2.3, Eqs. (2), (3), (5), distinguish configuration-wise resolvents from their average and introduce the averaged Dyson self-energy.
  - **Scope and assumptions:** Averaging does not commute with inversion or products; exact finite identities do not justify Born or on-shell closure.

- **Grimaldi, Cappelluti and Marsiglio.** [Off-Fermi surface cancellation effects in spin-Hall conductivity of a two-dimensional Rashba electron gas](https://doi.org/10.1103/PhysRevB.73.081303). *Physical Review B* **73**, 081303(R) (2006). [arXiv:cond-mat/0512210](https://arxiv.org/abs/cond-mat/0512210).
  - **Basis and significance:** Eqs. (5)–(6) separate bare charge-current vertex evₓ from ladder dressing and motivate symmetrized spin current.
  - **Scope and assumptions:** Vertex cancellation depends on Rashba kinematics, disorder and limits; bare and dressed operators are not interchangeable.

### Quantum statistics, Fock spaces and quantum information

- **Eduard Johan van Dongen.** [On the theory of one-dimensional spin 1/2 systems](https://www.ilorentz.org/IL-publications/dissertations/sources/vanDongen_1976.pdf#page=53). PhD thesis, [Leiden University](https://ilorentz.org/history/proefschriften/Leiden_recent_theses.html) (1976).
  - **Basis and significance:** Chapter I, Eq. (3.15) uses the upper-triangular two-field contractions, without an endpoint-symmetry hypothesis. Eqs. (8.10)–(8.12) contract the first fermionic operator with a later partner. A partner at position `j + 2` in the one-based list passes `j` intervening operators, giving `(−1)^j` without reordering the remaining slots.
  - **Scope and assumptions:** The combinatorial proof assumes the first-pair recurrence and that the remaining list is admissible after deletion. It does not establish Wick factorization for arbitrary interacting thermal states.

- **V. E. Tarasov.** [Fractional Heisenberg Equation](https://doi.org/10.1016/j.physleta.2008.01.037). *Phys. Lett. A* **372**, 2984–2988 (2008).
  - **Project use:** [§2, Eq. (1)](https://arxiv.org/pdf/0804.0586#page=3) gives the ordinary generator as `−L_H A = (i/ℏ)[H,A]`, fixing the sign in `QuantumTheory.ConservationLaw`.
  - **Scope:** Only the integer-order generator convention is used, not a fractional power of the derivation or a result on domains of unbounded operators.

- **Nachtergaele, Sims and Young.** [Quasi-Locality Bounds for Quantum Lattice Systems. Part I. Lieb-Robinson Bounds, Quasi-Local Maps, and Spectral Flow Automorphisms](https://doi.org/10.1063/1.5095769). [arXiv:1810.02428](https://arxiv.org/abs/1810.02428).
  - **Basis and significance:** Eqs. (2.12)–(2.13), (2.39)–(2.40) put later interactions on the left. Proposition 2.2(v) gives unitary evolution for self-adjoint generators on the interval; Eq. (2.51) gives the coupling derivative.
  - **Scope and assumptions:** The paper allows strong continuity for bounded interactions. The Lean Volterra and unitarity results for the interaction picture use operator-norm continuity on [0,t], not a domain theorem for the full unbounded Hamiltonian.

- **Marcos Kruczenski.** [Quantum Mechanics II lecture notes, §9.2](https://web.ics.purdue.edu/~markru/courses/QMII/qmii_lecv0c.pdf#page=65).
  - **Basis and significance:** Section 9.2, Eqs. (9.18)–(9.22), (9.28), gives −(i/ℏ)∫exp(i(Ef−Ei)t/ℏ)Vfi(t)dt and its squared norm as leading transition probability.
  - **Scope and assumptions:** The first coefficient is not exact evolution; a rate requires an additional spectral/time limit.

- **Hubbard.** [Electron correlations in narrow energy bands](https://doi.org/10.1098/rspa.1963.0204).
  - **Basis and significance:** [Eqs. (6), (10)](https://www.huy.dev/Hubbard-ProcRSocA-1963.pdf#page=7) separate the general four-index interaction from the on-site opposite-spin density product. In Eq. (10) the two spin orders each carry half the coefficient.
  - **Scope and assumptions:** Equal modes give a one-body term, not on-site opposite-spin repulsion. The term proportional to total number can be dropped as a constant in a fixed-number sector, not in a grand-canonical mixture.

- **Fresta, Porta and Schlein.** [Effective Dynamics of Extended Fermi Gases in the High-Density Regime](https://doi.org/10.1007/s00220-023-04677-x).
  - **Basis and significance:** [Section 3.1, before Lemma 3.1](https://arxiv.org/pdf/2204.07222#page=10), gives dΓ(J) as a sum over particles and, for an integral kernel, as the bilinear with creation at x and annihilation at y. Taking J=I counts particles.
  - **Scope and assumptions:** The finite matrix formula needs no continuum operator distributions. The algebraic lift alone supplies neither completed operator domains nor a high-density limit.

- **Dereziński.** [Introduction to Representations of the CCR and CAR](https://arxiv.org/abs/math-ph/0511030).
  - **Basis and significance:** Section 5.7, Theorems 17–18, gives the CAR and [dΓ(T),a†(v)]=a†(Tv). Sections 11–11.1, (95)–(96), normalize Γ(γ) by its trace, det(1+γ) for fermions.
  - **Scope and assumptions:** The commutator assumes bounded T; unbounded ladders need domains. Unlike dΓ, Γ is multiplicative. For γ≥0, normalizing Γ(γ) requires Tr γ<∞; only bosons also need ‖γ‖<1.

- **Bravyi and Kitaev.** [Fermionic quantum computation](https://arxiv.org/abs/quant-ph/0003137).
  - **Basis and significance:** Section 2, Eqs. (1)–(2), constructs fermionic occupations in a chosen mode order. Each creation/annihilation sign counts preceding occupied modes.
  - **Scope and assumptions:** The basis order is a representation choice; the CAR survive compatible basis changes.

- **K. Schönhammer.** [Quantum versus thermal fluctuations in the harmonic chain and experimental implications](https://doi.org/10.1119/1.4880096).
  - **Basis and significance:** [Eq. (18)](https://arxiv.org/pdf/2008.11005#page=3) cycles a rightmost annihilator to the front with factor `exp(−βℏω₀)`. Eqs. (19)–(22) use the commutator to reduce normally ordered moments.
  - **Scope and assumptions:** This single-oscillator calculation illustrates the sign of the thermal shift. It does not justify trace interchange without summability or supply the general finite Gibbs pairing criterion.

- **B. Andrei Bernevig.** [Statistical Mechanics, Week 5, Lecture 10: The Grand Canonical Ensemble and Occupation Sums](https://bernevig.lab.princeton.edu/teaching/phy511-week05.pdf#page=15). Princeton University, PHY 511.
  - **Basis and significance:** Eqs. (2), (9)–(12) give the fugacity, sector weights `pₙ = zⁿ Zₙ / Ξ` and the conditional canonical distribution. The first sum in [Eq. (35)](https://bernevig.lab.princeton.edu/teaching/phy511-week05.pdf#page=19) is the sector mean.
  - **Scope and assumptions:** The Lean sector mean requires both normalizability and a finite first moment. The fugacity derivatives are not used. The operator mixture converges in operator norm; the scalar identities do not assert trace-norm convergence.

- **Schönhammer.** [Deviations from Wick's theorem in the canonical ensemble](https://arxiv.org/abs/1707.05111).
  - **Basis and significance:** For annihilation, ΔE=−(εᵢ−μ) and q=exp(−βΔE). For an odd tail A, [Eqs. (25)–(28)](https://arxiv.org/pdf/1707.05111#page=3) give 1/(q−ζ) for ⟨A cᵢ⟩ and hence q/(q−ζ) for ⟨cᵢ A⟩, multiplying ⟨cᵢ A − ζ A cᵢ⟩ (ζ = −1 for fermions, +1 for bosons).
  - **Scope and assumptions:** The rotation uses the free grand-canonical trace. At fixed N the occupations need not factorize.

- **Tsutsui and Kita.** [Quantum Correlations of Ideal Bose and Fermi Gases in the Canonical Ensemble](https://arxiv.org/abs/1610.03617).
  - **Basis and significance:** [Eqs. (4)–(7)](https://arxiv.org/pdf/1610.03617#page=2) give the fixed-number one-mode occupation and recover the partition recurrence by summing occupations. Eq. (8) and Appendix A recover grand-canonical factorization by fugacity weighting.
  - **Scope and assumptions:** The free canonical sector is distinct from the grand-canonical ensemble. The finite-mode recurrence does not need a positive mode gap; the grand-canonical series needs convergence and nonzero normalization.

- **H.-J. Schmidt and J. Schnack.** [Partition functions and symmetric polynomials](https://doi.org/10.1119/1.1412643).
  - **Basis and significance:** [Eqs. (28)–(31)](https://arxiv.org/pdf/cond-mat/0104293#page=7) identify the finite-mode bosonic partition with the complete homogeneous symmetric polynomial in the mode weights. Its power sums are the one-particle partitions at integer multiples of β.
  - **Scope and assumptions:** Ideal gas with finitely many modes in the implemented recurrence; an infinite-mode evaluation has separate convergence requirements.

- **M. Holthaus, E. Kalinowski and K. Kirsten.** [Condensate Fluctuations in Trapped Bose Gases: Canonical vs. Microcanonical Ensemble](https://doi.org/10.1006/aphy.1998.5852).
  - **Basis and significance:** [Eqs. (4)–(6)](https://arxiv.org/pdf/cond-mat/9804171#page=4) impose the sharp-N constraint on the excited particle count and use n₀ = N − Nₑₓ, so their canonical variances coincide.
  - **Scope and assumptions:** This concerns the fixed-number ideal gas, not independent grand-canonical occupations. The Lean one-mode mean and partition recurrence do not establish a fluctuation law.

- **Dierckx, Fannes and Pogorzelska.** [Fermionic Quasi-free States and Maps in Information Theory](https://arxiv.org/abs/0709.1061).
  - **Basis and significance:** Section 4, k=1, identifies ⟨cᵢ†cⱼ⟩=Qⱼᵢ. Contracting a one-body observable gives Tr(AQ). For k=2, CAR reordering and disconnected subtraction leave the particle and hole factors Q and I−Q. Section 4.1, Proposition 4 gives the von Neumann entropy as a sum of binary entropies over the eigenvalues of Q.
  - **Scope and assumptions:** For fermionic quasi-free states 0≤Q≤I; a general higher-point state is not determined by Q.

- **Netz.** [Approach to equilibrium and nonequilibrium stationary distributions of interacting many-particle systems that are coupled to different heat baths](https://doi.org/10.1103/PhysRevE.101.022120).
  - **Basis and significance:** [Eq. (69)](https://arxiv.org/pdf/2009.07544#page=9) defines equilibrium free entropy as the Massieu function −F/T, distinct from the entropy S of a Gibbs state.
  - **Scope and assumptions:** This is a terminology distinction, not a derivation of fermionic mode statistics or a nonequilibrium extension of the grand-canonical entropy theorem.

- **I. Klich.** [An Elementary Derivation of Levitov’s Formula](https://doi.org/10.1007/978-94-010-0089-5_19) (2003).
  - **Basis and significance:** [§2, Eqs. (8), (11)](https://arxiv.org/pdf/cond-mat/0209642#page=3) with ξ=1 give the bosonic reciprocal determinant. For a diagonal free kernel it is the product of the mode partition sums.
  - **Scope and assumptions:** Finite one-particle dimension, not a finite Fock cutoff. The diagonal specialization requires each exp(−βεᵢ)<1; it does not prove a general transport counting formula.

- **Lewin, Nam and Rougerie.** [Derivation of nonlinear Gibbs measures from many-body quantum mechanics](https://arxiv.org/abs/1410.0335).
  - **Basis and significance:** [Eq. (2.7)](https://arxiv.org/pdf/1410.0335#page=10) controls the trace of the reduced density by total-number moments, with the binomial convention `Tr Γ⁽ᵏ⁾ = ⟨N.choose k⟩`. In the two-body case this differs by a factor of two from the bare normal-ordered same-mode coefficient `nᵢ(nᵢ − 1)` when all particles occupy that mode. Lemma 2.1, (2.9)–(2.10), and Appendix A factor the free Gibbs state by mode.
  - **Scope and assumptions:** The free-state formula assumes positive one-particle energies and a trace-class heat operator. Finite ladder words need polynomial bounds; these do not justify summing an infinite interaction series.

- **Fröhlich, Knowles, Schlein and Sohinger.** [Gibbs Measures of Nonlinear Schrödinger Equations as Limits of Many-Body Quantum States in Dimensions d ≤ 3](https://doi.org/10.1007/s00220-017-2994-7).
  - **Basis and significance:** [Eqs. (2.10)–(2.13)](https://arxiv.org/pdf/1605.07095#page=22) give nested time integrals with sign (−1)ᵐ and opposite free-evolution exponents for creators and annihilators, with mode energy λₖ/τ.
  - **Scope and assumptions:** Only the order and conjugation conventions are compared. Algebraic evolution and fixed-order trace ratios do not imply the paper’s continuum limit or control the interacting remainder.

- **Robinson.** [Creator-annihilator domains and the number operator](https://arxiv.org/abs/1204.0712) (2012).
  - **Basis and significance:** Theorem 1 and proof bound creation and annihilation on fixed-number sectors by √(N+1) and √N, motivating number-operator domains and strong cutoffs.
  - **Scope and assumptions:** For nonempty bosonic mode space the cutoff complement has norm one even as it converges strongly to zero.

- **König and Hucht.** [Newton series expansion of bosonic operator functions](https://arxiv.org/abs/2008.11139).
  - **Basis and significance:** [§2.3, Eqs. (2.8)–(2.9)](https://arxiv.org/pdf/2008.11139#page=4) give `(a†)^r a^r` as a falling factorial of the mode number, including zero below occupation `r`. Eq. (2.10) uses it for the Newton series. Section 3.1, Eqs. (3.1)–(3.2), instead give the Holstein–Primakoff realization and its spin commutators.
  - **Scope and assumptions:** Infinite expansions of unbounded operators need convergence and domain control.

- **Granath, Sabashvili, Strand and Östlund.** [Discretized Thermal Green's Functions](https://arxiv.org/abs/1103.3516).
  - **Basis and significance:** [Page 3, immediately before Eq. (1)](https://arxiv.org/pdf/1103.3516#page=3), gives the free fermion propagator on both open time branches and sets its value at zero to their average. With the annihilator first and the conventional overall minus sign, right minus left is −1 for one mode.
  - **Scope and assumptions:** Their dispersion includes the chemical potential. Evolution with H rather than H−μN changes the exponential away from contact, not the contact jump. The finite-mode result does not require a discrete time grid or a Fourier reconstruction.

- **Sasagawa and Tanaka.** [Spectral Functions at finite temperature and chemical potential](https://arxiv.org/abs/1105.1423).
  - **Basis and significance:** Eqs. (4), (14)–(15), (25) distinguish evolution under H−μN from H. With τ=it, the H propagator carries exp(−μΔτ) relative to the H−μN propagator.
  - **Scope and assumptions:** With grand-canonical weights, the two opposite phases cancel for a neutral bilinear bubble, not for a single charged line. The symmetric equal-time prescription is a separate convention.

- **Kugler, Lee and von Delft.** [Multipoint correlation functions: spectral representation and numerical evaluation](https://arxiv.org/abs/2101.00707).
  - **Basis and significance:** Eqs. (17), (32)–(34) organize multipoint correlators by strict time order and attach a minus sign to each transposition of two odd fields.
  - **Scope and assumptions:** An even composite does not pick up that sign but need not commute. The time-sector expansion does not fix the pointwise equal-time prescription.

- **Ruskai.** [Inequalities for Quantum Entropy: A Review with Conditions for Equality](https://arxiv.org/abs/quant-ph/0205064).
  - **Basis and significance:** Section 3.1, Theorem 3, Eq. (16), gives Klein's inequality and equality conditions, motivating strict convexity in the Gibbs entropy argument.
  - **Scope and assumptions:** Logarithms at zero need support conventions; the matrix inequality is not automatically a scalar inequality.

- **Jakšić, Ogata, Pautrat and Pillet.** [Entropic Fluctuations in Quantum Statistical Mechanics](https://web.ma.utexas.edu/mp_arc/c/11/11-99.pdf#page=43).
  - **Basis and significance:** Section 2.5, Theorem 2.8(2), Eq. (2.16), identifies the Gibbs state as the unique maximizer of entropy plus expectation of self-adjoint A. A=−βH gives canonical free-energy variation.
  - **Scope and assumptions:** Finite Gibbs variation does not settle infinite-volume equilibrium or divergent partition sums.

- **M. E. Shirokov.** [Entropic characteristics of subsets of states](https://arxiv.org/abs/quant-ph/0510073) (2005).
  - **Basis and significance:** The proof of [Proposition 1a, Eqs. (8)–(10)](https://arxiv.org/pdf/quant-ph/0510073#page=9) uses finite spectral truncations and their normalized Gibbs weights.
  - **Scope and assumptions:** Shirokov varies the multiplier to match an energy constraint. Our diagonal free-energy argument instead fixes β > 0: summability gives a sharp lower bound, while attainment also requires finite absolute mean energy.

- **Facchi, Ferro, Marmo and Pascazio.** [Defining quantumness via the Jordan product](https://arxiv.org/abs/1309.4635).
  - **Basis and significance:** Section 2, Eqs. (6), (13), (14), relates the associator of A∘B=(AB+BA)/2 to a double commutator, with the paper's i/2-scaled Lie bracket.
  - **Scope and assumptions:** The product is not associative in general; the double-commutator coefficient depends on bracket normalization.

- **Ciaglia et al.** [Differential Geometric Aspects of Parametric Estimation Theory for States on Finite-Dimensional C*-Algebras](https://pmc.ncbi.nlm.nih.gov/articles/PMC7712486/).
  - **Basis and significance:** Section 2 defines a finite-dimensional C*-algebra state as a positive normalized linear functional; density matrices realize it on matrix algebras.
  - **Scope and assumptions:** An arbitrary linear functional, even normalized, is not a state without positivity.

- **Haapasalo and Pellonpää.** [Optimal quantum observables](https://arxiv.org/abs/1705.03636).
  - **Basis and significance:** Section 5, Definition 6, describes observable coarse-graining as classical postprocessing of outcome probabilities, combining positive effects using stochastic weights.
  - **Scope and assumptions:** Normalization is essential for effects to sum to identity; arbitrary linear combinations are not observables.

- **Gudder.** [Coarse-Graining of Observables](https://arxiv.org/abs/2109.07019).
  - **Basis and significance:** Lemmas 1.3–1.4 describe deterministic relabeling by preimages. [Lemma 2.1](https://arxiv.org/pdf/2109.07019#page=10) uses uniqueness of a POVM from its distributions in all states.
  - **Scope and assumptions:** The [Lean proof](architecture/quantum-density-theory.md#identifying-measurements) shows that pure inputs suffice. This determines event effects, not an instrument.

- **Watrous.** [The Theory of Quantum Information](https://cs.uwaterloo.ca/~watrous/TQI/TQI.double.pdf).
  - **Basis and significance:** Section 2.3, Proposition 2.40 and Eq. (2.238), provides finite-dimensional operator-calculus conventions for quantum information. The mathematical identities, not a transport model, are relevant.
  - **Scope and assumptions:** Finite-dimensional operator statements need separate extensions to arbitrary trace-class operators.

- **Lüders.** [Concerning the state-change due to the measurement process (1951), translation by K. A. Kirkpatrick](https://arxiv.org/pdf/quant-ph/0403007#page=2), §2, Eqs. (1)–(3).
  A sharp spectral outcome is an eigenvalue and its projection, which can have rank greater than one; an orthonormal eigenbasis refines these projections before equal labels are merged. The repository's PVM probabilities and means use this distinction without assuming the state-update rule (7).

- **Preskill.** [Quantum Information, Chapter 2](https://www.preskill.caltech.edu/ph219/chap2_15.pdf).
  - **Basis and significance:** Chapter 2, §2.3, Eq. (2.68), expresses density operators as orthogonal spectral mixtures with nonnegative weights summing to one.
  - **Scope and assumptions:** General ensemble decompositions are not unique; orthogonality is a spectral representation property.

- **Arovas.** [Lecture Notes on Thermodynamics and Statistical Mechanics, Chapter 5](https://courses.physics.ucsd.edu/2025/Spring/physics210a/LECTURES/CH05.pdf).
  - **Basis and significance:** Chapter 5, §5.2.1, obtains ideal Bose/Fermi occupations from H−μN. The Fermi weight is 1/(exp(β(ε−μ))+1), while Bose occupation has a minus sign and positive-gap requirement.
  - **Scope and assumptions:** These are ideal-gas grand-canonical occupations, not arbitrary interacting distributions or particle-normalized expectations.

- **Tong.** [Statistical Physics](https://www.damtp.cam.ac.uk/user/tong/statphys/sp.pdf).
  - **Basis and significance:** Eq. (1.36) fixes F=−kBT log Z=−β⁻¹ log Z at β>0, matching Gibbs variation.
  - **Scope and assumptions:** The grand potential uses H−μN and the grand partition sum; β=0 or divergent Z needs separate handling.

- [Quantum Statistics, Chapter 4](https://www.nhn.ou.edu/~milton/p5163/chap4.pdf).
  - **Basis and significance:** Chapter 4, Eqs. (4.28), (4.30), (4.32)–(4.37), distinguishes Heisenberg observable and density evolution. Their trace pairing agrees with opposite commutator signs.
  - **Scope and assumptions:** Stationary density differs from conserved observable; invariance of a single expectation implies neither commutation relation.

- [Second Quantization of Identical Bosons](https://web2.ph.utexas.edu/~vadim/Classes/2022f/bosons.pdf).
  - **Basis and significance:** Eqs. (37)–(38) order a two-body interaction as a†α a†β aδ aγ. Ordered-pair summation places a factor 1/2 in the coefficient convention.
  - **Scope and assumptions:** An arbitrary quartic sum need not represent a symmetric potential; self-adjointness and domains are additional.

### Combinatorics, diagrams and mathematical foundations

- **Louis Comtet.** *Advanced Combinatorics: The Art of Finite and Infinite Expansions*. Reidel (1974), §3.3.
  - **Basis and significance:** Section 3.3 relates B(n,k) to sums over k-block partitions with products of block weights. Coefficient multiplicities count unordered blocks.
  - **Scope and assumptions:** Ordinary and exponential Bell polynomials differ by factorial normalizations.

- **Encyclopedia of Mathematics.** [Bell polynomial](https://encyclopediaofmath.org/wiki/Bell_polynomial).
  - **Basis and significance:** The partial exponential Bell polynomial organizes partitions by block number and size, supplying coefficients of exponential generating-series composition.
  - **Scope and assumptions:** Use exponential normalization when comparing to partition-based cumulants.

- **Eric W. Weisstein.** [Partial Bell Polynomial](https://mathworld.wolfram.com/PartialBellPolynomial.html), MathWorld.
  - **Basis and significance:** The multiplicity formula is n! Σ∏(x_j/j!)^m_j/m_j! over Σm_j=k and Σjm_j=n, matching the weighted set-partition sum.
  - **Scope and assumptions:** Ordinary generating functions change the factorials; this algebraic identity needs no convergence assumption.

- **Peter McCullagh and John Kolassa.** [Cumulants](https://www.scholarpedia.org/article/Cumulants), *Scholarpedia* (2009).
  - **Basis and significance:** Moment–cumulant inversion sums products over blocks; the inverse uses the partition-lattice Möbius function.
  - **Scope and assumptions:** Finite polynomial identities do not require probability; existence of moments is additional in applications.

- **Philippe Flajolet and Robert Sedgewick.** [Analytic Combinatorics](https://ac.cs.princeton.edu/home/). Cambridge University Press (2009), Chapter II.
  - **Basis and significance:** Chapter II gives labelled SET constructions including the empty component set, with generating series exp(C). The formal logarithm extracts connected objects.
  - **Scope and assumptions:** Connected objects must have positive size to define the normalized formal logarithm/exponential.

- **F. Huber.** [Positive maps and trace polynomials from the symmetric group](https://doi.org/10.1063/5.0028856). *J. Math. Phys.* **62**, 022203 (2021).
  - **Project use:** The full trace in [Eq. (30), following Corollary 3](https://arxiv.org/pdf/2002.12887v2#page=9), factors over permutation cycles. For one cycle and identical matrix factors it is a trace of a matrix power, as in the assignment-summed cycle kernel.
  - **Scope:** Physical indices in the sum may repeat. Counting the distinct full cycles on the abstract labels is a separate combinatorial factor.

- **S. Mano.** [Partition structure and the A-hypergeometric distribution associated with the rational normal curve](https://doi.org/10.1214/17-EJS1361). *Electron. J. Stat.* **11**, 4452–4487 (2017).
  - **Project use:** [Proposition 2.3](https://arxiv.org/pdf/1607.03569v4#page=4) gives the partial Bell recurrence: joining a distinguished label to `i` others contributes the block weight indexed by `i + 1`.
  - **Scope:** The project's partition decomposition is finite counting. It requires neither a probability distribution on partitions nor the paper's sampling theory.

- **T. Kyle Petersen and Bridget Eileen Tenner.** [The depth of a permutation](https://arxiv.org/abs/1202.4765). *Journal of Combinatorics* **6** (2015).
  - **Basis and significance:** Section 3, p. 155, identifies transposition reflection length with n minus the number of cycles, including singleton fixed points.
  - **Scope and assumptions:** Reflection length differs from adjacent-transposition inversion length and permutation depth.

- **A. Bonfiglioli and J. Katriel.** [Generating q-Commutator Identities and the q-BCH Formula](https://doi.org/10.1155/2016/9598409). *Adv. Math. Phys.* **2016**, 9598409 (2016).
  - **Project use:** The definition preceding Eq. (4), restated in Eq. (17), uses the order `ab − qba` in the `QCommutator` module.
  - **Scope:** The project's finite product-exchange identities are algebraic. They do not require a convergent q-BCH expansion or a quantum-group representation.

- **Brian C. Hall.** [Lie Groups, Lie Algebras, and Representations: An Elementary Introduction](https://arxiv.org/abs/math-ph/0005032).
  - **Basis and significance:** The differential of a Lie representation intertwines brackets, and exponentiation recovers the generated one-parameter subgroup.
  - **Scope and assumptions:** Finite-dimensional Lie theory is not an unrestricted theorem about unbounded generators.

- **Eric W. Weisstein.** [Graph Bridge](https://mathworld.wolfram.com/GraphBridge.html), MathWorld.
  - **Basis and significance:** A bridge is an edge whose deletion disconnects its endpoints, motivating single-propagator reducibility tests.
  - **Scope and assumptions:** Parallel propagators must be retained; deleting a projected simple edge can erase several lines.

- **PlanetMath.** [(p,q)-shuffle](https://planetmath.org/pqshuffle).
  - **Basis and significance:** A (p,q)-shuffle preserves order within two consecutive blocks, giving a combinatorial domain for interleaving ordered insertions.
  - **Scope and assumptions:** Inverse-permutation and sign conventions must match the chosen index transport.

- **Graph theory lecture notes.** [Lemma 2.1.3](https://mathweb.ucsd.edu/~jverstra/342.pdf#page=8).
  - **Basis and significance:** Handshaking on one side of a cut gives Σdegrees=2·internal edges+crossing edges, fixing cut parity.
  - **Scope and assumptions:** Original incidence multiplicities, including parallel edges and loops, matter.

- **Angus Alexander.** [Topological Levinson's theorem via index pairings and spectral flow](https://angusalexander.me/pdf/thesis.pdf). PhD thesis, University of Wollongong (2024), Cor. 2.2.13.
  - **Basis and significance:** Cor. 2.2.13, Eqs. (2.19)–(2.20), supplies a two-dimensional free-resolvent Fourier kernel, whose prefactor depends on sign and normalization.
  - **Scope and assumptions:** The spectral half-plane and radial domain matter; an arbitrary physical boundary limit is not established.

- **University of Chicago, STAT 244.** [Chapter 3, §3.8](https://www.stat.uchicago.edu/~stigler/Stat244/ch3withfigs.pdf#page=16).
  - **Basis and significance:** Section 3.8, Eqs. (3.32)–(3.33), expands scalar covariance as product average minus product of averages, motivating a weighted bilinear connected term.
  - **Scope and assumptions:** The usual centering formula needs normalized weights; positivity and sesquilinearity are separate.

- **Eric W. Weisstein.** [Companion Matrix](https://mathworld.wolfram.com/CompanionMatrix.html), MathWorld.
  - **Basis and significance:** The companion matrix of X²−kX+1 has trace k and determinant one, providing a coordinate normal-form candidate.
  - **Scope and assumptions:** The polynomial alone does not settle integral conjugacy or positive metric invariance.

- **Rota.** [On the Foundations of Combinatorial Theory I. Theory of Möbius Functions](https://webhomes.maths.ed.ac.uk/~v1ranick/papers/rota1.pdf).
  - **Basis and significance:** Section 3, Proposition 1, identifies the Möbius function as the incidence-algebra inverse of zeta. Uniqueness explains transport along interval isomorphisms.
  - **Scope and assumptions:** An arbitrary order embedding need not preserve intervals; finite inversion needs no analytic summability.

- **Speed.** [Cumulants and partition lattices](https://doi.org/10.1111/j.1467-842X.1983.tb00391.x).
  - **Basis and significance:** For a partition with k blocks the Möbius coefficient to the top is (−1)^(k−1)(k−1)!, yielding the ordinary joint-cumulant formula.
  - **Scope and assumptions:** Restricted partition families can have different incidence-algebra inverses.

- **V. P. Leonov and A. N. Shiryaev.** [On a Method of Calculation of Semi-Invariants](https://doi.org/10.1137/1104031). *Theory of Probability and Its Applications* **4** (1959), 319–329.
  - **Basis and significance:** The original product-cumulant formula keeps elementary partitions that connect the grouped variables.
  - **Scope and assumptions:** The classical product rule does not determine imaginary-time fermionic signs or justify interchanging composite operators.

- **Benoît Collins, James A. Mingo, Piotr Śniady and Roland Speicher.** [Second Order Freeness and Fluctuations of Random Matrices: III. Higher Order Freeness and Free Cumulants](https://arxiv.org/abs/math/0606431).
  - **Basis and significance:** [Section 3.4, Eqs. (9)–(11), pp. 16–18](https://arxiv.org/pdf/math/0606431#page=17), gives the classical join-to-top criterion and its two-product example. The example distinguishes the fourth elementary cumulant from the two crossed pair products.
  - **Scope and assumptions:** The example has classical, unsigned coefficients; the fermionic two-observable endpoint retains the repository's Koszul signs.

- **Arizmendi, Hasebe, Lehner and Vargas.** [Relations between cumulants in noncommutative probability](https://doi.org/10.1016/j.aim.2015.03.029).
  - **Basis and significance:** [Theorem 2.5, (2.3), (2.10) and item (1) after (2.12)](https://arxiv.org/pdf/1408.2977#page=6) relate classical cumulants over all set partitions to the logarithm of the normalized exponential generating function.
  - **Scope and assumptions:** This is not the free-cumulant transform. Connected weights must separately reproduce the moments on every finite label set.

- **Zwiernik.** [L-cumulants, L-cumulant embeddings and algebraic statistics](https://arxiv.org/abs/1011.1722).
  - **Basis and significance:** Condition (C3), pp. 21–22, identifies upper intervals with partitions of existing blocks. Inversion depends on block count, not element labels.
  - **Scope and assumptions:** Constrained partition posets need not have ordinary upper intervals.

- **Ardila.** [Algebraic and Geometric Methods in Enumerative Combinatorics](https://fardila.com/Clase/AC/algmethods.pdf).
  - **Basis and significance:** Section 4.7 decomposes [π,σ] into a product of partition lattices on π-blocks inside each σ-block, explaining factorized counts and Möbius coefficients.
  - **Scope and assumptions:** Requires π≤σ in ordinary refinement order, not an arbitrary product of partitions.

- **Sagan.** [Combinatorics: The Art of Counting](https://users.math.msu.edu/users/bsagan/Books/Aoc/GSM210.pdf).
  - **Basis and significance:** Section 2.2, Lemma 2.2.1 and Eq. (2.3), motivates finite counting through disjoint cases and indexed representatives.
  - **Scope and assumptions:** Labelled and unlabelled cardinalities differ without an orbit or equivalence argument.

- **Chen, Deng, Du, Stanley and Yan.** [Crossings and Nestings of Matchings and Partitions](https://arxiv.org/abs/math/0501230).
  - **Basis and significance:** The paper's crossing number is the largest family of mutually crossing arcs, clarifying its distinction from the pairwise crossing count for Wick signs.
  - **Scope and assumptions:** The two statistics have different values and recursions; the pairing sign uses unordered crossing pairs.

- **Eisenkölbl, Ishikawa and Zeng.** [A one-parameter generalization of Pfaffians](https://arxiv.org/abs/1311.6691).
  - **Basis and significance:** [Theorem 1](https://arxiv.org/pdf/1311.6691#page=2) weights a matching by `(−1)^cross(M) λ^(cross(M)+nest(M))`. At `λ = 1` only the crossing sign remains.
  - **Scope and assumptions:** The Lean exchange weight `ζ^cross(M)` does not count nestings. For example, the nested pairs (1,4), (2,3) have weight 1 in Lean and λ in the deformation.

- **Takahiro Mizusaki, Makito Oi and Noritaka Shimizu.** [Why does the sign problem occur in evaluating the overlap of HFB wave functions?](https://doi.org/10.1016/j.physletb.2018.02.012) *Physics Letters B* **779**, 237–243 (2018).
  - **Basis and significance:** [Eq. (A8)](https://arxiv.org/pdf/1711.00369#page=8) gives `(−1)^(n(n−1)/2) det C` for the Pfaffian of the skew block matrix with C in the upper right and zero diagonal blocks.
  - **Scope and assumptions:** This fixes the sign for grouped sides. For an arbitrary side order the Lean reduction keeps the listing sign separate from the exchange factor of each reversed pair.

- **K.-T. Chen.** [Iterated Integrals and Exponential Homomorphisms](https://doi.org/10.1112/plms/s3-4.1.502).
  - **Basis and significance:** Products of iterated integrals decompose into shuffles of ordered variables, motivating canonical interleavings.
  - **Scope and assumptions:** Noncommuting integrands retain product order and analytic identities require integrability; a finite bijection alone is combinatorial.

- **Stanley.** [Some remarks on sign-balanced and maj-balanced posets](https://arxiv.org/abs/math/0211113).
  - **Basis and significance:** Permutation sign is inversion parity. For order-preserving shuffles only cross-block inversions contribute.
  - **Scope and assumptions:** Counting both orientations of a position pair double counts; general q-weights need their own convention.

- **Tong.** [Quantum Field Theory, §3.7.1](https://www.damtp.cam.ac.uk/user/tong/qft/qfthtml/S3.html).
  - **Basis and significance:** Eq. (3.304) separates vacuum bubbles from diagrams in which each component meets an external leg. This is the support criterion for the vacuum-free factor.
  - **Scope and assumptions:** The scalar quartic example does not require all external legs to be mutually connected. The support bijection alone does not establish amplitude factorization or convergence.

- **Polyak.** [Feynman diagrams for pedestrians and mathematicians](https://arxiv.org/abs/math/0406251).
  - **Basis and significance:** Sections 2.6–2.8 distinguish pairing from incidence, retain tadpoles and parallel lines (Fig. 1b), and characterize non-vacuum diagrams by the presence of an ordered leg in each component.
  - **Scope and assumptions:** The examples in §§2.6–2.7 are cubic and §2.8 permits other internal valences. A simple graph records connectivity, not the paired legs needed for amplitudes and symmetry factors.

- **Kaufmann and Ward.** [Feynman Categories](https://arxiv.org/abs/1312.1269).
  - **Basis and significance:** Appendix A.1.1 and Remark A.3 describe flags, incidence and labelled disjoint unions, motivating components that retain external labels.
  - **Scope and assumptions:** The categorical framework is broader than finite pairing graphs; no categorical equivalence follows from the definitions.

- **Lin and Lindsey.** [Bold Feynman diagrams and the Luttinger–Ward formalism, Part I](https://math.berkeley.edu/~linlin/publications/BoldDiagram_Part1.pdf).
  - **Basis and significance:** Part I, Definition 3.16, tests one-particle irreducibility by deleting one propagator line of a truncated diagram.
  - **Scope and assumptions:** External-leg and vacuum-component conventions depend on diagram class; edge deletion alone does not prove Dyson resummation.

- **C. D. White.** [An Introduction to Webs](https://arxiv.org/abs/1507.02167).
  - **Basis and significance:** [Section 3, Eqs. (33)–(35)](https://arxiv.org/pdf/1507.02167#page=17) identify the logarithm as the term linear in the number of independent replicas.
  - **Scope and assumptions:** The source discusses abelian exponentiation, not thermal Wick amplitudes. At fixed order the labelled diagram argument uses a polynomial, without analytic continuation.

- **Laenen, Magnea, Stavenga and White.** [On next-to-eikonal exponentiation](https://arxiv.org/abs/1007.0624).
  - **Basis and significance:** Eqs. (15)–(17) assign N^k independent replica labels to k components. Grouping assignments by nonempty fibers yields Stirling numbers and falling factorials.
  - **Scope and assumptions:** Scalar commuting counts differ from non-Abelian replica ordering and analytic continuation in replica number.

- **Effros and Popa.** [Feynman Diagrams and Wick Products Associated with q-Fock spaces](https://arxiv.org/abs/math/0303045).
  - **Basis and significance:** Section 2 and Corollary 2.2 weight pairings by crossing-dependent q in q-Fock Wick expansions. q=−1 yields the ordinary fermionic crossing sign.
  - **Scope and assumptions:** This is a q-Gaussian construction, not an interacting-state Wick theorem.

- **Stembridge.** [Nonintersecting paths, Pfaffians, and plane partitions](https://www.mat.univie.ac.at/~kratt/bedlewo/stemb-nonint.pdf).
  - **Basis and significance:** Section 2, p. 102, determines matching sign by crossing edge pairs, giving the combinatorial origin of Pfaffian signs.
  - **Scope and assumptions:** A linear endpoint order is essential; maximal crossing families are not the sign statistic.

- **Etingof.** [Geometry and Quantum Field Theory, MIT 18.238, week 3](https://ocw.mit.edu/courses/18-238-geometry-and-quantum-field-theory-spring-2023/mit18_238_s23_week03.pdf).
  - **Basis and significance:** Section 3.5, Theorem 3.11, obtains connected vacuum diagrams from log(Z/Z₀), using exponential organization of disconnected diagrams.
  - **Scope and assumptions:** Formal power series need normalized constant term and factorized component weights; analytic convergence is separate.

- **Nayak.** [Quantum Condensed Matter Physics](https://muellergroup.lassp.cornell.edu/Basic_Training_Spring_2013/Field_Theory_files/nayak_notes.pdf).
  - **Basis and significance:** Eqs. (4.28)–(4.30) describe disconnected-component factorization, explaining why connected diagrams enter log Z.
  - **Scope and assumptions:** Factorization of the specified weight is a prerequisite, not a consequence of disconnectedness for arbitrary weights.

- **Diestel.** [Graph Theory, 3rd ed. (2005)](https://bpb-us-w2.wpmucdn.com/u.osu.edu/dist/0/72768/files/2020/02/Reinhard_Diestel2005III.pdf).
  - **Basis and significance:** Sections 1.3–1.4 distinguish walks, paths, components and bridges, supporting component decomposition and deletion tests.
  - **Scope and assumptions:** Physical parallel lines require multigraph or half-edge semantics.

- **Spielman.** [Spectral and Algebraic Graph Theory](https://cs-www.cs.yale.edu/homes/spielman/sagt/sagt.pdf).
  - **Basis and significance:** Section 3.1 and Theorem 5.5.1 express graph Laplacian forms by weighted edge differences; the periodic ring is a cycle specialization.
  - **Scope and assumptions:** Nonnegative weights give positivity; oriented hopping and complex phases require Hermiticity checks.

- **Vignat and Bhatnagar.** [An extension of Wick's theorem](https://arxiv.org/abs/0709.1999).
  - **Basis and significance:** Section 3 gives even uniform-sphere moments as pairings with prefactor 1/[n(n+2)…(n+2m−2)]. In 3D the fourth moment is (δijδkl+δikδjl+δilδjk)/15.
  - **Scope and assumptions:** The fixed-radius rotationally invariant measure is essential; anisotropic Fermi surfaces do not obey the same formula.

- **NIST.** [Digital Library of Mathematical Functions](https://dlmf.nist.gov/).
  - **Basis and significance:** Sections 5.4, 10.4, 10.8, 10.9 give harmonic-number/Bessel series, reflection and angular integral formulas; §26.8 gives x^n=ΣS(n,k)(x)_k.
  - [§1.15(v), Eqs. (1.15.33)–(1.15.35)](https://dlmf.nist.gov/1.15#v) give the real-line Poisson kernel, its mass, and its exterior concentration. The Lean Lorentzian is half this kernel; its limiting mass in a fixed positive symmetric window is π.
  - [Eq. (10.5.2)](https://dlmf.nist.gov/10.5.E2) fixes the positive sign of J₁Y₀−J₀Y₁=2/(πs) for s>0 in the crossed-X moment.
  - [§10.6(i)](https://dlmf.nist.gov/10.6#i) gives the adjacent-order derivatives used for the annular Ψ identity.
    The small-argument [J₀/Y₀](https://dlmf.nist.gov/10.7.E1) and [Y₁](https://dlmf.nist.gov/10.7.E4) behaviors and large-argument
    [J](https://dlmf.nist.gov/10.17.E3) and [Y](https://dlmf.nist.gov/10.17.E4) quadratures supply independent endpoint data, not an identity for a finite-regulator crossed trace.
  - **Scope and assumptions:** Branches, domains, factorial normalizations and analytic convergence must match.

- **M. H. Stone.** [On One-Parameter Unitary Groups in Hilbert Space](https://doi.org/10.2307/1968538), *Annals of Mathematics* **33** (1932), 643–648.
  - **Basis and significance:** Theorem B (p. 644) identifies the unique self-adjoint operator of a continuous unitary group. Theorem D (p. 647) identifies its domain by strong differentiability at zero and the derivative there as `iH` for Stone's positive-exponent convention.
  - **Scope and assumptions:** Reversing the sign of time changes the derivative sign; an arbitrary differentiable path is not a unitary group. The abstract Heisenberg commutator is a different algebraic construction.

- **David Tong.** [Lectures on the Quantum Hall Effect](https://arxiv.org/abs/1606.06687).
  - **Basis and significance:** [§1.4, Eq. (1.14)](https://www.damtp.cam.ac.uk/user/tong/qhe/one.pdf#page=18) distinguishes canonical momentum `p` from mechanical momentum `π = p + eA` for charge `-e`. The project's `π_A = -iℏ∂ₓ - qA` uses an explicit charge `q`.
  - **Scope and assumptions:** The one-dimensional pointwise implementation supplies the derivatives needed to compose `π_A` with itself; it does not assert a magnetic Hamiltonian domain, self-adjointness, or Landau quantization.

- **Soumyashant Nayak.** [The Douglas lemma for von Neumann algebras and some applications](https://arxiv.org/abs/1707.04378v2), *Advances in Operator Theory* **6**, 47 (2021).
  - **Basis and significance:** [Corollary 2.2, p. 5](https://arxiv.org/pdf/1707.04378v2#page=5)
    specifies the polar partial isometry by the initial and final projections onto the closed ranges of `|T|` and `T` (closures of their images).
  - **Scope and assumptions:** The Lean theorem is for bounded endomorphisms of a complex Hilbert space.
    It does not claim that the polar factor belongs to a specified von Neumann subalgebra.

- **Teschl.** [Mathematical Methods in Quantum Mechanics](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe.pdf).
  - **Basis and significance:** Section 2.2 defines D(AB)={x∈D(B):Bx∈D(A)} and adjoints by Hilbert pairing, motivating explicit domain membership for compositions.
    Eqs. (3.18) and (3.33) identify the norm and cyclic L² representative of a spectral multiplier applied to a vector.
  - **Scope and assumptions:** Products and sums may fail to be densely defined or self-adjoint; adjoint rules can be inclusions.
    The heat proof uses only continuous real functions of the bounded positive resolvent. Its heat multiplier vanishes only at zero on the nonnegative axis, preserving the kernel.

- **Teschl.** [Ordinary Differential Equations and Dynamical Systems](https://www.mat.univie.ac.at/~gerald/ftp/book-ode/ode.pdf).
  - **Basis and significance:** Section 3.1 gives the exponential solution of a constant-coefficient scalar linear ODE. Lipschitz uniqueness identifies a differentiable orbit with this solution.
  - **Scope and assumptions:** The bounded scalar argument does not establish existence/uniqueness for arbitrary unbounded generators.

- **Nonnenmacher and Léautaud.** [Introduction to Spectral Theory](https://leautaud.perso.math.cnrs.fr/files/spectral-theory-2026.pdf). Paris-Saclay lecture notes (2026).
  - **Basis and significance:** Eq. (4.3.9) relates the closed span of the range to the adjoint kernel. Proposition 5.7.1 recovers domain eigenvectors and multiplicities from a compact resolvent.
  - **Scope and assumptions:** The Lean construction takes a real shift below a form lower bound. Compactness yields a basis, not convergence of the heat trace.

- **Winter.** [Tight uniform continuity bounds for quantum entropies: conditional entropy, relative entropy distance and energy constraints](https://arxiv.org/abs/1507.07775).
  - **Basis and significance:** Section IV, Gibbs Hypothesis, asks for a finite partition function at every positive inverse temperature.
  - **Scope and assumptions:** Summability at a single temperature is weaker. A Hilbert–Schmidt lower resolvent is a sufficient condition here, not an assumption of Winter's entropy bounds.

- **Engel and Nagel.** [One-Parameter Semigroups for Linear Evolution Equations](https://www.math.uni-tuebingen.de/de/forschung/agfa/members/engel-nagel_one-parameter-semigroups.pdf).
  - **Basis and significance:** Proposition I.5.3(c) extends convergence to the identity from a dense set using local uniform boundedness; Theorem I.3.7 identifies the operator-norm continuous case with a bounded generator. Definition II.1.2 specifies the generator by the strong right derivative at the origin on its exact domain. Sections II.1.9–II.1.10 give the Laplace-transform resolvent for Re z above the semigroup growth bound, with shifted generator A−zI.
  - **Scope and assumptions:** The convergence in Proposition I.5.3 is on each vector, not in operator norm. At the spectral boundary the Laplace integral may diverge; unbounded generators need domain and strong integration control.

- **Neeb.** [Operator Algebras](https://www.math.fau.de/wp-content/uploads/2024/01/opalg.pdf).
  - **Basis and significance:** Appendix A.3.1, Lemma A.17 and Proposition A.19, provides operator-algebra product and adjoint identities in the appropriate algebra.
  - **Scope and assumptions:** Bounded identities cannot be applied to unbounded products without domain checks.

- **Garcia, Prodan and Putinar.** [Mathematical and physical aspects of complex symmetric operators](https://arxiv.org/abs/1404.1304).
  - **Basis and significance:** Section 2.1, Definition 2.1, defines conjugation as an antilinear isometric involution. Polarization gives the inner-product relation for complex-symmetric operators.
  - **Scope and assumptions:** A general antilinear operator need not be isometric or involutive.

- **Uhlmann.** [Anti- (Conjugate) Linearity](https://arxiv.org/abs/1507.06545).
  - **Basis and significance:** Section 4, Eqs. (112), (114)–(115), (118), distinguishes antilinear adjoints and compositions; two antilinear maps compose to a complex-linear map.
  - **Scope and assumptions:** Inner-product linearity conventions affect adjoints; unbounded cases require domains.

- **Kriegl.** [Lecture notes (2008), §1.5, Testing with functionals](https://www.mat.univie.ac.at/~kriegl/Skripten/2008SSa.pdf).
  - **Basis and significance:** Section 1.5 motivates scalarwise regularity through tests by continuous linear functionals, separating weak and strong differentiation.
  - **Scope and assumptions:** A selected family may not separate points; upgrading scalarwise regularity requires further hypotheses.

- [General weak topologies and duality, §VI.1](https://www.karlin.mff.cuni.cz/~kalenda/data/fa116e-6.pdf).
  - **Basis and significance:** Section VI.1 defines weak topology through evaluations of a specified dual pairing.
  - **Scope and assumptions:** Different duals may yield different topologies; weak convergence does not generally imply norm convergence.

- **Kobayashi et al.** [Information geometry of dynamics on graphs and hypergraphs](https://doi.org/10.1007/s41884-023-00125-w).
  - **Basis and significance:** Section 3.3 distinguishes vertex and edge variables in graph/hypergraph dynamics, motivating incidence-based balance formulations.
  - **Scope and assumptions:** Incidence identities do not determine constitutive currents, dynamics or metric.

- [Calculus, Gauge Theory and Noncommutative Worlds](https://doi.org/10.3390/sym14030430).
  - **Basis and significance:** Eq. (17) treats commutation with a fixed element as a derivation: [A,BC]=[A,B]C+B[A,C], the product rule for commutator evolution.
  - **Scope and assumptions:** This algebraic identity assumes no particular Hamiltonian, differentiability or bounded operator realization.

### Crystallography, lattice models and magnetism

- **O. Anosova, V. Kurlin, and M. Senechal.** [The importance of definitions in crystallography](https://journals.iucr.org/m/issues/2024/04/00/gq5017/). *IUCrJ* **11**, 453–463 (2024), §2, Definition 4.
  - **Scope:** The paper distinguishes an ideal periodic set of atomic centers from the same geometry with atomic attributes. The repository's primitive `AtomicConfiguration` retains site labels without presupposing periodicity, and its geometric symmetries preserve the labels.

- [From symmetry operations to dimensional restrictions: a mathematical formalization of unit-cell constraints for the seven crystal systems in crystallography](https://journals.iucr.org/j/issues/2026/01/00/dv5028/). *Journal of Applied Crystallography* (2026).
  - **Basis and significance:** Metric invariance AᵀGA=G expresses preservation of lengths and angles in lattice coordinates and motivates cell constraints.
  - **Scope and assumptions:** An invariant metric alone does not classify space groups; integrality and dimension matter.

- **Michael Baake and John A. G. Roberts.** [Reversing symmetry group of Gl(2, Z) and PGl(2, Z) matrices](https://web.maths.unsw.edu.au/~jagr/BR97.pdf). *Journal of Physics A* **30**, 1549–1573 (1997).
  - **Basis and significance:** Lemma 4 and Eq. (17) classify integral trace-zero determinant-minus-one involutions up to conjugacy, distinguishing cases invisible to real diagonalization.
  - **Scope and assumptions:** Eigenvalues ±1 do not determine an integral normal form.

- **S. D. Galbraith.** [Mathematics of Public Key Cryptography, v2.0, §17.1](https://www.math.auckland.ac.nz/~sgal018/crypto-book/ch17.pdf#page=2).
  - **Basis and significance:** Definition 17.1.1, Eq. (17.1) and Lemma 17.1.4 relate minimization over integer shears to the Euclidean inequalities 2|G₀₁| ≤ G₀₀ ≤ G₁₁.
  - **Scope and assumptions:** Rank two; either sign of G₀₁ is allowed. The inequalities do not choose an oriented basis or break ties.

- **Magma Handbook.** [Reduction of Matrices and Lattices](https://docs.magma-maths.org/v2.30-1/LatticesQuadraticForms/Lattices/reduction.html).
  - **Basis and significance:** Lattice reduction uses unimodular integer basis changes to improve a Gram matrix without changing the lattice.
  - **Scope and assumptions:** An algorithm description does not prove termination for a chosen measure and rounding convention.

- [Gauss Lattice Reduction in Two Dimensions](https://www.lattices.io/guides/gauss-reduction).
  - **Basis and significance:** Two-dimensional Gauss reduction subtracts a nearest integer multiple of the shorter vector and swaps when needed, targeting 2|G₀₁|≤G₀₀≤G₁₁.
  - **Scope and assumptions:** Ties and equal lengths require explicit conventions for termination or uniqueness claims.

- **KU Leuven COSIC.** [Lattice reduction](https://www.esat.kuleuven.be/cosic/blog/lattice-reduction/).
  - **Basis and significance:** Nearest-integer size reduction preserves the integral span while reducing an off-diagonal Gram entry.
  - **Scope and assumptions:** Reduced bases may be nonunique; higher-dimensional LLL guarantees differ from two-dimensional Gauss reduction.

- [CP2 skyrmions and skyrmion crystals in realistic quantum magnets](https://doi.org/10.1038/s41467-023-39232-8). *Nature Communications* **14**, 3626 (2023).
  - **Basis and significance:** The CP² spin-1 description includes dipolar and quadrupolar degrees of freedom, motivating traceless symmetric multipoles distinct from vector spin.
  - **Scope and assumptions:** A local spin identity does not establish continuum skyrmion textures or material dynamics.

- **C. Kittel.** [Introduction to Solid State Physics, 8th ed.](https://www.wiley.com/en-us/Introduction%2Bto%2BSolid%2BState%2BPhysics-p-9780471415268).
  - **Basis and significance:** Chapter 2, Eqs. (13)–(15): reciprocal primitive vectors with bᵢ·aⱼ = 2πδᵢⱼ and their integer span.
  - **Scope and assumptions:** The three-dimensional cross-product formula fixes the convention. The normalized dual pairing does not require three dimensions.

- **R. Queiroz and A. Stern.** [Selection rules for quasiparticle interference with internal nonsymmorphic symmetries](https://arxiv.org/abs/1712.09316).
  - **Basis and significance:** The first factor in [Eq. (5)](https://arxiv.org/pdf/1712.09316#page=2) identifies momenta whose positive translation phases agree on lattice vectors.
  - **Scope and assumptions:** This condition alone gives neither the fractional-translation constraint of the second factor nor a selection rule for probe intensities.

- **Ashcroft and Mermin.** [Solid State Physics (1976), Chapter 5](https://www.eg.bucknell.edu/~phys310/experiments/xray/ASHCROFT.pdf).
  - **Basis and significance:** Chapter 5, Eqs. (5.1)–(5.2), defines reciprocal vectors by exp(iG·R)=1, hence G·R∈2πℤ for every direct lattice vector.
  - **Scope and assumptions:** Crystallographic unit pairing uses ℤ instead; the 2π factor must be explicit.

- **IUCr.** [International Tables for Crystallography, Vol. A](https://it.iucr.org/Ac/ch1o3v0001/sec1o3o2o5/).
  - **Basis and significance:** Sections 1.3.2.5 and 1.3.3 distinguish reciprocal pairing, point-group linear parts and translations. Two-dimensional integral rotation traces are −2,−1,0,1,2.
  - **Scope and assumptions:** These traces concern determinant-one rotations, not arbitrary matrices; site stabilizers need not recover nonsymmorphic linear parts.

- **IUCr.** [Metric tensor and symmetry operations in crystallography](https://www.iucr.org/what-we-do/education/pamphlets/metric-tensor-and-symmetry-operations-in-crystallography).
  - **Basis and significance:** The metric-tensor pamphlet identifies the basis Gram matrix G and symmetry condition AᵀGA=G, separating coordinate actions from Euclidean isometries.
  - **Scope and assumptions:** Integrality requires lattice preservation, not generic real orthogonality.

- **Janssen et al.** [IUCr nomenclature report, Part II, Acta Cryst. A58 (2002)](https://doi.org/10.1107/S010876730201379X).
  - **Basis and significance:** Section 2 distinguishes arithmetic holohedry, the integral metric-preserving automorphism group, from its geometric representation.
  - **Scope and assumptions:** A primitive basis change conjugates the matrix group over the integers. Abstract isomorphism does not determine its integral conjugacy class.

- **Bright, Cooper and Kurlin.** [Geographic style maps for two-dimensional lattices](https://doi.org/10.1107/S2053273322010075).
  - **Basis and significance:** Definition 2.1 and §3 use non-acute reduced bases and cell parameters to classify 2D lattices, motivating explicit Gram inequalities.
  - **Scope and assumptions:** Cross-term sign and boundary identifications matter; symmetric cells can have nonunique bases.

- **Kurlin.** [Mathematics of 2-dimensional lattices](https://arxiv.org/abs/2201.05150).
  - **Basis and significance:** Example 3.2 and Lemma 3.3 connect mirror symmetry with zero or repeated root products. Section 6 (p. 32) distinguishes the two rectangular lattice types within one point-group family.
  - **Scope and assumptions:** The metric criteria use reduced bases. The integral conjugacy test via reduction modulo two is a separate argument.

- [Involutions of the general linear group GL₂ over a subring of the field Q (2019)](https://geodesic.mathdoc.fr/item/VTGU_2019_62_a1/).
  - **Basis and significance:** Integral involutions may share real eigenvalues but differ in integral conjugacy, motivating parity invariants and tracking the integral basis.
  - **Scope and assumptions:** The source concerns GL₂ over subrings of Q; other rings or dimensions require separate arguments.

- **Kannan.** [Algorithmic geometry of numbers (1987)](https://cs-www.cs.yale.edu/homes/kannan/Papers/annualreviews.pdf).
  - **Basis and significance:** Section 2.5 uses unimodular basis transformations and size reduction. In 2D, subtracting nearest integer multiples reduces the inner product.
  - **Scope and assumptions:** Complexity and termination depend on arithmetic and algorithm, not geometric improvement alone.

- **TU Delft.** [Open Solid State Notes: X-ray solutions](https://solidstate.quantumtinkerer.tudelft.nl/10_xray_solutions/).
  - **Basis and significance:** The first Brillouin zone is the reciprocal-lattice Wigner–Seitz cell, defined by points no farther from the origin than any other reciprocal vector.
  - **Scope and assumptions:** Boundary ties require an extra convention to select unique representatives.

- **Liu, Xiong and Wang.** [Projected Holstein-Primakoff boson representation of quantum spins for spin wave theory](https://arxiv.org/abs/2509.26607).
  - **Basis and significance:** Eqs. (6)–(7) count exchange bonds once and fix the Fourier convention. Projected Holstein–Primakoff distinguishes exact occupation-restricted spin products from quadratic bosons.
  - **Scope and assumptions:** An exact one-magnon identity does not make the many-magnon truncation exact; J and bond conventions affect dispersion.

- **Littlejohn.** [Physics 221A, Notes 12: Spin rotations](https://bohr.physics.berkeley.edu/classes/221/notes/spinrot.pdf).
  - **Basis and significance:** Notes 12, Eq. (52), gives U_z(θ)=diag(exp(−iθ/2),exp(iθ/2)), with determinant one, fixing spinor half-angle and SU(2) cover conventions.
  - **Scope and assumptions:** A 2π rotation is −I on a spinor, but identity on spatial vectors.

- **Karbach and Müller.** [Introduction to the Bethe ansatz I](https://arxiv.org/abs/cond-mat/9809162).
  - **Basis and significance:** Eq. (1) and Eq. (7) fix the periodic Heisenberg Hamiltonian and one-spin-flip construction, motivating exchange and bond normalization.
  - **Scope and assumptions:** The J sign/factor depends on convention; the one-magnon sector does not solve all interacting sectors.

- **Karbach, Hu and Müller.** [Introduction to the Bethe ansatz II](https://arxiv.org/abs/cond-mat/9809163).
  - **Basis and significance:** The second Bethe-ansatz tutorial continues the multi-magnon construction, where scattering phases replace independent one-particle waves.
  - **Scope and assumptions:** Periodic quantization and interactions are model-specific; quadratic free magnons do not reproduce every Bethe state.

## Lean / Mathlib resources

(To be filled)
