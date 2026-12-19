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
  - **Caveat:** The conventional I/II integrals are not the overlap-free surface/sea int