# Research dependencies and implementation priorities

The [repository roadmap](../roadmap.md) is the status index; its target IDs
identify the endpoints below. The topic roadmaps own exact statements,
hypotheses and proved/open status. This note records scheduling and mathematical
dependencies, not a second status registry or an import graph. An arrow from
one target to another means that a **specific result** is needed for the stated
route, not that every milestone of the predecessor must be finished.

## Independent routes and acceptance criteria

| Route | Next concrete endpoint | Required result or input | Not a prerequisite |
| --- | --- | --- | --- |
| Analytic thermal correlations (R044 → R021) | Identify the two-insertion time-ordered coefficient with the interval convolution and normalize locally at zero coupling | Finite-configuration analytic traces, ordered sectors, partition-function nonvanishing and correct fermionic signs (R036, R037) | Arbitrary-order source algebra or infinite-volume Gibbs theory |
| Two-point self-energy (R037) | Factor the formal connected two-point series into its bridge chain, then amputate under stated propagator hypotheses | Existing external diagram selection and connected decomposition (R020, R037) | Full analytic higher-point source functional (R021), a disordered continuum or a DC limit |
| Scalar scattering (R049) | Prove the unit mass of the finite-time spectral profile and its continuum rate limit | Existing oscillatory integral and approximate-identity theorem; specified final-energy density | A collision operator, SCBA or a diffusion pole |
| Kinetic conductivity (R052) | Identify the supplied collision kernel and driven shell equation with microscopic disorder dynamics or a projected Kubo vertex equation | Matching scattering measure, kernel and current mode; a justified weak-disorder/on-shell reduction | Completion of R048 in every regime, or the entire general SCBA theory |
| Conserving diffusion (R047 → R048) | Construct a finite-momentum/frequency family, isolate the charge mode and control its singular eigenvalue and residue | Matching self-energy and vertex kernel, Ward constraint and stated limiting estimates | An independently assumed Boltzmann equation; the general Fredholm determinant |
| Microscopic conductivity (R031 → R032) | Control the full response including RA, same-side, sea and contact terms, then take the declared ordered limits | Appropriate regularized Kubo/Středa representation and normalization (R029); exact disorder data or controlled approximation (R030/R047) for a disorder calculation | Deriving every transport model or proving the general diffuson for a clean benchmark |
| Exchange spin pumping (R050) | Construct the interface resolvent kernel and verify its matching conditions; connect the selected current to an explicit drive and response | Nonreal interface resolvent, local spin transport and exchange vertex; a defined equilibrium/dynamics for the chosen response | Full spin-wave theory (R004), general interacting Fock theory (R043) for the one-particle interface kernel, or a device ISHE model |
| Orbital-to-band and relaxation (R001/R046 → R034) | Identify the physical compressed angular momentum and Bloch hopping model; derive the all-direction degree-two collision eigenvalue on a specified sphere | Local orbital basis and compression for a crystal-derived model; rotationally invariant measure and kernel for the independent collision theorem | Full Bravais/space-group classification (R045), completed Fourier decomposition for finite-support Bloch identities, or R052's two-dimensional first harmonic as a substitute for the three-dimensional theorem |
| Topological transport (R051) | Construct the occupied projector from a gapped Hamiltonian and prove smoothness; then identify the relevant curvature/integral invariant | Spectral gap and smooth periodic family on the selected momentum space | A global smooth eigenvector, a full material-derived orbital basis, or disorder transport for the clean geometric theorem |
| Spin waves (R004) | Prove a gapped free-magnon occupation/magnetization formula or solve the linearized macroscopic Gilbert response | SW3 for the microscopic branch; explicit macroscopic equation for SW5 and then SW6 | SW4 or a microscopic derivation of LLG for the independent SW5 model |
| Unbounded Gibbs (R013) | Construct a positive bounded heat operator from a specified semibounded self-adjoint operator and verify trace-class hypotheses | Domain-aware spectral or semigroup construction; existing density normalization (R005/R012) | Full interacting completed Fock theory, general Fredholm determinant, or a trace-class heat operator for every self-adjoint Hamiltonian |
| General Fredholm determinant (R025–R027) | First prove the diagonal invertibility criterion; choose an operator-level construction with explicit prerequisites | General trace ideal and its estimates; approximation or spectral/exterior-power results according to the construction | Trace-norm completeness as a universal prerequisite independent of construction |

## Ordering and priority

Prioritize short bridges with an existing theorem on both sides over broad
new abstractions. Within the present research lines, the following is a
suggested implementation order, not a mandatory serial schedule.

1. **Near-term bridges.** R044 two-point analytic normalization; R037 formal
   chain factorization; R049 spectral-profile normalization; R050 interface
   kernel and matching. These may proceed independently. Each has a
   concrete endpoint and existing infrastructure to reuse.
2. **Physical identifications.** R052 microscopic collision/vertex
   identification; R047/R048 controlled disorder and charge-mode limits;
   R031 full response comparison; R034 orbital compression and continuous
   angular collision theorem. Choose the smallest physical model that
   exposes the missing hypothesis. Do not require all these branches for
   every model.
3. **Broader analytic goals.** R032 ordered bulk/DC limits, R013 general
   heat-operator construction, R043 interacting completed Fock domains and
   convergence, and R027 general Fredholm construction. Move a prerequisite
   ahead when a concrete selected endpoint actually needs it.

R008 measurement instruments, R045 classification, the geometric part of
R051, and the macroscopic branch of R004 are independent research directions.
Their timing is driven by a concrete consumer or a deliberate research choice,
not by an artificial prerequisite chain. The finite nonzero Rashba benchmark
in R033 can be pursued before the disorder and device limits; those later
parts reuse R031/R032/R047 rather than reimplementing them.

## Shared targets and abstraction gates

- R021 owns the analytic connected source functional. R044 owns the analytic
  moment bridge; R037 owns the two-point self-energy identity. A separate
  multisource abstraction proposal is not a second implementation target.
- R047 owns disorder approximation and vertex control; R048 owns the
  diffusion pole; R052 owns kinetic transport identification; R031 and R032
  own physical response and its limits. Spin Hall and orbital relaxation
  specialize those results with their own currents and scattering kernels.
  The Ward constraint at zero momentum does not itself derive a collision
  equation, a diffusion coefficient, or a conductivity.
- R001 owns the local orbital representation and R046 the lattice/Fourier
  bridge. R034 owns the model-specific compression, Hamiltonian and
  relaxation endpoint; do not repeat generic crystal proofs there.
- The [candidate structures](unifying-structures.md) are conditional design
  experiments, not required stages. Graded operator algebra, contour
  ordering and projective symmetry require a concrete consumer not covered
  by the present API. Reuse the existing exchange scalar, formal source
  cumulants, resolvent algebra, ordered-simplex shuffle and Peierls derivative
  theorems where they already suffice. Do not introduce a new representation
  just to express a theorem already available.
- A proposed generalization should state a mathematical endpoint, name its
  actual consumers, survey the pinned Mathlib API, and identify what it
  replaces or enables. If a current result already suffices, use it rather
  than adding a parallel roadmap objective.

See the [linked-cluster roadmap](linked-cluster-theorem.md),
[scattering roadmap](scattering-theory.md), [transport roadmap](transport.md),
[impurity roadmap](impurity-vertex-correction.md),
[spin-pumping boundary](../architecture/linear-response.md#continuum-exchange-driven-spin-current-response),
[orbital relaxation roadmap](orbital-relaxation.md),
[atomic orbitals](atomic-orbitals.md), [spin waves](spin-waves.md),
[spin Hall roadmap](spin-hall.md), [operator analysis](operator-algebra.md)
and [Fredholm determinant](fredholm-determinant.md) for detailed assumptions.
