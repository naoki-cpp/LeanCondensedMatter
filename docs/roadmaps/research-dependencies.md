# Research dependencies and implementation priorities

Use the [roadmap](../roadmap.md) for status and the [target index](../../docs-site/roadmap.json)
for IDs. Each row lists inputs for one route, not prerequisites for every route to that target.

## Independent routes and acceptance criteria

| Route | Next result | Required inputs | Not required |
| --- | --- | --- | --- |
| [Analytic correlations](linked-cluster-theorem.md#analytic-thermal-insertion-traces) (R044) | Match the fermionic two-insertion integrand to the ordered trace and normalize near zero coupling | Measurability, local bounds, the signed trace identity for strictly ordered interaction times and a locally nonzero partition function | A connected source functional (R021) or infinite-volume Gibbs theory |
| [Two-point self-energy](linked-cluster-theorem.md#arbitrary-finite-external-insertions-and-source-cumulants) (R037) | Factor the formal connected series into a chain of 1PI components and amputate | Connected expansion (R020/R037), bridge decomposition and suitable propagator inverses | Analytic higher-point sources, continuum disorder or a DC limit |
| [Scalar scattering](scattering-theory.md) (R049) | Prove unit mass of the sinc² profile and derive the continuum long-time rate | Conditional approximate-identity theorem and an integrable density continuous at resonance | SCBA, a collision equation or a diffusion pole |
| [Kinetic conductivity](transport.md#collision-and-relaxation-time-boundary) (R052) | Derive the shell equation from disorder dynamics or a projected Kubo vertex | Matching measure, collision kernel and current mode; controlled on-shell reduction | A general SCBA solution or diffusion pole |
| [Conserving diffusion](impurity-vertex-correction.md#conservation-bridge) (R047 → R048) | Isolate the charge mode at finite momentum and frequency; control its eigenvalue and residue | Matched self-energy and vertex, Ward constraint and limiting estimates | A postulated Boltzmann equation or a general Fredholm determinant |
| [Microscopic conductivity](transport.md#open-targets) (R031 → R032) | Account for RA, same-side, sea and contact terms before taking ordered limits | Regularized response and normalization (R029); for disorder, exact data or a controlled approximation (R030/R047) | A diffuson for a clean benchmark |
| [Exchange spin pumping](../architecture/linear-response.md#continuum-exchange-driven-spin-current-response) (R050) | Construct and match the interface kernel, then compute the driven current | Nonreal resolvent; for the response, local current, exchange drive, equilibrium and dynamics | Interacting Fock theory (R043) for the one-particle kernel, full spin waves (R004) or a device ISHE model |
| [Orbital relaxation](orbital-relaxation.md) (R034) | Derive the Bloch model and, independently, the degree-two collision eigenvalue on the sphere | [Local orbitals](atomic-orbitals.md), compression and hopping (R001/R046) for the model; rotationally invariant measure and kernel for the collision theorem | Full crystal classification (R045) or a completed Fourier transform for finite-support identities |
| [Topological transport](transport.md#proved-model-specific-checkpoints) (R051) | Construct a smooth occupied projector and identify the curvature integral | A smooth periodic Hamiltonian family with a spectral gap | A global smooth eigenvector, material-derived basis or disorder for the clean theorem |
| [Spin waves](spin-waves.md) (R004) | Derive the free-magnon magnetization reduction or solve the linearized Gilbert response | Add a positive gap to the quadratic model (R003) and use free Gibbs theory (R040) at β > 0 for SW4; specify a macroscopic equation for SW5, then SW6 | A microscopic derivation of Gilbert dynamics or completion of SW4 before SW5 |
| [Unbounded Gibbs theory](operator-algebra.md) (R013) | Construct the heat operator for β > 0 and prove a trace-class criterion | A self-adjoint Hamiltonian bounded below, spectral or semigroup calculus and separate summability estimates for normalization (R005/R012) | Interacting Fock theory or a Fredholm determinant |
| [Fredholm determinants](fredholm-determinant.md) (R025–R027) | Prove diagonal invertibility equivalence; select a general construction | Trace ideal estimates and the approximation, spectral or exterior-power results that construction uses | Trace-norm completeness as a prerequisite for every construction |

## Ordering and priority

1. **Near-term targets:** two-point normalization (R044), formal chain
   factorization (R037), sinc² normalization (R049) and interface matching (R050).
2. **Model comparisons:** kinetic and Kubo response (R052, R031), disorder
   and diffusion (R047/R048), orbital compression and angular scattering (R034).
3. **Analytic extensions:** ordered bulk/DC limits (R032), unbounded heat
   operators (R013), interacting Fock domains and convergence (R043), and
   general determinants (R027).

This order is advisory. Measurement instruments (R008), crystal classification
(R045), projector geometry (R051) and macroscopic magnetism (R004) can proceed
independently. The finite nonzero [Rashba benchmark](spin-hall.md) (R033) need not wait
for the disorder or device limits.

## Shared targets and abstraction gates

- Normalized moments of all orders (R044) are inputs to the analytic connected source
  functional (R021), not a proof of it or of the self-energy identity (R037).
- A homogeneous Ward identity alone gives neither a diffusion coefficient
  nor a conductivity. Spin Hall and orbital models must identify their own
  currents and kernels; the circle's first harmonic (R052) cannot replace
  a degree-two spherical mode (R034).
- Adopt a [candidate structure](unifying-structures.md) only for a named
  result and consumer. Check pinned Mathlib and the existing exchange,
  cumulant, resolvent, shuffle and Peierls APIs before adding a representation.
