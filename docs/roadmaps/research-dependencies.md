# Research dependencies and implementation priorities

See [status](../roadmap.md) and [target IDs](../../docs-site/roadmap.json). Each row describes one route.

## Independent routes and acceptance criteria

| Route | Next result | Required inputs | Not required |
| --- | --- | --- | --- |
| [Analytic correlations](linked-cluster-theorem.md#analytic-thermal-insertion-traces) (R044) | Identify the normalized connected correlation of two neutral fermion bilinears near zero coupling | Free-partition-weighted trace identity for ordered times, one-observable moments and a nonvanishing interacting partition function | General charged-field insertions, connected sources (R021) or infinite volume |
| [Two-point self-energy](linked-cluster-theorem.md#two-point-series-and-self-energy) (R037) | Derive the bridge-component chain, factor its amplitudes and amputate | Formal connected expansion (R020), internal cut criterion (R037), propagator inverses | Analytic higher-point sources, continuum disorder or DC limit |
| [Scalar scattering](scattering-theory.md) (R049) | Normalize sinc² and derive the long-time continuum rate | Conditional approximate identity; integrable density continuous at resonance | SCBA, collision equation or diffusion pole |
| [Kinetic conductivity](transport.md#collision-and-relaxation-time-boundary) (R052) | Derive the shell equation from disorder dynamics or a projected Kubo vertex | Controlled on-shell reduction matching the measure, kernel and current mode | General SCBA or a diffusion pole |
| [Conserving diffusion](impurity-vertex-correction.md#conservation-bridge) (R047 → R048) | Isolate the finite-momentum charge mode and control its frequency dependence and residue | Matched self-energy and vertex, Ward constraint, limiting estimates | Postulated Boltzmann equation or general determinant |
| [Microscopic conductivity](transport.md#open-targets) (R031 → R032) | Account for RA, same-side, sea and contact terms before ordered limits | Regularized response and normalization (R029); exact or controlled disorder data (R030/R047) for disordered systems | Diffuson for a clean benchmark |
| [Exchange spin pumping](../architecture/linear-response.md#continuum-exchange-driven-spin-current-response) (R050) | Match the interface kernel to the nonreal resolvent, then compute the driven current | L² source equation; local current, exchange drive, equilibrium and dynamics for response | Interacting Fock space (R043) for the kernel, full spin waves (R004) or device ISHE |
| [Orbital relaxation](orbital-relaxation.md) (R034) | Derive the Bloch model and, independently, the spherical degree-two collision eigenvalue | [Local orbitals](atomic-orbitals.md), compression and hopping (R001/R046) for the model; rotationally invariant measure and kernel for collisions | Crystal classification (R045) or completed Fourier theory for finite-support identities |
| [Topological transport](transport.md#clean-tknn-target) (R051) | Construct the occupied projector and relate its 2D curvature integral to transport | Smooth periodic finite-band Hamiltonian with a Fermi gap; oriented Brillouin cell and response formula for transport | Global smooth eigenvectors, material-derived basis or disorder |
| [Spin waves](spin-waves.md) (R004) | Compute magnetization reduction or solve the linearized Gilbert equation | SW4: add a gap to the quadratic ring (R003) and use free Gibbs theory (R040) at β > 0. SW5: specify macroscopic dynamics before SW6 | Microscopic Gilbert derivation or SW4 before SW5 |
| [Unbounded Gibbs theory](operator-algebra.md) (R013) | Prove the finite-energy Gibbs variational principle for noncommuting densities | Lower-bounded self-adjoint Hamiltonian, trace-class heat and energy control; a Hilbert–Schmidt lower resolvent suffices for heat summability | Interacting Fock theory or Fredholm determinants |
| [Fredholm determinants](fredholm-determinant.md) (R025–R027) | Prove diagonal invertibility equivalence; choose a general construction | Trace ideal estimates and route-specific approximation, spectral or exterior-power results | Trace-norm completeness for all constructions |

## Planar Bravais types

Two full planar lattices have the same Bravais type exactly when their intrinsic
point groups are conjugate over the integers in any primitive bases. This
[classification](../../LeanCondensedMatter/Crystal/LatticePointGroup/PlanarStabilizer.lean)
concerns the action on the lattice, not isometry of the two metrics. A
[species-labeled motif](../../LeanCondensedMatter/Crystal/Classification.lean)
can break lattice symmetries.

In a [Gauss-reduced primitive basis](../../LeanCondensedMatter/Crystal/LatticePointGroup/PlanarReduction.lean),
write the Gram matrix as `G = [[a,b],[b,c]]`, with `0 < a ≤ c` and
`t = 2|b| ≤ a`. An [integral reflection](../../LeanCondensedMatter/Math/LinearAlgebra/Matrix/PlanarGram.lean)
exists exactly when `t = 0`, `a = c` or `t = a`.

The five reduced-metric types exhaust discrete rank-two lattices without overlap:

| Reduced metric | t = 0 | 0 < t < a | t = a |
| --- | --- | --- | --- |
| a < c | Primitive rectangular | Oblique | Centered rectangular |
| a = c | Square | Centered rectangular | Hexagonal |

The diagonal entries are the squared successive minima. Unimodular congruence
preserves them and the determinant, hence also `t`. The lattice generated by
`(2,0)` and `(1,2)` has `(a,t,c) = (4,4,5)`, on the centered shear edge.

Mathlib supplies basis changes, Gram matrices and conjugation. To determine
the full [integral stabilizer](../../LeanCondensedMatter/Crystal/LatticePointGroup/Gram.lean)
`{A ∈ GL₂(ℤ) : AᵀGA = G}`, the planar proof restricts the first column to the
shortest lines. After choosing `b ≥ 0`, these are the first axis, also the second
when `a = c`, and their difference only at the hexagonal corner. The line
stabilizer and its cosets give orders 2 (oblique), 4 (both rectangles), 8
(square) and 12 (hexagonal).

Both centered regions give the same integral action: `[[1,0],[1,1]]`
conjugates the shear reflection `[[1,1],[0,-1]]` to the axis swap. This swap
acts nontrivially modulo two, whereas every primitive rectangular symmetry
acts trivially. The two order-four groups are therefore not integrally conjugate.
[Space groups](../adr/0017-crystal-from-atomic-configurations.md) and
three-dimensional lattices are separate classification problems.

## Ordering and priority

1. **Near term:** normalization (R044/R049), chains (R037), interface matching (R050).
2. **Model comparisons:** kinetic/Kubo (R052/R031), diffusion (R047/R048), orbital relaxation (R034).
3. **Analysis:** bulk/DC (R032), heat operators (R013), interacting Fock theory (R043), determinants (R027).

Measurement instruments (R008), crystal classification (R045), projector geometry
(R051) and macroscopic magnetism (R004) can proceed independently. The finite
[Rashba nonvanishing proof](spin-hall.md) (R033) needs neither disorder nor a device limit.

## Shared targets and abstraction gates

- Normalized moments of all orders (R044) do not by themselves give a connected
  source functional (R021) or self-energy (R037).
- A homogeneous Ward identity gives neither diffusion nor conductivity by itself.
- For metallic Massive Dirac, the [scaled longitudinal Born–Dyson limit](transport.md#proved-model-specific-checkpoints)
  matches Born-RTA at weak disorder and fixed cutoff enclosing the Fermi circle
  (R052). The exact disorder-averaged Kubo comparison remains open.
- Spin Hall and orbital models need their own currents and kernels. The circle's
  first harmonic cannot replace a spherical degree-two mode (R034).
- Adopt a [candidate structure](unifying-structures.md) only for a named result
  and consumer. Check pinned Mathlib and the exchange, cumulant, resolvent,
  shuffle and Peierls APIs first.
