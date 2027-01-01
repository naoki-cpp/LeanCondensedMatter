# Research dependencies and implementation priorities

See [status](../roadmap.md) and [target IDs](../../docs-site/roadmap.json). Each row describes one route.

## Independent routes and acceptance criteria

| Route | Next result | Required inputs | Not required |
| --- | --- | --- | --- |
| [Analytic correlations](linked-cluster-theorem.md#analytic-thermal-insertion-traces) (R044) | Identify normalized moments of charged fermion fields near zero coupling | Ordered trace identity with the chemical-potential factors and a nonzero free partition function | Connected sources (R021) or infinite volume |
| [Two-point self-energy](linked-cluster-theorem.md#two-point-series-and-self-energy) (R037) | Derive the bridge-component chain, factor its amplitudes and amputate | Formal connected expansion (R020), internal cut criterion (R037), propagator inverses | Analytic higher-point sources, continuum disorder or DC limit |
| [Scalar scattering](scattering-theory.md) (R049) | Derive the long-time continuum rate | Normalized approximate identity, integrable density continuous at resonance | SCBA, collision equation or diffusion pole |
| [Kinetic conductivity](transport.md#collision-and-relaxation-time-boundary) (R052) | Derive the shell equation from disorder dynamics or a projected Kubo vertex | Controlled on-shell reduction matching the measure, kernel and current mode | General SCBA or a diffusion pole |
| [Conserving diffusion](impurity-vertex-correction.md#conservation-bridge) (R047 → R048) | Isolate the finite-momentum charge mode and control its frequency dependence and residue | Matched self-energy and vertex, Ward constraint, limiting estimates | Postulated Boltzmann equation or general determinant |
| [Microscopic conductivity](transport.md#open-targets) (R031 → R032) | Account for RA, same-side, sea and contact terms before ordered limits | Regularized response and normalization (R029); exact or controlled disorder data (R030/R047) for disordered systems | Diffuson for a clean benchmark |
| [Exchange spin pumping](../architecture/linear-response.md#continuum-exchange-driven-spin-current-response) (R050) | Match the interface kernel to the nonreal resolvent, then compute the driven current | L² source equation; local current, exchange drive, equilibrium and dynamics for response | Interacting Fock space (R043) for the kernel, full spin waves (R004) or device ISHE |
| [Orbital relaxation](orbital-relaxation.md) (R034) | Derive the Bloch model and the physical collision kernel, then control discarded modes on the relaxation timescale | [Local orbitals](atomic-orbitals.md), compression and hopping (R001/R046) for the model; elastic on-shell measure for the proved zonal eigenvalue formulas | Crystal classification (R045) or completed Fourier theory for finite-support identities |
| [Topological transport](transport.md#clean-tknn-target) (R051) | Construct the smooth periodic occupied projector for the proved TKNN theorem | Smooth periodic finite-band Hamiltonian and a Fermi gap | Global smooth eigenvectors, material-derived basis or disorder |
| [Spin waves](spin-waves.md) (R004) | Compute magnetization reduction or solve the linearized Gilbert equation | SW4: add a gap to the quadratic ring (R003) and use free Gibbs theory (R040) at β > 0. SW5: specify macroscopic dynamics before SW6 | Microscopic Gilbert derivation or SW4 before SW5 |
| [Unbounded Gibbs theory](operator-algebra.md) (R013) | Prove the finite-energy Gibbs variational principle for noncommuting densities | Lower-bounded self-adjoint Hamiltonian, trace-class heat and energy control; a Hilbert–Schmidt lower resolvent suffices for heat summability | Interacting Fock theory or Fredholm determinants |
| [Fredholm determinants](fredholm-determinant.md) (R025–R027) | Prove diagonal invertibility equivalence; choose a general construction | Trace ideal estimates and route-specific approximation, spectral or exterior-power results | Trace-norm completeness for all constructions |

## Issue review by research target

The [roadmap](../roadmap.md) records proved statements and open goals.
Use the linked issues for acceptance criteria and implementation history.
A review of a proved result need not reopen its proof.

| Issue | Target | Review or next result |
| --- | --- | --- |
| [#2552](https://github.com/naoki-cpp/LeanCondensedMatter/issues/2552) | R013 | The heat operator is constructed. Identify a non-heat multiplier that needs more than the continuous lower-resolvent calculus before extending it. |
| [#2554](https://github.com/naoki-cpp/LeanCondensedMatter/issues/2554) | R013 | Check the original trace and partition-series criteria against the compact-resolvent counting theorem. Finite-energy Gibbs minimization is separate. |
| [#6305](https://github.com/naoki-cpp/LeanCondensedMatter/issues/6305) | R020 | Check the ordered subset and grouped graph identities against the acceptance tests, including ties. Analytic convergence belongs to R044. |
| [#7348](https://github.com/naoki-cpp/LeanCondensedMatter/issues/7348) | R020, R037 | Explore separation rank for diagram sums independently of the connected graph identity. |
| [#6378](https://github.com/naoki-cpp/LeanCondensedMatter/issues/6378) | R055 | Derive the finite-slice fermionic trace identity before taking a continuum limit. |
| [#2532](https://github.com/naoki-cpp/LeanCondensedMatter/issues/2532) | R033 | Connect the reversed-force identity to the electric source. The reference-matrix certificate still needs a Lean proof for the rectangle. |
| [#3360](https://github.com/naoki-cpp/LeanCondensedMatter/issues/3360) | R034 | Derive the physical scattering kernel and bound the discarded angular dynamics beyond the two-mode model. |
| [#5076](https://github.com/naoki-cpp/LeanCondensedMatter/issues/5076) | R045 | Check the explicit lattice example against the proved integral-conjugacy classification. Three-dimensional classification is separate. |
| [#4659](https://github.com/naoki-cpp/LeanCondensedMatter/issues/4659) | R047, R048, R052 | Obtain a charge pole with controlled residue and compare its diffusion coefficient with kinetic transport. |
| [#4206](https://github.com/naoki-cpp/LeanCondensedMatter/issues/4206) | R057 | Check the antiunitary proof and the nonzero magnetic triangle against the finite-time acceptance criteria. |
| [#5082](https://github.com/naoki-cpp/LeanCondensedMatter/issues/5082) | R057 | Review the hopping-preserving point-group action and quarter-turn constraints separately from reversal. |
| [#2836](https://github.com/naoki-cpp/LeanCondensedMatter/issues/2836) | R059, R051 | Compare the QWZ current-vertex limit and the time-reversed block cancellation with the requested benchmark. The general TKNN proof uses a different two-band example. |
| [#8222](https://github.com/naoki-cpp/LeanCondensedMatter/issues/8222) | R060 | Check that radial and Fourier identities are independent of the Born cutoff while damping estimates retain their model hypotheses. |
| [#2391](https://github.com/naoki-cpp/LeanCondensedMatter/issues/2391) | R061 | Control the extended-state scaling regimes across densities beyond the conditional single-circle limit. |
| [#2395](https://github.com/naoki-cpp/LeanCondensedMatter/issues/2395) | R061 | Derive activation-law inputs from localized hopping and triad statistics. |
| [#2235](https://github.com/naoki-cpp/LeanCondensedMatter/issues/2235) | R056 | Reconcile compiled uses, assumptions and audit evidence. |
| [#6251](https://github.com/naoki-cpp/LeanCondensedMatter/issues/6251) | R056 | Review terminology in its mathematical and physical context separately from automated checks. |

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

1. **Near term:** charged insertions (R044), scattering normalization (R049), chains (R037), interface matching (R050).
2. **Model comparisons:** kinetic/Kubo (R052/R031), diffusion (R047/R048), orbital relaxation (R034).
3. **Analysis:** bulk/DC (R032), finite-energy Gibbs minimization (R013), interacting Fock theory (R043), determinants (R027).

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
