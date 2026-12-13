---
status: accepted
---

# Derive crystal structure from weak atomic configurations

Represent an atomic configuration only by its occupied sites and the species label on each site. Keep discreteness and periodicity separate from primitive data; derive translations, lattices, motifs, and crystallographic groups from the geometry. Use Mathlib's `Metric.IsSeparated` for uniform separation when needed. Local finiteness of a Euclidean point set means finite intersection with every compact set (equivalently every closed ball in a proper metric space); do not impose the stronger closed-ball condition on arbitrary metric spaces under that name. Physical bonds require a selected relation or model-dependent amplitudes, not merely all unordered distinct site pairs.

Define the full symmetry group as the intersection of the setwise stabilizers (`MulAction.stabilizer`) of the species-resolved occupied sets under ambient isometries, then derive the translation-vector subgroup as the inverse image under the ambient translation homomorphism (`Subgroup.comap`). The induced site action uses the restriction of this homomorphism to the configuration symmetry group. A periodic configuration has discrete translation vectors forming a full Mathlib `ℤ`-lattice and finitely many occupied-site orbits modulo translations. A finite motif and its site decomposition follow from the generic `AddAction.exists_finite_orbit_representatives` and `AddAction.exists_finite_orbit_normal_form` results in `Math/Combinatorics/OrbitRepresentatives.lean`; the motif is not canonical stored data.

Use the full species-preserving symmetry group as the space-symmetry group. The pure translations form a normal subgroup, and the quotient is canonically equivalent to the image of the linear-part homomorphism (the point group). Do not assume this group extension splits: the representation must allow nonsymmorphic symmetries.

Use the reciprocal pairing `(2π)⁻¹⟨G,R⟩` for the physical Bloch-phase convention. The Brillouin quotient is Mathlib's additive quotient directly; for a full reciprocal lattice in finite-dimensional real momentum space it is a torus. A chosen fundamental domain uses ordinary set integrals, with independence of the domain for periodic integrands supplied by `MeasureTheory.IsAddFundamentalDomain.setIntegral_eq`. Reuse Mathlib's affine/isometry, group-action, subgroup/quotient, and lattice structures. Add project-specific abstractions only when they carry mathematical content beyond those canonical structures.

Lattice geometry and atomic-configuration classification have separate owners. The intrinsic lattice point group is the setwise stabilizer of the integral submodule under ambient linear isometries (the Bravais group for a full Euclidean lattice). Its integral representation uses `LinearEquiv.ofSubmodules` after restriction of scalars; the configuration point-group representation is the restriction along subgroup inclusion.
[Gram matrices and lattice automorphisms](../../LeanCondensedMatter/Crystal/LatticePointGroup/Gram.lean),
and [planar basis reduction](../../LeanCondensedMatter/Crystal/LatticePointGroup/PlanarReduction.lean)
describe the lattice itself. The coordinate-only [planar Gram constraints](../../LeanCondensedMatter/Math/LinearAlgebra/Matrix/PlanarGram.lean)
belong to the matrix layer: both the general congruence identities and their reduced-metric
specializations concern symmetric matrices and integral changes of coordinates independently
of an atomic configuration or lattice point-group realization. [Classification](../../LeanCondensedMatter/Crystal/Classification.lean)
owns the configuration point group's integral representation and crystallographic restriction.
Import the owner needed by a consumer; the `Crystal` umbrella groups these related APIs.

Evidence: [atomic configuration](../../LeanCondensedMatter/Crystal/AtomicConfiguration.lean), [symmetries](../../LeanCondensedMatter/Crystal/Symmetry.lean), [translations](../../LeanCondensedMatter/Crystal/Translation.lean), [periodicity](../../LeanCondensedMatter/Crystal/Periodicity.lean), [physical reciprocal lattice](../../LeanCondensedMatter/Crystal/Lattice.lean), [Bloch phase](../../LeanCondensedMatter/Crystal/Brillouin.lean), and [point group](../../LeanCondensedMatter/Crystal/PointGroup.lean).
