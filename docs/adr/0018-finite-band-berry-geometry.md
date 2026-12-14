---
status: accepted
---

# Keep finite-band Berry geometry upstream of physical models

Represent finite-dimensional spectral geometry at one parameter point with a self-adjoint Hamiltonian, a finite orthonormal eigenbasis and real spectrum, and explicit directional derivative data satisfying the differentiated eigenpair and orthonormality identities. Derive force-matrix Hermiticity from these identities before dividing by energy differences. Prove Hellmann–Feynman, the first-order off-diagonal eigenvector derivative under explicit nondegeneracy, Berry curvature, and its force-matrix expression in `Math/Geometry/Berry/Pointwise`, independently of AHE, disorder, and second quantization.

Do not require a global smooth eigenvector selection or gauge patch to use these pointwise identities. With `Aᵘₘₙ = i ⟨φₘ, ∂ᵤ φₙ⟩`, the full band-index Berry-connection matrix is Hermitian; only its diagonal entries are real. Fix curvature signs and index order by the generic Lean theorem and its concrete model consumer. Keep global phases and topology downstream from this pointwise API: a periodic-transport consumer must supply the lattice, integration, and global-topology structure, and pointwise identities alone imply no global invariant. Degenerate-band generalizations likewise remain downstream until a consumer needs them.

The generic spectral-geometry layer does not implement response regularization. Kubo/resolvent consumers own broadening and adiabatic conventions; formal unregularized oscillatory integrals are not substitutes for that boundary.

A concrete two-band model should provide its pointwise spectral adapter under an explicit nondegeneracy condition, then prove that the generic curvature agrees with both its gauge-independent projector/force-matrix expression and its closed-form benchmark. Route at least one physical consumer through the generic curvature so the model formula is a specialization of the shared API rather than a parallel theory. The MassiveDirac construction is restricted to `energy ≠ 0`; it adds no global gauge or topology result.

For a simple finite spectrum, construct the pointwise eigenvector derivatives algebraically from the eigenbasis and self-adjoint Hamiltonian derivatives using the parallel-transport gauge convention. Keep this as a pointwise constructor, not an explicit smooth parallel-transport gauge on a neighborhood (which would in general be obstructed by Berry curvature), a global eigenvector choice, or an adiabatic evolution theorem. See [Xiao, Chang and Niu, Rev. Mod. Phys. 82, 1959 (2010), §I.B](https://doi.org/10.1103/RevModPhys.82.1959) for the Berry curvature and interband perturbation formula.

Keep parameter-dependent finite-dimensional Berry connection and curvature behind the dedicated `Geometry.Berry.Pointwise` route. `OperatorTheory.Spectral` owns generic eigenvector-family and resolvent results and must not acquire Berry dependencies; the `Geometry` umbrella exposes Berry geometry independently of operator spectral theory.

Evidence: [pointwise Berry geometry, connection, curvature and force-matrix formulas](../../LeanCondensedMatter/Math/Geometry/Berry/Pointwise.lean), and the [massive-Dirac consumer](../../LeanCondensedMatter/Models/MassiveDirac/Model/Berry/Bridge.lean).
