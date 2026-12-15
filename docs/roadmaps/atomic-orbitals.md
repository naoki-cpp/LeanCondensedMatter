# Atomic orbitals

The cubic d-orbital basis and [orbital-to-band bridge](orbital-relaxation.md#missing-orbital-to-band-bridge)
are targets (`idea`).

## First theorem and dependencies

In `Math`, use complex polynomials in three real coordinates:

```text
Δalg P = ∑ i, ∂ᵢ(∂ᵢ P)
Hₗ = homogeneous polynomials of degree l ∩ ker Δalg
B = (yz, zx, xy, x² − y², 2z² − x² − y²)
```

Prove that B is a basis of H₂ by comparing six coefficients: the diagonal
coefficients obey a+b+c=0, excluding x²+y²+z². Check H₀ and identify H₁ with
the linear factor in [`cartesianOrbitalFunction`](../../LeanCondensedMatter/QuantumTheory/AngularMomentum.lean).
Its rotation law assumes invariance of the supplied envelope.
For general l ≥ 2, prove surjectivity of Δalg onto degree l−2 before deriving
dimension 2l+1. Prove orthogonal pullback `P(x) ↦ P(g⁻¹x)` preserves Hₗ and
restriction to the unit sphere is injective. Compute the Gram matrix before
normalizing B; a complex spherical-harmonic basis needs explicit phases
and a change of basis.

## Ownership and physical interpretation

- **QuantumTheory:** Differentiate rotations with `U(θ) = exp(−iθJ/ℏ)`,
  `ℏ > 0`. Recover `cartesianAngularMomentum` on H₁ and prove `J² = 6ℏ² I` on H₂.
- **QuantumMechanics/SingleParticle:** For `r > 0` and `Y = P|S²`, write
  `ψ(x) = R(r)Y(x/r) = R(r)P(x)/rˡ`. Specify the origin or work almost everywhere.
  For unit spatial norm in `d³x`, require `∫₀^∞ |R(r)|²r² dr = 1` if Y is
  normalized in `dΩ`, or `1/(4π)` if Y is normalized in `dΩ/(4π)`. Central
  potentials and hydrogenic radial equations need separate domains and boundary data.
- **Crystal:** For aligned octahedral symmetry `Oₕ`, show the first three and
  last two elements span irreducible T₂g and E_g respectively.
- **Models:** An invariant Hermitian field on H₂ acts by scalars on these
  inequivalent summands. Neither splitting nor level order is fixed.
  Equivalent copies in a larger space can mix.

Let Q project orthogonally onto T₂g. In the normalized `(yz,zx,xy)` basis,
show `Q Jᵢ Q` acts as the negative Cartesian l = 1 generator. Projection need
not preserve squares: `Q Jᵢ² Q − (Q Jᵢ Q)² = Q Jᵢ (I−Q) Jᵢ Q`.
Since `J_z(xy) = iℏ(y²−x²)` lies in E_g, `Q J_z Q` kills `xy` but `Q J_z² Q`
gives `4ℏ² xy`.

## Connection to bands

[`cellFourier_comp_orbitalHopping`](../../LeanCondensedMatter/Crystal/OrbitalBloch.lean)
intertwines finite-range hopping and the periodic Bloch matrix on finite-support
states. Supply orthonormal triplets per site, reverse-adjoint hopping blocks and
symmetry covariance. Derive the expansion at Γ with a controlled remainder
or assume a quadratic truncation.

Cubic symmetry does **not** imply the spherical model of [Manchon et al., Eq. (1)](https://arxiv.org/pdf/2512.06355v1#page=2).
In the ordered triplet, `diag(k_x²,k_y²,k_z²)` is covariant under signed axis
permutations: signs cancel and the diagonal entries permute. In [`t2gHamiltonian`](../../LeanCondensedMatter/Models/OrbitalRelaxation/Finite.lean),
`t |k|² I + r (|k|² I − k kᵀ)`, matching this diagonal matrix along the x-axis
forces `t = 1, r = −1`, contradicting diagonality at `(1,1,0)`.
Wannier construction, space-group classification (R045) and completed Bloch
decomposition (R046) remain separate.

## Pinned Mathlib survey

At [v4.36.0](https://github.com/leanprover-community/mathlib4/tree/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib),
reuse `MvPolynomial.homogeneousSubmodule` and `mem_homogeneousSubmodule`
from `RingTheory.MvPolynomial.Homogeneous`, and `MvPolynomial.pderiv` with
`pderiv_monomial` from `Algebra.MvPolynomial.PDeriv`. Use the underlying linear
maps for the kernel. Prove compatibility with `Analysis.InnerProductSpace.Laplacian`
after evaluation on real coordinates. No ready-made cubic basis theorem was found.
