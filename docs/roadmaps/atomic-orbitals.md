# Atomic orbitals

The first target is a five-dimensional space of angular functions with a
specified action of rotations. This supplies the local states needed by
[orbital relaxation](orbital-relaxation.md#missing-orbital-to-band-bridge).
All new results below have status `idea`.

## First theorem and dependencies

In three real coordinates use complex coefficients and write

```text
Δalg P = ∑ i, ∂ᵢ(∂ᵢ P)
Hₗ = homogeneous polynomials of degree l ∩ ker Δalg
B = (yz, zx, xy, x² − y², 2z² − x² − y²)
```

Start in `Math`. Prove that every element of H₂ has a **unique** expansion
in B. For a quadratic with diagonal coefficients a, b, c the Laplacian is
2(a+b+c). Compare the six monomial coefficients to prove both spanning and
independence. Check that x²+y²+z² is excluded. This gives dimension five
without requiring an all-degree dimension theorem. Include H₀ and H₁ as
checks and identify degree one with the linear factor in
[cartesianOrbitalFunction](../../LeanCondensedMatter/QuantumTheory/AngularMomentum.lean).

Next prove that pullback P(x) ↦ P(g⁻¹x) preserves Hₗ for orthogonal g.
For general l, prove surjectivity of Δalg from degree l to l−2 for l ≥ 2
before using rank-nullity to obtain 2l+1. Restrict to the unit sphere,
prove injectivity by homogeneity, and specify the normalized surface measure.
Compute the Gram matrix before calling any basis orthonormal. The displayed
quadratics have different norms. A later complex spherical-harmonic basis
requires a phase convention and an explicit change of basis.

## Ownership and physical interpretation

- **QuantumTheory** owns the rotation-generator convention. Differentiate
  the pullback using the existing convention U(θ) = exp(−iθJ/ℏ). Check
  J² = 6ℏ²I on H₂ and match the degree-one Cartesian generators.
- **QuantumMechanics/SingleParticle** owns spatial wavefunctions. For r > 0
  write ψ(x) = R(r)Y(x/r). Multiplying P(x) directly requires R(r)/rˡ.
  Specify the value at zero or work almost everywhere. With unit angular norm
  in ordinary surface measure, require ∫₀^∞ |R(r)|²r² dr = 1. Convert the
  angular normalization explicitly if using probability measure. Central
  potentials, radial eigenvalue equations, and hydrogenic solutions require
  separate domain and boundary hypotheses.
- **Crystal** owns the site symmetry and its action on local functions.
  Restrict the degree-two action to the full octahedral group in aligned
  axes. Prove invariance of the first three and last two spans separately,
  then establish irreducibility and identify T₂g and E_g. Site symmetry
  must be supplied or derived for the chosen site.
- **Models** owns crystal-field energies and the choice of retained states.
  For an invariant Hermitian field prove scalar action on each inequivalent
  irreducible summand. Energy ordering and a nonzero gap require hypotheses.
  In the ordered, normalized (yz,zx,xy) basis compare each compressed Jᵢ
  with the negative Cartesian l = 1 generator, matching units. Check leakage
  into E_g before taking products. In general P Jᵢ² P differs from
  (P Jᵢ P)² by P Jᵢ (I−P) Jᵢ P.

## Connection to bands

[OrbitalBloch](../../LeanCondensedMatter/Crystal/OrbitalBloch.lean) already
intertwines finite-range hopping and Fourier evaluation on finite-support
states. Use one retained triplet per primitive cell for a three-component
example. Multiple sites require additional labels. Supply an orthonormal
local basis and hopping blocks, verify reverse adjoint pairing and symmetry
covariance, then identify the quadratic expansion at Γ. The spherical
coefficient relation is an extra restriction. Constructing localized Wannier
functions from continuum bands remains independent of this example. Full
space-group classification (R045) and completed unitary Bloch decomposition
(R046) are not prerequisites for the finite-support hopping benchmark.

## Pinned Mathlib survey

At [v4.36.0](https://github.com/leanprover-community/mathlib4/tree/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib),
reuse `MvPolynomial.homogeneousSubmodule` and `mem_homogeneousSubmodule`
from `RingTheory.MvPolynomial.Homogeneous`, and `MvPolynomial.pderiv`
with `pderiv_monomial` from `Algebra.MvPolynomial.PDeriv`. Use the underlying
linear maps for the kernel. The analytic Laplacian in
`Analysis.InnerProductSpace.Laplacian` acts on functions. Prove compatibility
after evaluation on real coordinates before using analytic harmonicity.
The source survey did not locate a ready-made cubic d-orbital basis theorem.
