# Atomic orbitals

Use the harmonic quadratic realization of the d shell to derive the angular
momentum on the cubic triplet. The three-dimensional Cartesian rotation law
alone does not identify this subspace.

## Cartesian p-shell operators

The three p-shell axes are restrictions of one unitary Cartesian
`Representation` of Mathlib’s `Matrix.specialOrthogonalGroup (Fin 3) ℝ`.
The [coordinate subgroups](../../LeanCondensedMatter/Math/LinearAlgebra/Matrix/SpatialRotation.lean)
use real Rodrigues matrices. Orthogonality and the half-angle law imply
determinant one. The cross product with a real vector defines a skew matrix
in Mathlib’s `LieAlgebra.Orthogonal.so (Fin 3) ℝ`. The inverse reads the axial vector from the skew matrix.
The Lie bracket corresponds to the cross product of the two axes. For a real Lie morphism from this algebra
into a complex Lie algebra, `LieHom.map_lie` gives the
[physical commutator](../../LeanCondensedMatter/QuantumMechanics/AngularMomentum/LieRepresentation.lean)
`[J(u), J(v)] = iℏ J(u × v)`. No extension to all real matrices is required.

The [p-shell matrices](../../LeanCondensedMatter/QuantumMechanics/AngularMomentum/CartesianOrbital.lean)
are obtained by differentiating the restricted group representation.
On the coordinate axes these generators agree with iℏ times the restriction
of complexification (`AlgHom.toLieHom`) to the orthogonal Lie algebra.

For a representation `ρ` and a one-parameter subgroup `γ`, Mathlib's
`MonoidHom.comp` gives the restriction `ρ.comp γ`. The
[infinitesimal generator](../../LeanCondensedMatter/Math/Analysis/Calculus/InfinitesimalGenerator.lean)
uses the target monoid's `MulAction` and differentiates the observed orbit
at zero. Neither continuity nor differentiability follows from the group laws.
The [physical generator](../../LeanCondensedMatter/QuantumTheory/Dynamics/OrbitDerivative.lean)
multiplies this derivative by iℏ. Cartesian coefficients rotate forward,
while scalar wavefunctions are evaluated at the inversely rotated point.
The same construction for translation pullbacks
gives −iℏ times the directional derivative.

[OrbitalMultipoles](../../LeanCondensedMatter/QuantumMechanics/OrbitalMultipoles.lean)
uses the Hermitian convention for the adjoint space of SU(3). A traceless
skew-Hermitian generator G corresponds to the observable iG at ℏ = 1.
The rotation algebra acts by commutators with the real Cartesian generators.
There is no assumption that the Hamiltonian commutes with all of SU(3).

- [Quadrupole](../../LeanCondensedMatter/QuantumMechanics/OrbitalMultipoles/Quadrupole.lean)
  defines orbital angular position (OAP) directly from the symmetric trace-free
  directions, independently of angular momentum. For a trace-one Hermitian ρ,
  the expectation of Qᵢⱼ is δᵢⱼ/3 − Re ρᵢⱼ. A real unit orbital n thus retains
  its axis via δᵢⱼ/3 − nᵢ nⱼ even when its dipole vanishes.
- [Decomposition](../../LeanCondensedMatter/QuantumMechanics/OrbitalMultipoles/Decomposition.lean)
  relates Qᵢⱼ to the traceless half-anticommutator of the Cartesian angular
  momenta. Every traceless Hermitian observable has a unique expansion in
  `cartesianOrbitalMultipoles`. In the ordered real basis
  (`p_x`, `p_y`, `p_z`), the dipoles are (λ₇, −λ₅, λ₂) in the usual Gell-Mann convention.
  The five OAP coordinates specify xx, yy, yz, zx, xy entries of its real part.
  The zz entry is fixed by the trace.
  `cartesianRotationGenerator_lie_orbitalMultipoles` gives the two actions.
  `cartesianOrbitalMultipoles_casimir` gives eigenvalues 2 and 6, and
  `cartesianOrbitalMultipoles_sectors_irreducible` proves irreducibility
  under the infinitesimal rotations by generating each occupied sector.
- [Dynamics](../../LeanCondensedMatter/QuantumMechanics/OrbitalMultipoles/Dynamics.lean)
  describes how the Heisenberg derivation couples the two sectors. For a
  diagonal crystal field, `heisenbergDerivation_diagonal_cartesianOrbital`
  gives the coupling of `L_z/ℏ` to `Q_xy` and its cyclic partners. See
  [Han et al.](../references.md#centrosymmetric-orbital-and-spin-relaxation)
  for the OAP convention.

These are results on **operators** in the p shell. Identifying the separate
five-dimensional **state** space of d orbitals requires the construction below.

## Cartesian d-shell coefficients

The [symmetric trace-free submodule](../../LeanCondensedMatter/Math/LinearAlgebra/Matrix/SymmetricTraceFree.lean)
intersects the equalizer of transpose and identity with the kernel of trace.
A linear equivalence with five
coordinates (xx, yy, yz, zx, xy) works over a commutative ring. The real
p-shell quadrupole embeds in its complex form by entrywise scalar extension
(`cartesianOrbitalMultipoles_quadrupole`). Off-diagonal entries contribute
twice their value to the corresponding mixed monomial in xᵀQx.

The [d-shell representation](../../LeanCondensedMatter/QuantumMechanics/AngularMomentum/DOrbital.lean)
acts by Q ↦ RQRᵀ, implementing inverse substitution in xᵀQx.
The degree-two action is transported through the quadratic coefficient equivalence.
Differentiating the three spatial rotation subgroups proves that the restricted
adjoint action Lᵢ Q = [Jᵢ, Q] of the p-shell generators Jᵢ is the physical
generator on the d shell. Transporting the general commutator and Casimir
through the quadratic equivalence gives L² = 6ℏ² on this five-dimensional space.

## Solid harmonics and rotations

The [algebraic Laplacian](../../LeanCondensedMatter/Math/RingTheory/HarmonicPolynomial.lean)
commutes with orthogonal substitution in any finite number of variables.
Thus [inverse pullback](../../LeanCondensedMatter/Math/RingTheory/HarmonicRotation.lean)
defines a representation on `MvPolynomial.harmonicHomogeneous` in every degree.
In three coordinates we use

```text
Δalg P = ∑ i, ∂ᵢ(∂ᵢ P)
Hₗ = homogeneous polynomials of degree l ∩ ker Δalg
B = (yz, zx, xy, x² − y², 2z² − x² − y²)
```

The [coefficient equivalences](../../LeanCondensedMatter/Math/RingTheory/HarmonicQuadratic.lean)
recover the linear coefficients by the gradient and the quadratic matrix by
half the Hessian. Euler's identity reconstructs each polynomial. The Laplacian
of xᵀQx is twice the trace for symmetric Q. The [common rotation generator](../../LeanCondensedMatter/QuantumMechanics/AngularMomentum/HarmonicOrbital.lean)
differentiates the observed orbit P(Rᵀx) along each one-parameter subgroup.
For any degree this gives iℏ xᵀGᵢ∇P(x), where Gᵢ is the real rotation generator.
The [polynomial generators](../../LeanCondensedMatter/Math/RingTheory/HarmonicGenerator.lean)
Dᵢ preserve degree and commute with the Laplacian. Their cyclic brackets
extend by real linearity to `harmonicLieRepresentation` on all of so(3).
The operator `harmonicAngularMomentum` acts on Hₗ itself. Evaluating the result
at x gives the physical generator of the corresponding one-parameter subgroup.

With E the Euler operator, ∑ᵢ Dᵢ² = r²Δalg − E² − E on polynomials.
Since E acts by l on Hₗ, `harmonicAngularMomentum_casimir` gives
∑ᵢ Lᵢ² = ℏ²l(l+1)I, including degree zero. The dimension and irreducibility
of the general representation require separate proofs.

The p and d representations use Mathlib’s LinearEquiv.conjAlgEquiv to transport
the degree-one and degree-two actions to Cartesian coefficients.

For a supplied envelope invariant along the rotation orbit of the evaluation point,
`cartesianOrbitalFunction_angularMomentum` identifies the pointwise pullback generator
with the action of the Cartesian matrix on the coefficients. The invariant radial
factor can be pulled through the derivative without differentiating the envelope.
In the real Cartesian basis the coefficient matrices obey both `Lᵢ† = Lᵢ` and
`Lᵢᵀ = −Lᵢ` (`transpose_cartesianAngularMomentum`). Thus complex conjugation reverses
orbital angular momentum. Their squared sum is 2ℏ² times the identity
(`sum_cartesianAngularMomentum_sq`).

Remaining steps include checking H₀ and proving B is a basis of H₂.
For general l ≥ 2, prove surjectivity of Δalg onto degree l−2 before deriving
dimension 2l+1. Prove restriction to the unit sphere is injective. Compute the Gram matrix before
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

Let Q project orthogonally onto T₂g. In the normalized real basis
`(yz,zx,xy)`, identify the coordinates with `(x,y,z)` in that order. Prove
`Q Jᵢ Q = −ℏ Lᵢ` on the triplet for the dimensionless Cartesian generators
`Lᵢ v = i eᵢ × v`. For example, `J_z(yz) = −iℏ zx`. Projection need not preserve
squares: `Q Jᵢ² Q − (Q Jᵢ Q)² = Q Jᵢ (I−Q) Jᵢ Q`.
Since `J_z(xy) = iℏ(y²−x²)` lies in E_g, `Q J_z Q` kills `xy` but `Q J_z² Q`
gives `4ℏ² xy`.

## Connection to bands

Use the [orbital-to-band bridge](orbital-relaxation.md#missing-orbital-to-band-bridge)
to specify hopping and symmetry.

Cubic symmetry does **not** imply the spherical model of [Manchon et al., Eq. (1)](https://arxiv.org/pdf/2512.06355v1#page=2).
In the ordered triplet, `diag(k_x²,k_y²,k_z²)` is covariant under signed axis
permutations: signs cancel and the diagonal entries permute. In [`t2gHamiltonian`](../../LeanCondensedMatter/Models/OrbitalRelaxation/Finite.lean),
`t |k|² I + r (|k|² I − k kᵀ)`, matching this diagonal matrix along the x-axis
forces `t = 1, r = −1`, contradicting diagonality at `(1,1,0)`.
Wannier construction, space-group classification (R045) and completed Bloch
decomposition (R046) remain separate.

## Pinned Mathlib survey

At [v4.36.0](https://github.com/leanprover-community/mathlib4/tree/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib),
the Cartesian calculation uses `Fintype.linearCombination`, `Matrix.lie_transpose`
and `Matrix.trace_single_mul`. These give the linear, bracket and trace
operations. The specific 3 + 5 splitting and the invariant-subspace proof
use the Cartesian generators of this project.

The construction uses `MvPolynomial.homogeneousSubmodule` and `MvPolynomial.pderiv`.
Mathlib's `MvPolynomial.IsHomogeneous.pderiv` and
`MvPolynomial.IsHomogeneous.sum_X_mul_pderiv` in
`RingTheory.MvPolynomial.EulerIdentity` supply the degree and reconstruction steps.
Prove compatibility with `Analysis.InnerProductSpace.Laplacian`
after evaluation on real coordinates. No ready-made cubic basis theorem was found.
