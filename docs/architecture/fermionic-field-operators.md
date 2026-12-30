# Fermionic field-operator architecture

## Representations

The basis-independent algebraic fermionic Fock space is

```text
SecondQuantization.Fermionic.AlgebraicFock 𝓗₁ = ExteriorAlgebra ℂ 𝓗₁.
```

Creation is exterior multiplication and annihilation is contraction by the corresponding dual
functional. The canonical smearing APIs expose this structure directly: creation is the complex-linear
map obtained by composing `oneParticle` with Mathlib's left regular representation `Algebra.lmul`,
while the inner-product dual is Mathlib's star-linear `innerₛₗ` and annihilation is its composition
with the linear contraction map `annihilateDual`. Consequently, linearity of creation and
conjugate-linearity of annihilation come from the bundled maps rather than operation-specific
forwarding theorems.

Basis-independent algebraic rank-one one-particle maps use Mathlib's `LinearMap.smulRight`: the map
`g ↦ d(g) • f` is represented directly as `d.smulRight f`. In `AlgebraicFock.OccupationFieldEquivalence`
the coordinate covector `b.coord j` gives the matrix-unit lift `dΓ(Eᵢⱼ) = cᵢ† cⱼ`. Neither
a lattice nor an orthonormal basis is required. The finite matrix expansion is the discrete
counterpart of [Fresta, Porta and Schlein, §3.1](https://arxiv.org/pdf/2204.07222#page=10).

A chosen ordered mode basis gives the occupation representation `Fermionic.OccupationFock Mode`, with
an explicit linear equivalence to `AlgebraicFock` that intertwines the ladder operators.
`AlgebraicFock.OccupationEquivalence` proves the intertwining directly on ordered exterior basis
vectors, without assuming the occupation canonical anticommutation relations (CAR).
The occupation CAR then follow by conjugating the exterior multiplication/contraction identities
through `occupationConjugate`. The completed CAR and the completed single-mode number projector
identity are transported from the algebraic occupation representation through the finite-support
core. The completed extensions use boundedness and density; they do not require finitely many modes.

For a finite mode basis, `AlgebraicFock.finiteHilbertOperatorAlgEquiv` transports exterior-Fock
operators to the existing occupation-Hilbert realization. The lattice layer consumes this general
transport with the site basis. For an orthonormal one-particle basis,
`star_finiteHilbertOperator_create` identifies the realized smeared creation and annihilation
operators as adjoints. `finiteHilbertEquiv` supplies the vector coordinates used by the same
operator realization.

Mathlib's `ExteriorAlgebra.map` is the canonical lift of a one-particle linear map; no parallel
Fock-map definition is needed. `AlgebraicFock.SecondQuantization` supplies its compatibility
with `dGamma`: `map_dGamma` lifts one-particle intertwiners, including invertible coordinate
changes, to Fock-space intertwiners. This algebraic transport does not by itself establish a Hilbert
isometry or a transformation law for Gibbs density operators.

The diagonal specialization `occupationConjugate_dGamma_eq_diagonalOperator` uses only the
finite occupied set, not a finite total mode space. In particular,
`occupationConjugate_totalNumberOperator` identifies the exterior number operator `dGamma id`
with the occupation number operator (eigenvalue equal to the cardinality of the occupied set).
This follows the number-operator convention of Dereziński,
[*Introduction to Representations of the Canonical Commutation and Anticommutation Relations*](https://arxiv.org/abs/math-ph/0511030),
Sect. 5.2. It is an algebraic identity; equality of unbounded completed operators also requires
control of their domains.

For finitely many modes, `AlgebraicFock.finiteHilbertDgamma_basisState_of_eigenbasis`
gives the eigenvalue of `dΓ(A)` on each occupation state as the sum of the occupied
one-particle eigenvalues, which may be complex. The stationarity proof applies this to
`h`, and the grand-canonical Gibbs state uses `h − μI`. For a general observable,
`AlgebraicFock.finiteHilbertDgamma_eq_occupationDgamma` gives its occupation coordinates.
The static one-body mean then follows from the bare two-point expectation
`⟨cᵢ† cⱼ⟩ = δᵢⱼ f(εᵢ − μ)` in the energy basis.

The sharp-`N` configuration type `Common.ParticleNumberSector` indexes basis states, not
vectors in the entire particle-number subspace. The theorem `Fermionic.eigenspace_totalNumberOperator`
identifies that subspace with the range of the existing `Finsupp.fiberProjection` for the
particle-number grading. It specializes the general diagonal-operator eigenspace theorem
`Finsupp.eigenspace_diagonalOperator_eq_range_fiberProjection` and does not require a finite
mode space. See also Dereziński, Sect. 5.2, for the action of the number operator on fixed-particle
sectors. No separate sector-subspace definition is needed.
In the basis-independent algebraic representation, `eigenspace_totalNumberOperator_eq_exteriorPower`
identifies the same number-eigenspace concept with Mathlib's native exterior power
`⋀[ℂ]^n 𝓗₁`. It follows from the action of `dGamma id` on homogeneous wedges and the
native graded direct sum, without selecting a basis or introducing a new sector definition.

`AlgebraicFock.Annihilation` also owns transport of dual contraction: pulling a covector back along
a one-particle linear map makes annihilation commute with the exterior lift. For a one-particle
linear isometry, the inner-product dual pulls back to the original smearing vector, giving the
corresponding smeared-annihilation identity. No exterior-space norm is assumed by these laws.
The pinned Mathlib exterior-power inner product is real-only; its complex analogue is not available
as a Fock-unitarity shortcut. `AlgebraicFock.FiniteHilbertRealization` instead uses the existing complex
occupation-Hilbert inner product, creation/annihilation adjointness, and exterior induction to show
that the exterior lift of a one-particle isometry preserves inner products in any finite
orthonormal coordinate bases. `finiteHilbertMap` bundles the unitary lift of a one-particle unitary;
its vector action is the existing exterior map. This finite-mode construction does not establish
an infinite-mode completed-Fock lift or by itself identify a particular Gibbs state.

The completed representation

```text
SecondQuantization.Fermionic.CompletedFockSpace Mode
```

is a distinct `ℓ²` occupation Hilbert space. Algebraic and occupation-space identities do not by
themselves imply boundedness or domain properties on that completion.

## One-body conservation/current ownership

Particle-statistics-independent one-body balance and current semantics stay upstream:

```text
Algebra.SymmetrizedProduct
        ↓
Analysis.ConservationLaw (representation and balance)
        ↓
QuantumTheory.Dynamics.ConservationLaw
        ↓
First- and second-quantized current realizations
```

`Analysis` owns representation-independent commutator/balance/current interfaces.
The operator-level generalized current `1/2 {v,m}` uses `LinearMap.symmetrizedProduct`
directly, independently of localization. `QuantumTheory.Dynamics.ConservationLaw`
supplies algebraic Heisenberg transport. `Analysis.ConservationLaw.FluxBalanceLaw` owns the
abstract differential-current and local-density representation subtypes, their uniqueness and
extension ambiguity. The symmetric pairing, corrected current, and commuting-localizer
current-density realization are supplied by `Analysis.ConservationLaw.SymmetricLocalizationAlgebra`
for any linear localizer evolution independently of particle statistics. The bundled
`ConservationLaw.localizedQuantityFunctional` serves both as the localized-quantity map and,
when its input localizer is on one-form data, the current-density pairing.

Current semantics are layered rather than identified with one operator formula. The operator
`1/2 {v,m}` exists before any weak-current representation is chosen.
`FluxBalanceLaw.transport` is the representation-independent exact-differential transport;
the equality `Φ = J.comp d` states that a one-form functional `J` represents
transport `Φ` through `d`; `DifferentialCurrentRepresentation` is the subtype of such `J`;
and `LocalCurrentDensityRepresentation` is the subtype of densities representing `Φ` through a
supplied local pairing. Both use standard subtype projections `val` and `property`.
Under the stated localization hypotheses, the generalized operator becomes one such current-density
representation. When localizer evolution admits the supplied velocity representation, the nested
flux represents the test-space transport and decomposes into the symmetrized flux plus the
localization correction.

### Finite-site angular-momentum balance and literature conventions

The projection-based localization follows Go et al.,
[Phys. Rev. Research 2, 033401 (2020), Appendix F](https://doi.org/10.1103/PhysRevResearch.2.033401).
Writing `sym(B,A) = (BA+AB)/2` and `δ(A) = i[H,A]/ℏ`, their Eqs. (F1), (F4), and (F6)
are respectively `A_x = sym(P_x,A)`, `T_x = sym(P_x,δ(A))`, and
`Φ_x = sym(δ(P_x),A)` (with spin as the example observable).

The implementation in
[`QuantumTheory.Dynamics.ConservationLaw`](../../LeanCondensedMatter/QuantumTheory/Dynamics/ConservationLaw.lean)
takes a finite identity resolution and chooses the oriented bond decomposition

```text
B_xy = (i/ℏ)(P_x H P_y - P_y H P_x)
J_xy = sym(B_xy,A)
sum_y J_xy = -Φ_x
δ(A_x) + sum_y J_xy = T_x.
```

The third identity is `sum_bondTransport_eq_neg_influx`; the last is the
algebraic extension of Eq. (F3). The minus sign is necessary because the paper uses influx
whereas the bond convention here is outgoing. Antisymmetry is exact, but does not
establish uniqueness among divergence-equivalent bond fields.

For a physical lattice interpretation use mutually orthogonal self-adjoint site projections,
a self-adjoint Hamiltonian and observable, and nonzero physical ℏ.
For a site-local internal observable require `[P_x,A] = 0` at every site.
Then, for distinct sites, the x,y block of the current is
`i(A_x H_xy + H_xy A_y)/(2ℏ)`, with `H_xy = P_x H P_y`;
the reverse block is its adjoint. This block formula follows by multiplying the
symmetric product by the orthogonal projections. Without block locality of A,
the algebraic bond term need not be supported on the endpoints. The source includes
hopping-induced torque as well as onsite torque. `Finsupp.fiberProjection` provides
the canonical coordinate-mode site projectors; the balance theorem itself only needs
their sum to be the identity.

Aase et al., [Phys. Rev. B 110, 104423 (2024), Eqs. (5)–(8)](https://doi.org/10.1103/PhysRevB.110.104423),
derive a different site-centered lattice current from angular-momentum gauge coupling.
Their directional current uses an ordered internal-generator/hopping product and a
centered spatial difference. For identical internal generators G at the endpoints,
the block in our bond transport involves `(G H_xy + H_xy G)/2`, whereas the
ordered term in their Eq. (5) involves `G H_xy`. Their difference at the level of these
internal matrix factors is `[H_xy,G]/2`. They agree as matrix factors for commuting
hopping, in particular scalar hopping. This does not identify the complete site-centered
current or its divergence with our bond sum: lattice spacing, orientation, link counting,
and the torque convention must also be matched. No such full equivalence is claimed
for anisotropic hopping; the Aase formulation is a separate representation to compare,
not a second definition silently identified with the first.

Finally, `FluxBalanceLaw.absorbSource` constructs the source-free flux if the source
factors through differential tests. The dipole derivative `δ(sym(X,A))` agrees with
its coordinate evaluation when a differential representation exists; it is not
a definition of a source-free flux for arbitrary observables.
The existing `dipoleDerivative_eq_transport_add_sourceMoment` separates its velocity
and torque-dipole terms, following
[Shi et al., Phys. Rev. Lett. 96, 076604 (2006)](https://doi.org/10.1103/PhysRevLett.96.076604)
and [Go et al., arXiv:2407.00517](https://arxiv.org/abs/2407.00517).
Neither definition alone proves a local torque-free current or a bulk Hall response.
For second quantization, form the one-body products before applying the Lie homomorphism
dΓ; do not replace the lift of a symmetric product with a product of two lifted observables.

Fermionic second quantization consumes those definitions and owns only representation-specific lifts.
Mathlib `LieHom`, with the associative-endomorphism Lie bracket, is the canonical bundle for `dGamma`:
its underlying linear map supplies linear transport APIs, while preservation of the ordinary
Mathlib Lie bracket is derived from `LieHom.map_lie`.

## Fermionic ownership

```text
Fermionic.Algebra
      ↓
Fermionic.Lattice
        ↓
Fermionic.Transport
        ↓
Fermionic.Validation
```

`QuantumTheory.Dynamics.Peierls` owns the one-particle current laws.
`Fermionic.Lattice` lifts them to the finite occupation Fock space.
The complex-linear Lie homomorphism `Fermionic.boundedOneBodyOperator`, defined in
`AlgebraicFock.FiniteHilbertRealization`, sends a hopping matrix directly to its
Fock Hamiltonian. It preserves commutators, not products.
For real sources the exact-difference Peierls phases have no loop flux; a general
periodic twist is a different source. A mixed contact is minus the mixed source
derivative of the Hamiltonian, not the retarded current correlator.

`AlgebraicFock.FiniteHilbertRealization` gives the continuous second quantization
`finiteHilbertSecondQuantization` in arbitrary finite orthonormal coordinates and its canonical
Euclidean specialization `finiteSecondQuantization`, together with exponential conjugation. The reusable analytic
intertwining theorem lives in `Analysis.Calculus.ExponentialConjugation`: it assumes preservation
of the commutator with the generator, not multiplication. Its conjugation derivative also supplies
the general bounded Heisenberg equation. No unbounded bosonic evolution or thermal trace reduction
is inferred from this bounded result.

Basis-independent smeared charge densities use the existing linear second quantization directly:
for a charge `q` and a linear family `M` of one-particle observables, the many-body family is
`q • (AlgebraicFock.dGammaLinear 𝓗₁).comp M`. For continuum `L²(μ)`, use
`L2Multiplication.multiplicationLinear μ` as `M`. The degree-one action follows from
`dGamma_oneParticle` and linearity of `oneParticle`. No density-specific wrapper is needed.
The symmetric-product commutator balance follows from `LinearMap.lie_symmetrizedProduct`,
`LieHom.map_lie`, and `map_add` applied to `dGammaLieHom` or the bounded one-body Lie homomorphism.

`Fermionic.Transport` is the downstream specialization layer for fermionic response. It consumes
bounded lattice currents together with generic `QuantumTheory` linear response and the generic
`LeanCondensedMatter.Transport` resolvent/disorder/transport infrastructure. Fermionic modules should
not duplicate generic resolvent, disorder, trace, or Středa APIs.

The generalized-current specialization remains layered as

```text
arbitrary one-body operator → bounded Fock observable/response
                        ↓
        symmetrized velocity current 1/2 {v,m}
                        ↓
              spin/concrete currents.
```

`Fermionic.Validation` is terminal: it may consume public algebra, lattice, and transport APIs, but
foundational layers must not depend on it.

## Bounded response boundary

The exterior-algebra construction supports algebraic identities without completion. Bounded
finite-lattice response uses the finite-dimensional Hilbert realization only after the relevant
operators have been transported and bounded. Completed-space operators and unbounded domains remain
owned by `Fermionic.CompletedSpace`, not by the transport layer.
