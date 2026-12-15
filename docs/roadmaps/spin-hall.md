# Spin Hall response roadmap

This roadmap isolates the spin Hall effect (SHE) from the generic transport
infrastructure. It records which papers are evidence for a definition or a
mechanism, which papers are only experimental validation, and which statements
are realistic Lean targets.

## Scope and semantic boundaries

The direct SHE is a transverse spin response to a charge-driving source. The
inverse SHE is the reciprocal conversion from a spin-driving source to a
transverse charge response. The roadmap keeps the following observables
distinct:

* a bulk mixed response (the target of the existing finite mixed-response constructions);
* boundary spin accumulation, which requires a finite sample, boundary
  conditions, and a spin-relaxation model; and
* a device-level spin Hall angle, which additionally depends on units,
  geometry, interfaces, and a detection convention.

The conventional spin current is `1/2 {v, S}`. In a spin-orbit-coupled model
this is not automatically the measurable transport current. Shi, Zhang, Xiao,
and Niu motivate a torque-dipole completion. The existing abstract
`ConservationLaw.localizationCorrectionCurrentFlux` is a double-commutator correction to
symmetrization order, not the torque dipole. The dipole derivative and its source moment
are owned by `QuantumTheory.ConservationLaw`; identifying a source-free local current
requires additional differential representation and boundary hypotheses. No roadmap item should silently identify the
conventional, proper, and effective total-angular-momentum currents.

The mechanism vocabulary is also explicit:

* **intrinsic:** clean/interband spin response of a spin-orbit band model;
* **vertex correction:** disorder correction to a response vertex, not a new
  current operator;
* **extrinsic:** impurity-generated side-jump or skew-scattering response.

## Evidence map

| Source | What it contributes | Lean disposition |
|---|---|---|
| Dyakonov--Perel (1971) | Original current-induced spin orientation and spin-orbit-scattering picture | Historical provenance and an eventual impurity/boundary benchmark; not a direct formalization of the experiment |
| Sinova et al. (2004) | Clean Rashba intrinsic spin Hall response | Primary finite-model target after the Hamiltonian and source conventions are fixed |
| Inoue, Bauer--Molenkamp (2004) | Isotropic short-range disorder can cancel the Rashba response through a vertex correction; forward scattering changes the conclusion | A finite ladder/cancellation theorem with all disorder hypotheses stated |
| Shi et al. (2006) | Proper spin-current definition with torque-dipole completion | Primary semantic source for the dipole derivative and torque moment; not an identification with the nesting correction |
| Niimi et al. (2012) | Large extrinsic skew-scattering signal in CuBi | Finite impurity-model benchmark; material calibration remains out of scope |
| Kato et al. (2004) | Optical detection of edge spin accumulation | Experimental validation only; requires boundary and detector models |
| Kimura et al. (2007) | Direct/inverse spin Hall conversion and Onsager reciprocity in a device | Reciprocity target after source/contact conventions are explicit; device measurement is not the theorem |
| Ando--Saitoh (2012) | Inverse SHE detection in silicon | Material/device validation only |
| Manchon et al. (2015, 2019) | Review vocabulary for Rashba coupling and spin-orbit conversion/torque | Secondary terminology and triage references; primary papers remain theorem provenance |

The experimental papers are useful for deciding which observable a future
model should expose, but they are not suitable as direct Lean inputs. Kerr
rotation, spin pumping, spin Hall magnetoresistance, interface mixing, and
spin-diffusion fits should remain downstream validation tracks.

## Current code boundary

The repository already provides a finite mixed response from an electric bond
current to a spin current selected by a spin-space component vector `n ∈ ℝ³`, with a
symmetrized spin current built from `1/2 {v, S(n)}`. The spin-1/2 realization is
`S(n) = ℏ (n · σ) / 2`; Pauli axes are representation coordinates rather than polarization data. This generic channel alone does not claim a conductivity normalization,
a Rashba Hamiltonian, or equality between spin and charge currents. The
single-particle localization layer provides an exact change of symmetrization order,
and the one-dimensional Schwartz example proves a commuting-localizer special
case. The model-specific finite Rashba momentum-grid response and the finite real-space
spin-displacement conductivity and Lehmann representation are also implemented, as detailed below.
They do not prove a bulk spin Hall value or a locally conserved proper current.

The [transport roadmap](transport.md#open-targets) owns generic vertex and
conductivity identification (R047, R031), diffusion (R048), and physical
limits (R032). R033 specializes them to the Rashba/spin-current observables;
it does not duplicate those general endpoints. The finite nonzero benchmark
can proceed without the bulk disorder or device limit. The generic current/source
architecture remains in the transport and linear-response layers.

## First finite Rashba momentum-sector benchmark (partial R1)

`Models.RashbaExchange.SpinCurrent` now defines a finite **single-momentum two-level**
spin/charge response channel built from the physical spin-space polarization
`SpinHalf.SpinSpace`, the clean Rashba velocity `velocityOperator`, and the
signed charge-current vertex `currentBoundedOperator`.

For Rashba's velocity and symmetrized spin-current tensor
([Eqs. (1), (3), (6)](https://arxiv.org/abs/cond-mat/0311110)), the model uses
physical momentum, Rashba velocity `α`, and `S(n) = (ℏ_spin/2) n·σ`.
`conventionalSpinCurrentMatrix_eq` splits the current into
`(p_i/m_eff) S(n) + (ℏ_spin/2) α (ẑ × n)_i I`. The second term is zero for
z polarization but can be nonzero for in-plane spin even at zero momentum.
`rashbaSpinChargePointChannel_retardedKernel_eq` proves that this scalar
term drops out of the retarded commutator: only `p_i/m_eff` times the
spin/charge susceptibility remains. Thus `p_i = 0` suffices for a zero
kernel at any polarization, for every normalized expectation and positive
`ℏ`. The dynamics and source can still depend on the Rashba coupling.

**Scope:** this supplies a physically nontrivial single-sector selection rule,
not by itself a finite 2D spinful lattice or momentum-grid mixed Kubo/Lehmann
calculation. The point channel uses the fixed-observable
convention (zero explicit contact variation); it does not identify the
conventional current with the proper/torque-dipole current. A nontrivial
transverse response away from the origin, concrete stationary spectral evaluation, physical source/contact
identification, and a local torque-divergence bridge remain outstanding. The finite momentum-grid
assembly described below is implemented; the distinct finite real-space spin-displacement bridge
requires no supplied momentum-space position operator.

## Open targets

### Finite Rashba response

The bounded finite Rashba momentum-grid and arbitrary finite planar real-space hopping models
are implemented. The momentum-grid channel has an explicit spin-space component, velocity,
charge source and supplied observable variation; the real-space spin-displacement channel has a
Peierls source and derived contact response. Remaining finite-model tasks are concrete stationary
spectral data, exact nonzero transverse benchmarks, and momentum-grid source/contact identification.
Keep broadening, volume, and charge/sign conventions as named parameters.

Acceptance criteria:

1. the model uses the general bounded one-body lift with an arbitrary spin component;
2. the conventional spin current is visibly `1/2 {v, S(n)}` for the selected spin component;
3. no claim of a universal infinite-system value is made without an order of
   limits and a non-degeneracy/broadening hypothesis.

### Clean intrinsic benchmark

Specialize the finite Rashba model to the clean/interband regime discussed by Sinova et al. and
prove a finite spectral identity for the chosen response kernel. Only after
that identity is stable should a continuum or universal-value bridge be
considered. The bridge must state which bands are occupied, whether both
Rashba branches are present, and how the zero-broadening limit is taken.

### Disorder vertices and cancellation

Use the existing finite second-moment and retarded-advanced ladder layers to
encode an impurity covariance and response vertex. Reproduce the isotropic
short-range cancellation benchmark from Inoue et al. under explicit finite
assumptions, then add a forward-scattering counterexample. The result should
separate the bare current, the ladder-dressed vertex, and the resummation
hypothesis; it should not assert convergence of an uncontrolled physical
approximation.

### Proper-current specialization

The finite real-space spin-displacement current already decomposes into the conventional
symmetrized current and torque dipole and has a normalized finite-volume response.
The remaining physical identification is a local torque-divergence/source-free continuity
law under explicit localization, boundary and gauge conditions. The abstract
`ConservationLaw.localizationCorrectionCurrentFlux` is not identified with the torque dipole.
Keep conventional, displacement-derived and other effective contact observables distinct.

### Extrinsic mechanisms

Introduce the smallest finite impurity model that can distinguish side-jump
and skew-scattering contributions. Use Dyakonov--Perel as a theoretical reference and Niimi et al. as a scale/sign benchmark, while keeping material
parameters and fitted spin Hall angles outside the core. Add mechanism labels
only when the decomposition is invariant under the declared convention.

### Inverse response and reciprocity

Add a spin-source/charge-observable response and formulate an Onsager-type
reciprocity theorem with time-reversal, magnetization, and source conventions
visible. Kimura et al. is the experimental benchmark. The source-dependent observable/contact term belongs to the generic response layer.

### Bulk, edge, and validation boundary

Only after the finite model is stable, pursue trace-per-volume and controlled
thermodynamic/DC limits, edge accumulation, spin diffusion, interface mixing,
and experimental normalizations. Kerr rotation, inverse-SHE voltage, ST-FMR,
spin Hall magnetoresistance, and spin Hall-angle extraction belong here as
validation or separate applied-model issues, not as prerequisites for the
finite algebraic theorems.

## Priority

Complete the finite Rashba spectral benchmark and the local proper-current identification;
then address clean intrinsic continuum identities and disorder vertices. Extrinsic mechanisms, inverse
reciprocity, and bulk/device limits require additional model-specific hypotheses.

## Finite momentum-grid full-Fock construction (partial R1)

`Models.RashbaExchange.FiniteMomentumSpinResponse` embeds momentum-resolved Rashba
2×2 Hamiltonian and velocity blocks in the one-particle space on a **finite momentum
grid with two spin modes per sampled momentum**, then constructs the finite fermionic
Fock Hamiltonian **directly** via `boundedOneBodyOperator`, without a
fictitious real-space hopping adapter. The block-diagonal coordinate entries and `AlgebraicFock.star_finiteHilbertOperator_dGamma_of_matrix`
give `finiteRashbaMomentumFockHamiltonian_selfAdjoint` directly from Hermitian momentum blocks. `Validation.TwoSiteOrbitalResponse` uses the shared Hilbert-space `finiteSecondQuantization`
and adjoint identity directly.
Its mixed response channel uses the bounded lift of the symmetric velocity/spin product
and a signed charge velocity source `dΓ(q v_j)`. An observable-variation/contact operator is an
explicit input rather than implicitly set to zero. The finite-grid retarded Kubo
kernel is evaluated directly with the existing `ResponseChannel.retardedKernel`
and `freePropagatorGroup` APIs. Spin-polarization linearity follows from the
linearity of `spinOneBodyLinear`, the symmetric product, the bounded one-body lift, and
the measured slot of `retardedSusceptibilityBilinearMap`; redundant model-local wrappers were
deleted instead of introducing duplicate theorems.

This is a momentum-grid (not real-space) realization, so the electric source is
the momentum-velocity vertex rather than a fictitious inter-spin Peierls
bond. Free dynamics now uses the proved self-adjointness of the
assembled full-Fock Hamiltonian, with only positive `ℏ` required. A concrete
stationary state, its physical
Lehmann transition data, a verified *nonzero* transverse spin response, and an
identified source/contact variation are still needed to complete R1.
The momentum-grid proper-current/torque-dipole bridge has the additional position-velocity
hypothesis described in R4; it is not inferred from the grid.

## Spin displacement and torque-dipole specialization (partial R4)

`QuantumTheory.ConservationLaw.dipoleDerivative` and its generic
conventional-current/torque-dipole decomposition give, for the finite momentum-grid
Rashba Hamiltonian and physical spin operator `S(n)`, the exact Heisenberg identity for a **supplied** one-body position-like observable
`X_i`:

```text
δ_H({X_i,S(n)}/2) = {δ_H(X_i),S(n)}/2 + {X_i,δ_H(S(n))}/2.
```

If a position representation also satisfies the *explicit* assumption
`δ_H(X_i) = v_i`, the first term is the existing conventional spin current;
the second term is the torque dipole. `map_heisenbergDerivation_symmetrizedProduct` lifts this identity to the full finite
fermionic Fock space, with the bounded lift of the symmetric velocity/spin product as the conventional term.

**Important limitation:** a finite set of sampled momenta alone does not
instantiate the physical position operator `iℏ∂_p`, and a finite-dimensional
commutator does not automatically equal the momentum derivative of a band
Hamiltonian. For this momentum-grid construction, the compatibility condition and a physical
position/gauge identification remain open. A distinct finite real-space representation is
implemented below. The
identity is **conditional**, not an unconditional construction of a physical
proper spin Hall conductivity. A local source-free continuity law additionally
requires a justified torque-divergence representation; the generic
`ConservationLaw.localizationCorrectionCurrentFlux` is a *different*
correction and must not be identified with `{X_i,τ}/2` without proof.

## Conditional spin-displacement Kubo response (partial R4)

For a supplied position, replace the measured observable of the existing
finite-grid Rashba spin/charge `ResponseChannel` by the bounded one-body lift of
`dipoleDerivative`, keeping the charge source and independently supplied contact.
The generic `retardedSusceptibility_dipoleDerivative_eq_transport_add_sourceMoment`, specialized to the bounded
one-body lift and rewritten using `δ_H(X_i) = v_i`, gives the exact finite-Fock
*retarded* identity

```text
χᴿ_(dΓ δ_H{X_i,S(n)}/2, dΓ q v_j)
  = χᴿ_(J_conventional, dΓ q v_j)
  + χᴿ_(J_torque-dipole, dΓ q v_j).
```

No independent Kubo machinery or generic response-linearity theorem is
introduced. The result does not include the explicit contact variation
in `ResponseChannel.causalResponse`: the contact for each physical current
must be derived from its own source dependence before a full-response
decomposition is claimed. A finite momentum-grid position realization
and local torque-divergence/boundary conditions also remain unresolved.

## Finite momentum-block position obstruction (partial R4)

`Models.RashbaExchange.VelocityPositionObstruction` records a concrete
limitation of the pointwise momentum-grid construction. For either direction
the clean Rashba 2×2 velocity vertex has

```text
Tr(v_i(p)) = 2 p_i / m_eff.
```

By the existing finite-matrix trace cyclicity,
`Tr((i/ℏ)[H(p),X_i(p)]) = 0` for **every** pointwise 2×2 matrix
`X_i(p)`. Consequently, whenever `p_i/m_eff ≠ 0`,
`no_pointwise_rashba_position_of_nonzero_parabolic_velocity` proves
that no such matrix can realize the Rashba velocity via a Heisenberg
commutator. The no-go holds without any Hermiticity assumption on `X_i`.

This obstruction concerns **pointwise spin matrices**, not an operator
on a momentum-wavefunction space that differentiates in momentum or
mixes different grid points. It does not exclude a suitable real-space
position operator. It is an explicit reason **not** to discharge
the conditional `δ_H(X_i)=v_i` assumption by
inventing a momentum-diagonal localizer. A physical spatial or covariant
momentum-derivative representation (with boundary/gauge conditions) is
still needed before using the R4 Kubo identity as a proper spin Hall
conductivity.

## Finite real-space position and hopping commutator (partial R4)

Rather than introduce a second lattice geometry or assume a momentum-block
position, the existing `Geometry.SiteCoordinates` module provides
`SiteGeometry.directionalPosition`. It uses the physical site coordinates
and the existing site projectors,

```text
X_i = Σ_x r_i(x) |x><x|.
[H,X_i]_{xy} = (r_i(y) - r_i(x)) H_{xy}.
```

The latter identity is proved by
`Finsupp.lie_diagonalOperator_single_apply` for arbitrary one-particle
endomorphisms and directions, including locally finite hopping operators. This fixes the algebraic
real-space velocity as `(i/ℏ)[H,X_i]` with the same oriented displacement
used by geometric bond currents. It does not assert equality with the
momentum-derivative velocity of the previously sampled clean Rashba model.
A concrete Hermitian Rashba hopping discretization, connection to the
existing geometric Peierls current, and the spin-displacement/contact
response specialization remain subsequent tasks. No new generic current
framework or new source convention is introduced.

## Geometric bond current equals the position-derived current (partial R4)

The existing `Geometry.SiteCoordinates` and
`Fermionic.Lattice.GeometricCurrent` now connect the finite position
commutator to the already-defined geometric Peierls current, rather than
introducing another velocity/current implementation.

`Finsupp.lie_diagonalOperator_eq_bondSum` identifies the commutator
for arbitrary diagonal tests with the pair flux. `oneParticleChargeFluxBalance`
constructs the intrinsic source-free balance before choosing spatial positions.
Evaluating its balance at a position test gives

```text
[H,X_i] = (1/2) Σ_xy (r_i(y) - r_i(x)) bondOperator(x,y).
```

`boundedDirectionalCurrent_eq_bondSum` lifts this equality by
the existing `boundedOneBodyOperator` and bond-current bridge. In the
existing Peierls convention, with real physical parameters, it reads
`J_i = q dΓ((i/ℏ)[H,X_i])`. No equality with the sampled momentum
derivative is assumed. This is a general finite real-space hopping
identity, independent of particle spin and translation symmetry.

A concrete spinful Rashba hopping model and the spin-displacement /
torque-dipole response based on its real-space position still remain
separate milestones. Contact terms retain the existing Peierls convention.

## Real-space Rashba hopping on arbitrary finite planar lattices (partial R4)

`Models.RashbaExchange.RealSpaceHopping` takes an arbitrary finite spatial
site type, its coordinate map into the plane, a directed bond table
`Site → Site → Option (ℝ × ℝ)`, and real onsite energies and exchange
splittings. The existing `SpinfulModes.spinfulGeometry` assigns both spin
modes the same position. For target minus source displacement d, the
bond block `rashbaBondBlock` is

```text
T(d) = -t I + i c (d_y σ_x - d_x σ_y).
```

The bond table supplies (t,c), in energy and energy/length units. Absent
bonds carry no forward contribution; each unoriented bond is normally
supplied once, with the reverse generated by the adjoint. If both
orientations are supplied their contributions add. The real onsite
block is independent of bonds. The forward-table-plus-adjoint
construction proves `realSpaceRashbaHopping_hasHermitianAmplitudes` and
`realSpaceRashbaHamiltonian_isSelfAdjoint` for every finite planar
geometry, reusing the shared Hermitian hopping theorem.

The `rectangularRashbaHopping` specialization uses natural-coordinate
adjacency (open boundaries), spacing a, t=ℏ²/(2ma²), c=ℏ α_R/(2a²),
and onsite energy 4t with exchange Δ. Its intended target-forward blocks
are T_x=-t I-iλσ_y and T_y=-t I+iλσ_x, λ=ℏ α_R/(2a).
Other finite triangular, honeycomb, kagome or irregular geometries can
supply their own site positions, bonds and coefficients without changing
the Hamiltonian construction or current APIs. Matching continuum
dispersion requires geometry-specific coefficients and a separate
limit theorem; it is not asserted for arbitrary bond tables.

The shared `LinearMap.ofFiniteAmplitudes` constructs the ordinary free-module
endomorphism directly from the finite amplitude table. Position and charge current consume the same model
via `spinfulGeometry`, `SiteGeometry.directionalPosition` and
`boundedDirectionalCurrent_eq_bondSum`. No periodic-boundary
position operator, Fourier equivalence or physical spin contact response
is asserted. Physical square-lattice parameters take positive mass,
spacing and ℏ, though Hermiticity itself requires no positivity.

## Unconditional finite real-space spin-displacement identity (partial R4)

The common `QuantumTheory.ConservationLaw.dipoleDerivative` is the Heisenberg
derivative of a symmetrized position–observable dipole, with its decomposition
obtained from the existing symmetric-product commutator rule. A source-free flux
requires the source to factor through differential tests; only a representation
of the full evolution gives the corresponding coordinate current.
`QuantumTheory.ConservationLaw.map_heisenbergDerivation_symmetrizedProduct` lifts it through
any linear observable realization (including the bounded one-body lift), forming the
symmetric products **before** second quantization. The earlier momentum
spin-displacement proofs consume these shared results rather than repeat
their algebra. The separate `map_heisenbergDerivation` theorem uses a Lie homomorphism
when the generator itself is transported.

Specializing the same generic theorem to the actual `realSpaceRashbaHopping`
Hamiltonian and `SiteGeometry.directionalPosition (spinfulGeometry geometry) direction` on
an arbitrary finite planar lattice, with `v_i = δ_H X_i` and `τ_a = δ_H S_a`, gives

```text
dΓ(δ_H({X_i,S_a}/2)) = J_conventional + dΓ({X_i,τ_a}/2).
```

There is no separate hypothesis identifying a momentum derivative with a
position commutator; the velocity is derived from the same real-space
Hamiltonian. The statement is a finite global spin-displacement operator
identity, not a local source-free continuity law. A physical interpretation
takes positive ℏ, and the explicit source-dependent contact variation,
real-space mixed retarded response, stationary benchmark and bulk/DC
limits remain separate tasks.

## Real-space spin-displacement Kubo channel and Peierls variation (partial R4)

The uniform coordinate source is the exact-difference Peierls coupling
`H(A) = exp(c A X) H exp(-c A X)`, with `c = i q / ℏ`, realized on the
free module by diagonal phase multiplication. `LinearMap.peierlsDiagonalHamiltonian_eq_bondSum`
proves equality with the oriented link sum on finite sites before bounded
second quantization. This does not cover arbitrary link fluxes or a periodic
vector potential with nontrivial holonomy.

The generator is now derived directly by differentiating finite matrix entries
(`Finsupp.hasAlgebraicDerivAt_of_matrixEntries`). The source-dependent measured
current is the position commutator of the conjugated hopping; its mixed contact
follows from `HasAlgebraicDerivAt.lie_const` and linear transport. The theorem
`boundedMixedDirectionalPeierlsCurrent_eq_bondSum` retains the previous link-current
expression at every source, not only at zero.

The shared `GeometricCurrent.boundedDirectionalPeierlsHamiltonian_zero`
identifies the zero-source family with the original bounded hopping
Hamiltonian (including onsite terms).
`HasAlgebraicDerivAt.lie_const` followed by `const_smul` transports its
existing algebraic derivative through the scaled commutator with any fixed bounded observable.

For a finite spinful lattice, the existing spinful geometry gives
`D_i^a = dΓ({X_i,S_a}/2)`. With the geometric charge current B_j
and source convention H(A)=H_0-A B_j+O(A²), the proper current and
its unit-source variation are

```text
J_i^a(A) = (i/ℏ)[H(A),D_i^a]
J_i^a(0) = dΓ(δ_H({X_i,S_a}/2))
∂_A J_i^a(0) = (i/ℏ)[-B_j,D_i^a].
```

The shared `ResponseChannel.ofDisplacement` accepts the lifted displacement and source
directly, including the observation-time profile factor. The existing
`boundedDirectionalPeierlsHamiltonian_zero` and the general derivative rules
`HasAlgebraicDerivAt.lie_const` and `const_smul` establish the zero-source value
and the unit-source weak algebraic derivative for any fixed displacement;
the general `retardedSusceptibility_dipoleDerivative_eq_transport_add_sourceMoment` decomposes the mixed retarded
kernel into conventional spin and torque-dipole contributions with the same charge source.
The general `retardedSusceptibility_sameTime_eq_commutatorVariation` identifies the
contact expectation exactly with the equal-time displacement susceptibility,
including the observation-time source factor:

```text
contactExpectation(t) = f(t) χ^R_{D_i^a,B_j}(t,t).
```

Use `sourceValue = f(t)` for a causal response to profile f, and
`sourceValue = 1` when the frequency/Lehmann API has factored out the
observation-time source. Both require the same physical hbar and free
Hamiltonian as the measured current.

`finiteHoppingFreeSystem` and
`ResponseChannel.ofDisplacement` provide these
shared APIs, specialized to the actual Hermitian Rashba hopping for
any finite planar geometry. This is a finite causal response
construction, not yet a stationary-state benchmark, a norm
derivative/perturbed-expectation theorem for the full Peierls
family, a local torque-divergence law, or a bulk/DC conductivity
limit. For affine source perturbations, reuse
`ResponseChannel.hasDerivAt_sourceCoupledExpectation_zero_of_bound_retarded`
with the actual observable path, its value and derivative at zero, and the stated self-adjointness and analytic hypotheses.

**Finite-volume DC caution.** The global displacement is bounded on
each finite lattice. In a stationary state of the same finite closed
Hamiltonian, the expectation of its Heisenberg derivative vanishes.
Moreover, a spatially uniform static Peierls potential defined by
actual coordinate differences is pure gauge on an open finite lattice.
These are physical consequences to formalize as separate follow-ups,
not additional theorems proved by this channel. A nonzero fixed-volume
stationary DC proper-current expectation is therefore not a valid
acceptance criterion. Prefer a nonzero finite-frequency mixed response
benchmark and a displacement-response boundary/contact identity before
studying the order of thermodynamic and DC limits.

## Finite-observation-time displacement response boundary (partial R4)

For bounded free dynamics, `heisenbergEquation_initial` expresses the
norm derivative of the evolved displacement as the evolution of its
initial Hamiltonian commutator. `hasDerivAt_commutatorSusceptibility_lag`
therefore differentiates the lag susceptibility of a fixed displacement D
to that of its proper-current derivative J.

For z = iω−η and K(τ) = χ_{D,B}(τ,0), the common finite-time integration
by parts theorem `finiteTimeAdiabaticTransform_derivative_add_initial`
gives

```text
∫_0^T exp(z τ) K'(τ) dτ + K(0)
  = exp(z T) K(T) - z ∫_0^T exp(z τ) K(τ) dτ.
```

The generic `ResponseChannel.finiteTimeAdiabaticResponse_of_displacement`
uses the existing stationary-lag reduction and equal-time contact identity
to identify its left side with the full source-normalized response of the
channel measuring J, when its contact equals (i/ℏ)[-B,D].
The finite lattice channel uses the same hopping Hamiltonian, geometric
charge source, and unit source factor.

The upper endpoint remains at finite T. This is not a static or DC
conductivity result.

## Fixed-positive-rate infinite-observation-time displacement response (partial R4)

For η > 0, `tendsto_adiabaticFrequencyPhase_mul_of_bounded` removes
the upper boundary exp((iω−η)T)K(T) using only a uniform norm bound,
not decay of the commutator itself. For bounded free dynamics the
continuous observable orbits give an integrable damped causal kernel on
the whole line (`adiabaticIntegrable_of_bounded_pos`).
`AdiabaticIntegrable.lag` restricts it to the positive-lag commutator.

The generic `ResponseChannel.infiniteTimeAdiabaticResponse_of_displacement`
combines the finite-time contact cancellation, observation-time convergence
and uniqueness of limits to give

```text
R_J(ω,η) = (η−iω) χ^R_{D,B}(ω,η),    η > 0.
```

The common `ResponseChannel.infiniteTimeAdiabaticResponse_of_displacement`
provides this result directly, without a separate Rashba wrapper.
No extra spectral-basis, decay or integrability assumptions are needed
beyond the bounded free system, stationary expectation and positive η.
This identity is for the vector-potential source. The electric-field
normalization is applied in the following step.

## Finite-volume proper spin conductivity (partial R4)

With the existing convention A(t) ∝ exp((η−iω)t), the electric-field
factor E/A is z = iω−η. The common scalar theorem
`finiteVolumeConductivityFromVectorPotential_neg_factor` cancels the
opposite factor in R_J, provided the physical volume V is positive and
the complex driving rate is nonzero. Thus for η > 0,

```text
σ^a_ij(ω,η) = R_J/(V z) = −χ^R_{D_i^a,B_j}(ω,η)/V.
```

`ResponseChannel.ofDisplacement` packages the derivative and unit-source contact for any
bounded displacement and source. `displacementConductivity_eq` applies to any stationary
bounded free system. The finite hopping channel instantiates it using the second-quantized
displacement and geometric charge source; the spin specialization gives the proper spin Hall component.
The sign follows the repository's source and Fourier conventions.

For supplied finite energy-eigenbasis data,
`displacementConductivity_eq_finiteLehmannTable`
uses the existing `finiteLehmannTableOfEigenbasis` and
`finiteLehmannTableResponse` for D and B, rather than defining another
spectral sum or conductivity table. The contact is already accounted
for by the displacement identity.

A concrete nonzero finite-frequency benchmark, gauge-equivalence
identification, regulator removal and thermodynamic/DC limits remain
separate. No claim is made about the bulk spin Hall conductivity from
this fixed-positive-rate finite-volume equality.

## Finite open-rectangle numerical reference (partial R4)

Run `python scripts/rashba_proper_spin_benchmark.py` with NumPy.
The reference uses the actual Rashba nearest-neighbor bond formula on
a centered open 2 × 3 rectangle with one electron in its nondegenerate
lowest-energy orbital. In dimensionless benchmark units,
ℏ = q = a = t = 1, physical spin = σ_z/2 (Lean spinScale = 1), onsite energy = 4,
exchange = 1/2, Rashba bond coefficient = 1/2,
V = 6 (unit area per site), ω = 0.7, η = 0.2.
The origin is explicitly (1/2,1) relative to the uncentered rectangle;
the displacement observable depends on that choice.

The computed values are approximately

| Component | Proper spin conductivity | Conventional retarded contribution | Torque-dipole retarded contribution |
| --- | --- | --- | --- |
| yx, z spin | 0.005769607 − 0.006146039 i | 0.006481242 − 0.006775255 i | −0.000711635 + 0.000629216 i |
| xy, z spin | −0.009324397 + 0.010512987 i | −0.009317101 + 0.010542384 i | −0.000007297 − 0.000029397 i |

The torque-dipole column measures `{X_i,τ_z}/2`, not the spin torque `τ_z = δ_H(S_z)`.
Both retarded contributions use the same electric-field normalization; neither alone is a full conductivity.
`RectangleBenchmark.conductivityYX_eq_conventional_add_torqueDipole` also
includes the contact variation of each term. The contact expectation
is numerically zero at this symmetric geometry and chosen state, but the
contact operator is included in the direct calculation and checked by
differentiating the actual Peierls family. The script also checks
Hermiticity, the conventional-current plus torque-dipole decomposition, the two
conductivity routes, a nonzero antisymmetrized transverse component,
and vanishing transverse response when Rashba coupling is set to zero.

`AlgebraicFock.finiteHilbertOperator_dGamma_oneParticle` transports the
existing algebraic one-particle action to the bounded exterior-Fock
realization. This supports the singleton-sector restriction for a
subsequent exact operator-to-spectral bridge. The script is a floating-point
reference, not a Lean-certified evaluation of the concrete eigenbasis or
a proof of nonvanishing for the actual Lean Rashba channel. That exact
bridge and the bulk/DC limits remain open.

## Exact one-particle sector bridge for the finite benchmark (partial R4)

The degree-one embedding into finite occupation-Hilbert coordinates,
`AlgebraicFock.finiteHilbertOneParticleEmbedding`, is isometric for every
orthonormal one-particle basis. Its inner-product identity follows from the
existing creation/annihilation adjoint and vacuum identities.
The degree-one action follows from `finiteHilbertOperator_dGamma_oneParticle` and
`finiteHilbertOneParticleEmbedding_apply`; the isometric embedding preserves the original matrix elements.

For the finite lattice realization,
`AlgebraicFock.finiteSecondQuantization_apply_oneParticle` identifies the degree-one
restriction in any finite orthonormal basis; the canonical Euclidean basis specializes it to the lattice. The bounded
one-body Lie-homomorphism property and the existing exponential
conjugation theorem give the following equality by composing
`finiteSecondQuantization_exp_conjugate`, `finiteSecondQuantization_lie`
and `inner_finiteSecondQuantization_oneParticle`, without a separate
composite wrapper: for an arbitrary one-particle generator G and
one-body operators A, B,

```text
⟨jv, [exp(t dΓ(G)) dΓ(A) exp(−t dΓ(G)), dΓ(B)] jw⟩
  = ⟨v, [exp(t G) A exp(−t G), B] w⟩.
```

Here j is the isometric degree-one embedding. The equality is for the
actual full-Fock operators, not a numerical approximation or a
multiplicativity claim for dΓ. In particular, the single-electron
commutator kernel may be computed in the original one-particle space.
The degree-one reduction does not itself select or certify a concrete Rashba eigenstate or
establish nonzero finite-frequency conductivity. The state and ground-energy constructions
below supply the abstract spectral data and minimal-energy selection; an exact nonvanishing
certificate connected to the Lean model remains open.

## Single-electron state and finite one-particle Lehmann response (partial R4)

`DensityOperator.expectation_pure` generalizes the existing pure-observable
expectation identity to arbitrary bounded operators, including commutators.
`isStationary_pure_of_eigenvector` obtains a stationary normalized expectation
from a normalized real-energy eigenvector using the existing Heisenberg
matrix-element law.

`Fermionic.Transport.oneParticleFockState` uses the isometric degree-one
embedding, and `isStationary_oneParticleFockState` proves stationarity under
the corresponding second-quantized Hamiltonian.
`adiabaticFrequencyDomainSusceptibility_oneParticleFock` identifies the
full-Fock retarded susceptibility with the original one-particle
susceptibility for any normalized one-particle vector, without requiring
stationarity or a spectral basis. This equality of totalized transforms
does not require a positive switching rate. The positive-rate Lehmann
evaluation is the specialization
`adiabaticFrequencyDomainSusceptibility_oneParticleFock_eq_finiteLehmannTable`.
It only requires probability one at the occupied orbital; nonnegative
normalized probabilities force all other weights to vanish, as shown by
`eigenbasisNormalizedFunctional_eq_pure_of_single`. The one-body and
many-body Hamiltonians must be related by finite second quantization and
use the same hbar; these are explicit hypotheses.

This supplies the state and spectral reduction without diagonalizing the
full Fock Hamiltonian. Concrete Rashba one-body spectral data and the
nonzero exact conductivity evaluation remain to be certified, as do
regulator removal and bulk/DC limits.

## Real-space single-electron spectral construction (partial R4)

`EnergyEigenbasisLehmannData.ofSingleOccupied` constructs finite eigenbasis
data from the bounded self-adjoint Hamiltonian using Mathlib's spectral
theorem, placing unit probability on a selected eigenvector.
`finiteHoppingOneParticleFreeSystem` transports the actual real-space
hopping Hamiltonian to the one-particle Hilbert space and derives
self-adjointness by restricting the invariant one-particle sector.

`displacementConductivity_oneParticleFock_eq_finiteLehmannTable` reduces the
finite-Fock conductivity of any bounded one-body displacement derivative in a
single occupied eigenstate to the existing one-particle Lehmann table, with an
arbitrary one-body source. The Rashba benchmark supplies the transported spin
displacement and geometric Peierls charge source as its two vertices.
The contact cancellation and stationarity are inherited from the
existing theorems; no independent Fock eigenbasis is required.

This is a spectral construction, not an explicit diagonalization of the
centered open 2 × 3 benchmark. The ground-energy selection below establishes minimal energy without an explicit diagonalization.
Ground-state uniqueness, exact nonvanishing of its transverse conductivity in Lean, and the
bulk or DC limits remain separate steps.

## Centered 2 × 3 ground-state benchmark and exact matrix certificate (partial R4)

`RectangleBenchmark.occupied_energy_min` selects the last eigenvector of
Mathlib's descending spectral ordering and proves its energy is minimal.
`RectangleBenchmark.conductivityYX_eq_finiteLehmannTable` specializes the
actual Fock conductivity and its one-particle Lehmann reduction at
ω = 7/10, η = 1/5, V = 6. The geometry is centered at (1/2, 1) and
the Lean spinScale parameter is 1, giving the physical spin σ_z/2.

Run `python scripts/rashba_proper_spin_certificate.py` with SymPy for
an independent exact certificate on the explicit 12 × 12 Gaussian-rational
reference matrix. Let M = 2H, f(t) = det(t I − M), C(t) = adj(t I − M),
and s = 2(ω + iη). The numerator of the response at a simple eigenvalue λ
of M, up to the nonzero prefactor 2/(V f'(λ)), is

```text
tr(C(λ) D C(λ+s) B) f(λ−s)
+ tr(C(λ) B C(λ−s) D) f(λ+s).
```

The certificate reduces these polynomials modulo 101, sending i to 10
(10² = −1 modulo 101). The gcd of f with its derivative, the shifted
denominator product, and the response numerator is 1 in each case.
As f is monic, these modular certificates imply coprimality over the
Gaussian rationals, establishing a simple spectrum and nonzero yx
response for every singly occupied energy eigenstate of the explicit
reference matrix, in particular its ground state.

The matrix certificate is independent of the Lean implementation: the
entrywise identification with the Lean Hamiltonian and vertices, and
formalization of the adjugate/resolvent and coprimality argument, remain
open. No Lean theorem of nonvanishing or ground-state uniqueness is
claimed yet, and no floating-point result is used as a proof assumption.

## References

See the annotated entries in [`../references.md`](../references.md) for full
citations, DOI links, and caveats. In particular, primary theory provenance is
Dyakonov--Perel (1971), Sinova et al. (2004), Inoue et al. (2004), and Shi et
al. (2006); Niimi et al. (2012) is the extrinsic benchmark. Kato et al. (2004),
Kimura et al. (2007), and Ando--Saitoh (2012) are explicitly experimental
validation references.
