# Transport ownership

## Public routes

[`Transport`](../../LeanCondensedMatter/Transport.lean) imports the response, symmetry,
topology, resolvent and finite-disorder modules, not concrete [models](../../LeanCondensedMatter/Models.lean).
Import [`Transport.Analysis`](../../LeanCondensedMatter/Transport/Analysis.lean) for the full
analysis package. Individual leaves also enter through other routes: for example,
`Disorder.CollisionIntegral.Eigenbasis` imports `Analysis.BornTransitionRate`.

`Math.OperatorAlgebra.FiniteTrace` owns ordinary trace, cyclicity, matrix/operator
transport and differentiation. Response meaning and normalization belong downstream.

`LinearAlgebra.FiniteCollision` owns finite gain minus loss. The opt-in
`Geometry.AngularKernel` owns the shared dipole and quadrupole modes, their
loss ratio and the finite moment identities. Mathlib’s shifted Legendre
polynomial uses a different argument; here `P₂` acts on the scattering cosine.
The continuous chart, six-axis benchmark and kinetic closure are separate models.

## Generic owners

```text
Transport/
├── Core/          physical volume, normalization, conductivity tensor
├── OrbitalCurrent.lean   localized orbital flux and its velocity commutator
├── Topology.lean  curvature of supplied periodic Bloch projectors
├── Topology/TimeReversal.lean
│                  antiunitary partner, occupied curvature and Chern integral
├── FiniteConductivityTable.lean
│                  finite Lehmann + contact + positive-volume E-field normalization
├── FiniteConductivityTable/Eigenbasis.lean
│                  statistics-independent eigenbasis/channel-to-scalar adapter
├── OnsagerCasimir.lean   signed reciprocity of normalized transport coefficients
├── KuboSymmetry/  unitary spatial covariance of finite-time conductivity
├── Resolvent/     signed spectral regulator, physical spectral sides, self-energy algebra
├── Resolvent/Spectral.lean  regulated eigenvector and finite-projector resolvent formulas
├── Analysis/      continuum measure, radial DOS, polar Fourier, Born rates, relaxation time
├── LehmannResolvent/  one retarded pole per transition and finite spectral sums
├── Streda/        static response kernels, traces, integration, permutation decomposition
└── Disorder/      exact finite disorder, Green operators, Born, SCBA, ladder algebra
```

`Topology.TimeReversal` transports both the Hamiltonian and its supplied occupied projector.
Mathlib's real chain rule handles momentum inversion, and `Measure.measurePreserving_sub_left`
handles the reciprocal cell up to null boundaries. The model supplies the antiunitary and the cell.

`QuantumTheory.LinearResponse.TimeReversal` derives signed exchange of the Kubo
susceptibility from antiunitary covariance and stationarity, without a transport model.
`Transport.OnsagerCasimir` applies it to normalized finite-time conductivities. Away from `ω = η = 0`, signed reciprocity
holds exactly when the **expectations** of the independent contacts obey signed exchange.
Microscopic operator covariance suffices but is not necessary. With signed contact
expectations, unsigned reciprocity holds exactly when nonzero coefficients connect equal
parities, including the all-odd charge-current case.
For displacement-conjugate forces, `displacementForceResponse_reverse` instead derives
the contact from the measured displacement and source using `ResponseChannel.ofDisplacement`.
The equal-time boundary cancels, and the fixed-positive-rate force response is reciprocal
with the displacement parity product, without independent contact covariance. The finite-spectral scalar
conductivity evaluator remains under `FiniteConductivityTable` and is not a dependency of
this Kubo theorem.

`Core.ConductivityNormalization` owns both the model-independent `PositiveVolume` datum and
the finite-volume electric-field conversion. Consumers use that owner directly; the underlying
volume is independent of Hilbert-space dimension or a particular response representation.

The zero-frequency normalization identity also belongs to `Core.ConductivityNormalization`.
The fermionic normalization module handles the actual finite proper-current realization and
geometric symmetry. The statistics-independent `ResponseChannel` supplies the finite and
infinite observation-time responses; bounded free dynamics and stationarity at positive
switching rate give convergence via
`hasInfiniteObservationTimeLimit_finiteTimeAdiabaticResponse_of_bounded_stationary_pos`.
A fixed volume/electric-field normalization preserves that limit.

`FiniteConductivityTable.Eigenbasis` constructs the scalar data from a supplied eigenbasis and
response channel: measured and source operators supply the two Lehmann matrix factors, while
the observable variation supplies the contact expectation. The scalar evaluator remains
independent of operator data and channel construction.
`infiniteTimeAdiabaticResponse_conductivity_eq_finiteTable` identifies the normalized causal
response with that finite Kubo–Greenwood table at positive switching rate.

`LehmannResolvent.Finite` owns both the eigenbasis pole and its finite sum:
`infiniteTimeAdiabaticResponse_eq_lehmannResolvent` expresses the unnormalized response
as that sum plus contact. The individual resolvent identity works at either nonzero
sign of the rate, while the causal susceptibility uses positive switching.
With an occupation interpolant, `LehmannResolvent.Occupation` uses that sum without
changing the pole or contact. `finiteLehmannResolventResponse_eq_integral_add_contact`
localizes the transition intervals on
a common energy axis. Neither result identifies this integral with the static Bastin trace. Apply
`finiteVolumeConductivityFromVectorPotential` to either side of a response equality.
Setting the driving frequency to zero at positive switching is not a zero-switching or DC limit.
The conversion requires `ω ≠ 0 ∨ η ≠ 0` because the electric-field amplitude vanishes at the origin.
`finiteVolumeConductivityNormalization_ne_zero` proves that the normalization is nonzero
throughout this domain. At zero frequency the right-hand DC limit uses positive switching
rates with the filter induced by `nhdsWithin 0 (Set.Ioi 0)`.

The main semantic boundaries are:

- finite spectral index and finite Hilbert-space dimension are separate assumptions;
- ordinary operator trace is introduced only where an operator-valued kernel is traced;
- traced Bastin integrals do not by themselves define physical conductivities;
- physical prefactors, volume or continuum normalization, and limiting procedures remain explicit
  before constructing a `Core.ConductivityTensor`;
- `FiniteConductivityTable` is an electrical-conductivity adapter downstream of the generic
  `QuantumTheory.LinearResponse.FiniteLehmannTable`; the generic Lehmann evaluator does not depend
  on contact terms, physical volume, driving frequency normalization, or electric-field conversion;
- generic Transport must not acquire model-specific assumptions from
  `LeanCondensedMatter.Models`.

`QuantumTheory.LinearResponse.FiniteLehmannTable` evaluates each transition through the canonical
scalar owner `Lehmann.Transition`, independently of operator spectral reconstruction.
`Lehmann.Eigenbasis.Data` owns the Hilbert-basis data; `Lehmann.Eigenbasis.Table` adapts it to the
finite scalar table. Operator-derived response endpoints consume the transition record's
`frequencyTerm` directly rather than assembling its energy gap and weight separately.
`EnergyEigenbasisLehmannData` supplies a complete orthonormal energy eigenbasis and normalized
diagonal state probabilities. The `Eigenbasis` module and function names describe this supplied
representation; neither finiteness of the spectral index nor a pure state is assumed by that name.
The table evaluates each transition through the canonical
`finiteLehmannTableTransitionData` record. Its `.weight`, `.energyGap`, and frequency evaluation
belong to that transition data; concrete validation and conductivity adapters consume those fields.
The diagonal-weight vanishing theorem remains a canonical simplification rule, independently of
any response or physical conductivity prefactor.

Energy-based occupation laws are evaluated directly at band energies.
`QuantumTheory.Occupation.ZeroTemperature` owns the strict scalar Fermi step and its pointwise
properties. The scalar law does not require transport theory.
The same module owns zero-temperature occupied regions, Fermi surfaces,
filled/empty/partially-filled band predicates, and their correspondence to the spectral occupation
law. These are independent of response theory. `Analysis.Lorentzian.Threshold` owns strict-threshold finite-window integrals, arctangent formulas,
broadening limits, and isolated-pole weights. The general strict-threshold limit applies directly
to the zero-temperature Fermi step.

`Transport.Analysis.FermiCircle` uses the positive shift from incoming to outgoing
angle. For an interval-integrable kernel `W`, the collision multiplier is
`fourierCoeffOn W (-n) - fourierCoeffOn W 0` with the interval fixed to one turn
and real values embedded in the complex numbers. Its negative real part is the
harmonic relaxation rate. Reflection symmetry makes the multiplier real, so
cosine and sine separately have the same eigenvalue.

`Analysis.ContinuumMeasure` owns the opt-in two-dimensional physical-momentum convention
`d²p/(2πℏ)²` and its exact full-angle radial prefactor `2π/(2πℏ)²`; these are continuum conventions,
not dimension-independent transport invariants. `LeanCondensedMatter.Math.Analysis.Fourier.AngularHarmonics`
owns the reusable constant/first/second harmonic
coefficient decomposition and ordinary full-angle cancellation laws. `Transport.Analysis.PolarFourier`
consumes the same coefficient data for phase-weighted radial-axis reduction while keeping the
zeroth, first-cosine, and second-cosine kernels explicit. Model layers supply coefficient values.
`LinearAlgebra.Matrix.Pauli` owns the Pauli matrix algebra.
`Math.Analysis.Fourier.PauliHarmonics` integrates the polar Pauli sandwich and its trace
over a full turn, including the factor `2π`. Models supply propagator data and radial normalization. The opt-in mathematical
modules `LeanCondensedMatter.Math.Analysis.Fourier.PolarRadialKernels.Derivative`, `Primitive`, and
`ImproperLimit` own uniform angular bounds, finite radial differentiation, integration by parts,
and conditional improper limits without a physical momentum measure.

## Resolvent and response boundary

`QuantumTheory.LinearResponse.Response.RetardedSusceptibility` owns the commutator and causal kernels,
their stationarity laws, and linearity in the measured observable. It depends on the expectation
and free-dynamics interface rather than perturbative derivation. `ResponseChannel` consumes this
kernel directly. `KuboFormula` derives the contact from an arbitrary differentiable observable
path, and `SourceCoupling` identifies the complete causal channel response. Consumers of
channel data or frequency kernels therefore need not import the Dyson/Kubo derivation.

`Resolvent.Basic` owns the signed spectral parameter `z(E, γ) = E + iγ`, `SpectralSide`, and the
physical `E ± iη` specializations. Analytic resolvent theorems are stated at arbitrary `γ` whenever
the argument does not intrinsically depend on retarded/advanced branch semantics. The conversion
from a physical side and broadening to the analytic regulator is owned by
`SpectralSide.regulator`; physical consumers should use `side.regulator η` instead of reconstructing
its `side.sign * η` representation. `spectralParameter` and `spectralResolvent` are the canonical
side-indexed physical owners, while conventional retarded/advanced names are retained as consumed
specializations.

Generic bounded-resolvent facts belong upstream in `OperatorTheory.Spectral.Resolvent`.
`Resolvent.Spectral` specializes those facts to the arbitrary signed-regulator transport parameter
without importing response data. `Spectral.Eigenbasis` specializes this action to
`EnergyEigenbasisLehmannData` for a normalized diagonal state. The
[static Bastin trace](../../LeanCondensedMatter/Transport/Streda/TraceSpectral.lean)
uses the generic action directly: it counts the orthonormal basis vectors of each
energy level, with no state probabilities or choice of ℏ. The occupation enters only
in the energy integral.

`Resolvent.SelfEnergy` owns the representation-independent two-sided Dyson relation
`IsSelfEnergy G₀ G Σ` and its inverse-difference characterization when compatible inverses are
available.

`LehmannResolvent` uses the adapter for diagonal-state response. `Streda` owns the static Bastin kernel,
conventional I operator primitive, conventional II trace kernel, and traced response representation.
The [permutation decomposition](../../LeanCondensedMatter/Transport/Streda/PermutationDecomposition.lean)
exchanges the two operators in the traced Bastin integral,
not just their Cartesian labels. Its symmetric and antisymmetric projections give the overlap-free
surface and sea terms [of Bonbien–Manchon, §III](https://arxiv.org/pdf/2005.04678#page=3),
not conventional I and II separately. The layer also owns the representation-level
`ℏ/(2π)` trace prefactor and its composition with an explicitly supplied continuum-measure
normalization. `Core.ConductivityTensor` is independent of either representation.

## Response limits

Response limit predicates belong to `LinearResponse.Frequency.LimitOrder`, independently of a spectral
realization. At nonzero ℏ, `Lehmann.Limits` characterizes when both local orders of `ω → 0` and
`η → 0⁺` yield the algebraic static value of a finite sum. All zero-gap terms share the denominator
`η − iω`, so their weights must sum to zero, not necessarily vanish individually. Necessity uses
the ordinary frequency neighborhood, which includes `ω = 0`. Gibbs occupations give termwise
cancellation by the commutator weights in [Watzenböck et al., Eqs. (9)–(11)](https://arxiv.org/pdf/2112.02903#page=6).
This criterion is not a statement about the connected Matsubara covariance.
`Lehmann.Eigenbasis.Limits` proves the same equivalence for finite eigenbasis response after the
observation-time limit at positive rate, using `Frequency.InfiniteTime`. Evaluating `frequencyTerm`
at zero rate alone does not establish a boundary limit.

## Stationary channel response

For a real-valued external profile, the derivative theorem in `LinearResponse.Response.SourceCoupling`
uses `ResponseChannel.causalResponse` directly. Evaluating the channel requires interval
integrability of the profile times the retarded kernel. The derivative theorem derives
this from integrability of the interaction-picture perturbation on the observation interval.
The channel's `observableVariation` is the actual derivative
`A₁ = A'(0)` of the measured observable; the channel does not multiply it by the external profile again. A geometric
current with contact operator `C` supplies `A₁ = f(t) C`. At observation time the normalized cosine
profile gives `A₁ = C`, while the sine profile gives `A₁ = 0`, using the generic profile computation
rules in `LinearResponse.Frequency.AdiabaticSwitching`. Current self-adjointness is supplied by the lattice
realization, and no complex-valued Hamiltonian perturbation is introduced.

`ResponseChannel.finiteTimeAdiabaticResponse_eq_stationaryLag` owns the stationary change from
source time to nonnegative lag, including the stationary observable-variation expectation.
`ResponseChannel.infiniteTimeAdiabaticResponse` denotes the half-line lag transform plus that
contact expectation. Its observation-time convergence is proved in `LinearResponse.Frequency.InfiniteTime`,
either from explicit lag integrability or from a positive switching rate for bounded operators.
The observation-time source value is factored out; real harmonic quadratures retain their own
source-dependent contact factors.

For a finite Peierls system write `Hλ = dΓ(K) + λV` and `N = dΓ(1)`.
The Gibbs state uses `Hλ − μN` for both the lag kernel and the contact term.
At any real coupling with a self-adjoint generator and positive switching,
`peierlsLiouvilleResponse_ofReal_eq_causal` evolves the measured current with `Hλ`.
The same identity holds sample by sample before taking a weighted conductivity sum.
Each interaction vertex has equal numbers of creation and annihilation operators, so
`[N,V] = 0`. The measured one-body current also commutes with `N`.
Mathlib's `Commute.map`, `NormedSpace.exp_add_of_commute` and
`SemiconjBy.exp_neg_mul_mul_exp_eq_self` transport these relations and cancel the
shift in the Heisenberg orbit. The current and contact vertices stay fixed as λ varies.
The explicit free occupation weights and the Bastin limit here require λ = 0.

The common `ResponseChannel.ofDisplacement` uses `ConservationLaw.heisenbergDerivation` for both measured current and explicit source variation. It directly packages the lifted symmetrized
displacement and the geometric source. For charge use the displacement `q • X`.
The [Peierls channel](../../LeanCondensedMatter/SecondQuantization/Fermionic/Transport/PeierlsChannel.lean)
is this displacement channel in any one-particle basis when the added interaction
commutes with the measured position. The equality includes the mixed contact.
In site coordinates the density-density interaction satisfies this condition by
simultaneous diagonality. Mathlib's `Commute.map` transports that fact to Fock
operators, and the Lie homomorphism `finiteHilbertDgamma` transports commutators.
For equal populations within each energy eigenspace, the displacement sum rule
cancels the static spectral response against the contact. The Laurent finite part
already omits the zero-gap terms. The thermal covariance requires a separate
check that one current vanishes on the full equal-energy block.

The geometric current is the bounded lift of `LinearMap.oneParticleDirectionalCurrent`, bilinear in the Hamiltonian and direction. The mixed contact composes the same map with the negative source current before lifting, giving the double position commutator. Bond-sum identities give Peierls derivatives and covariance. The one-particle algebraic source `peierlsDiagonalHamiltonian f ℏ q A` uses the exact link difference `(f y - f x) A`: it is diagonal conjugation by mutually inverse phases. For physical real `f`, `A`, `q` and nonzero real `ℏ`, the phases have unit modulus; the complex algebraic API does not impose those conditions. Exact differences telescope around closed paths and do not encode arbitrary magnetic link flux. A general non-exact lattice gauge field and the time-dependent scalar-potential term in a change of gauge require separate model/response arguments. The zero-source link derivative is the negative bond current, and the current derivative supplies the contact; do not infer a physical gauge-equivalence or DC theorem merely from these identities. Frequency, switching-rate
and volume limits remain distinct; the finite stationary lag identity requires nonnegative
observation time.

The abstract balance is the weak test-space version of `∂ₜρ + div j = s`;
with no boundary contribution the transport pairs the flux with the differential
of the test function. The lattice `pairDifference` is the oriented graph
coboundary on all ordered pairs (compare [*Information geometry of dynamics on graphs and hypergraphs*, §3.3](https://doi.org/10.1007/s41884-023-00125-w)).
The half-weighted pair flux is a double-counting convention for antisymmetric
pair data over fields of characteristic other than two, not a locality theorem.

`QuantumTheory.ConservationLaw.conventionalCurrent` is the shared bilinear
velocity-current vertex `J(v,m) = {v,m}/2` for arbitrary transported observables.
It is definitionally the mathematical symmetric product; charge, spin, orbital,
and exchange-driven spin-pumping responses use the same API. Form a one-body
current before applying the fermionic one-body lift, which is not multiplicative.
For interface transport the regional or bond flux must be identified separately;
a supplied velocity vertex alone does not imply a local source-free balance.

The source-free intrinsic balance uses the total localized evolution on differential tests
when the source factors through them (`FluxBalanceLaw.absorbSource`). For any test in the kernel
of `d`, the evolution equals the source (`evolution_eq_source_of_differential_eq_zero`);
source absorption therefore requires the source to vanish on these tests. This constructs no
extension to all one-forms and no local current density. `FluxBalanceLaw.totalCurrentRepresentation`
combines separately supplied differential transport and source representations. A chosen density
representation additionally requires a model-specific bilinear pairing; uniqueness requires
injectivity of the paired differential-test map.
`QuantumTheory.ConservationLaw.dipoleDerivative_eq_current` identifies the dipole
derivative with the evaluation of a differential representation of that evolution.
The general `dipoleDerivative_eq_transport_add_sourceMoment` names the two terms
by their role in the symmetric-product Heisenberg derivative. The source moment
is the torque dipole when the transported observable is angular momentum.
`properCurrentConductivity_eq_transport_add_sourceMoment` carries both terms, including contact variations,
through any matching complex Lie realization at positive switching rate. Neither
identity alone establishes an origin-independent or locally conserved current.
`dipoleDerivative_add_smul_one` makes the origin dependence explicit: shifting
the position by `a • 1` adds `a • heisenbergDerivation ℏ h m` to the dipole
derivative. `map_dipoleDerivative_origin_invariant_iff` characterizes invariance
under all real shifts for a fixed linear map: it must annihilate the source.
For the equilibrium expectation this tests the average torque; for the retarded
kernel take the observable realization followed by the susceptibility at fixed
source and times. The latter tests the **torque response**, not the equilibrium
torque. This criterion does not include contact variation or shifts of the
driving perturbation. Compare [Go et al.](https://arxiv.org/abs/2407.00517),
Eqs. (3)–(5) and the discussion following Eq. (6). Shi et al.,
[Phys. Rev. Lett. 96, 076604 (2006)](https://doi.org/10.1103/PhysRevLett.96.076604),
Eqs. (2)–(5), separately require a torque-divergence representation and a boundary
condition to identify the bulk averaged current with the spin-displacement derivative.
The abstract factorization in `FluxBalanceLaw.absorbSource` does not by itself
supply those continuum boundary conditions.

`QuantumTheory.LinearResponse.Response.CorrectedCurrent`
separates the proper-current response from the localized flux response.
The latter applies `fluxRetardedResponse` to exact differentials. Its correction
`[v,[N(df),m]]/4` is a change in symmetrization order, not the torque dipole
`{X,δ_H(m)}/2` of [Go et al., Eqs. (1), (3)–(5)](https://arxiv.org/abs/2407.00517).
Both retarded-response identities allow an arbitrary linear realization into bounded operators;
that linear map need not preserve products, commutators, or self-adjointness. A physical observable
interpretation requires the corresponding reality/self-adjointness conditions separately.
The nested-flux identity fixes the representation only on exact differentials: the theorem
`exists_current_eq_symmetrized_add_correction_add_invisible` permits an additional linear map
`K` with `K.comp d = 0`. Commuting localizers eliminate the nesting correction, not the torque
source or this extension ambiguity.

[`Transport.OrbitalCurrent`](../../LeanCondensedMatter/Transport/OrbitalCurrent.lean)
applies this criterion to the [alternating orbital observable](../../LeanCondensedMatter/QuantumMechanics/AngularMomentum/Orbital.lean).
The position and momentum commutators suffice for this calculation on a common
invariant domain. The [planar wavefunction realization](../../LeanCondensedMatter/QuantumMechanics/SingleParticle/Continuum/OrbitalRotation.lean)
is independent of the velocity representation used for transport.

The finite-dimensional Gibbs covariance theorem
`finiteTimeGibbsConductivity_linearMixing` derives dynamical and state invariance
from Hamiltonian invariance under a unitary conjugation, and derives finite-time
integrability for nonnegative observation time. Its lattice specialization
`finiteTimeCrystalConductivity_pointGroup` supplies the microscopic operator
covariance from a hopping-preserving configuration symmetry.
`finiteTimeCrystalConductivity_isPlanarIsotropic_of_rotation` derives equal
longitudinal and opposite off-diagonal components from a determinant-one
linear action whose square is not the identity, in any orthonormal frame.
This covers three-, four- and sixfold rotations without choosing coordinates
for the rotation. A half-turn alone imposes no constraint, and a proper
rotation permits a Hall term. A hopping-preserving unitary reflection in
the plane forces the finite-time Hall component to vanish, including the mixed contact.

At fixed external controls, [Seemann et al., Eqs. (37)–(40)](https://arxiv.org/pdf/1507.04947#page=6)
give the same polar action on both charge-current slots, with a slot exchange
for an antiunitary symmetry. With `R` the transpose of their coordinate matrix,
`IsPlanarSymmetry` requires `R σ Rᵀ = σ` or `R σ Rᵀ = σᵀ`, respectively, not a
complex adjoint. By Mathlib's `Matrix.det_fin_two`, congruence multiplies the
alternating part by the **planar** determinant. Hence a family admits a tensor
with nonzero Hall part iff every unitary action has determinant +1 and every
antiunitary action has determinant −1 (`exists_nonzero_planar_hall_iff`).
A mirror combined with time reversal can therefore allow Hall response.
This is compatibility, not a microscopic realization of antiunitary covariance
or a rule for unequal slot representations.

## Static response and regularization boundary

`finiteConductivityTableValue_eq_subtractedLehmann` separates three contributions for
`η > 0`. For an operator response, first rewrite with
`infiniteTimeAdiabaticResponse_conductivity_eq_finiteTable` and then apply the scalar
decomposition to the resulting eigenbasis table. The regular
Kubo–Greenwood term pairs an unshifted gap with a shifted gap. Before
electric-field normalization, the other two terms are:

- `R / [ℏ(ω + iη)]`, where `R` sums `(pₙ − pₘ) Aₘₙ Bₙₘ` over **all** equal-energy pairs.
  Equal occupations suffice for `R = 0`; cancellation across pairs also suffices.
- `χ_reg(0) + ⟨C⟩`, where `regularStatic` sums only nonzero gaps. This is not a
  time integral. Vanishing of this residual requires an independent identity
  for the chosen coupling.

At fixed zero driving frequency, [`tendsto_finiteConductivityTableValue_re_zero_rate_iff`](../../LeanCondensedMatter/Transport/FiniteConductivityTable.lean)
characterizes the **real** `η → 0⁺` limit. After dividing by `−Vη`, the two real
pole terms are `−Im(R)/(Vℏη²)` and `−Re(χ_reg(0) + ⟨C⟩)/(Vη)`. The limit is finite
exactly when those two numerators vanish. It then equals `finiteLehmannDCSpectralCoefficient`:
`ℏ/V` times the sum of `(pₘ − pₙ) Im(Aₘₙ Bₙₘ)/(Eₘ − Eₙ)²`, with equal-energy terms
excluded explicitly. Vanishing of both *complex* residuals is sufficient
but not necessary for this real projection. For example, an arbitrary scalar table with
zero transition weights and contact `i` has real conductivity zero but an imaginary
`−1/(Vη)` pole; that example is not a Hermitian current contact. Neither a limit of
complex conductivity nor an interchange of frequency, rate, and volume limits is asserted.

The [finite-window interband theorem](../../LeanCondensedMatter/Transport/Streda/InterbandIntegral.lean)
uses the target-pole integral of the Bastin trace (Bastin et al. and
[Bonbien–Manchon, Eq. (5)](https://arxiv.org/abs/2005.04678)).
The width-scaled complex source double pole and the intervals separated from
both poles have zero limiting integrals for a continuous weight. Thus
[`tendsto_finiteInterbandBastinSum_eq_lehmannDCSpectralCoefficient`](../../LeanCondensedMatter/Transport/Streda/LehmannLimit.lean)
directly sums the complete finite-window limits over distinct energy pairs
with continuous sampled occupations, disjoint pole windows and the trace
prefactor `ℏ/(2πV)`. Pair exchange converts the difference of current orderings
weighted by target occupation into the occupation difference. In the difference of
the full traces under vertex exchange, the equal-energy sector cancels as a
block trace even when its individual contributions do not vanish. For the
corresponding quadratic Fock channel with common contact, this gives the same
antisymmetric limit without assuming either ordered static response vanishes.

For the finite exact-difference Peierls coupling, the sites have two commuting
coordinate operators `X,Y` and the vertices are proportional to `i[K,X], i[K,Y]`.
Writing `pᵢ=f(Eᵢ)`, at nonzero gap the two current factors cancel the squared
spectral denominator, leaving a common real factor times
`(pᵢ−pⱼ) Im(Xᵢⱼ Yⱼᵢ)`. The [finite-coordinate coefficient theorem](../../LeanCondensedMatter/Transport/Streda/LehmannLimit.lean)
can now include equal-energy pairs because their
weight difference is zero. Exchanging indices in the second term gives
`Im Tr(f(K)[X,Y]) = 0`. For example, conjugate the diagonal site coordinates
`(0,1,2,3)` and `(3,−1,2,1)` by the normalized four-site discrete Fourier matrix.
With energies `(0,0,2,5)`, sample weights `(1,1,1/2,1/4)` (not a Fermi–Dirac fit), and unit current scaling,
the nonzero ordered-pair terms are `9/32, −3/16, −3/16, −3/32, 9/32, −3/32`:
their exact sum vanishes, not each term. Sending the widths to zero in this
fixed system therefore cannot establish a nonzero metallic Hall benchmark.

Do not equate this exact finite-rate response to the separately regularized traced
Bastin kernel merely by identifying its single-particle broadening with `ℏη`.
The exact spectral measure in the Bastin derivation and a finite Lorentzian replacing it
are different objects; a controlled bridge requires spectral-measure/limit arguments.
See Bastin et al., J. Phys. Chem. Solids 32, 1811–1824 (1971),
[doi:10.1016/S0022-3697(71)80147-6](https://doi.org/10.1016/S0022-3697(71)80147-6),
and [On the delta function broadening in the Kubo–Greenwood equation](https://doi.org/10.1016/j.cpc.2020.107714).
Finite disorder averages preserve exact identities, not an unproved identification
between these regularizations.

## Disorder boundary

- **Ensemble.** `Disorder.Finite` uses `LinearMap.finiteWeightedAverage` with
  normalized nonnegative weights. It commutes with adjoints, fixed-operator
  multiplication and finite trace, not products of varying observables.
  The [ordered law of total covariance](../../LeanCondensedMatter/Math/Algebra/ConnectedCorrelation.lean)
  applies the ensemble average to `⟨AB⟩ω − ⟨A⟩ω ⟨B⟩ω`. Subtracting the product of
  averaged one-point functions instead adds their disorder covariance. See
  [Efrat–Schwartz, §III, Eqs. (5)–(7)](https://arxiv.org/pdf/cond-mat/0212602#page=6)
  for the quenched order in a scalar spin example. A four-leg expansion requires additional input.
- **Exact resolvents.** For nonzero signed regulator,
  `Disorder.Resolvent` gives configuration Dyson identities and constructs the
  inverse of the averaged Green operator on a complex Hilbert space. The same module keeps
  the exact connected two-Green insertion. Only the [trace comparison](../roadmaps/transport.md#dressed-traces-and-conductivity)
  requires finite dimension here.
- **Finite sites.** [Finite Fourier algebra](../../LeanCondensedMatter/Math/Analysis/Fourier/FiniteCyclic.lean)
  owns the normalized inverse coefficient and character-fiber maps.
  [Finite trace](../../LeanCondensedMatter/Math/OperatorAlgebra/FiniteTrace.lean)
  owns the ordered four-block trace expansion, which does not presume Wick moments.
  [Momentum meshes](../../LeanCondensedMatter/Transport/Analysis/MomentumGrid.lean)
  identify the torus representatives with the Cartesian disk strictly below Nyquist;
  the disorder modules still own local insertions, explicit fourth-moment hypotheses
  and the fixed-window crossed-trace comparison.
- **Approximations.** `Disorder.Finite` supplies the raw second moment
  `C₂(X) = E[Vω X Vω]`, a covariance for centered disorder. `Disorder.Born`
  accepts a clean Hamiltonian and a bounded linear map directly. The sign
  and adjoint results require the respective preservation laws. In
  `Disorder.SCBA`, the update estimate also accepts a supplied map.
  The finite ensemble supplies its dissipativity and adjoint laws for the
  fixed-point construction and the data for comparison with the exact average.
  See the [centered expansion](../roadmaps/transport.md#proved-disorder-chain)
  and [dissipative branch](../roadmaps/impurity-vertex-correction.md#scba-boundary).
- **Vertices.** `Disorder.Ladder` takes a bounded linear map on a complex
  normed algebra and forms `L(X) = C₂(Gᴿ X Gᴬ)`. Finite ensembles supply
  `ensemble.secondMoment` as this map.
  `Math.OperatorTheory.AffineFixedPoint` bounds the error of any trial vertex
  by its residual for a strict contraction. A closed rotation block on two
  vectors already gives a solution for a source in that pair when its shifted
  determinant is nonzero. Uniqueness in the ambient space is a separate question.
  `Math.OperatorTheory.MatrixInverse` uses Mathlib's `map_ringInverse` to identify
  matrix and operator inverses for any finite index type, including singular
  shifts. Their zero value there need not solve the affine equation.
  `Disorder.InPlaneLadder` owns the isotropic first-column formulas and the
  transverse expansion used for the two in-plane current directions.
  The commutator Ward identity in `Disorder.SCBA` needs the two oriented
  inverse identities, charge equivariance of the same map on both sides
  and invertibility of the shifted ladder. Finite SCBA solutions supply
  the inverse identities. The resulting [homogeneous consistency](../roadmaps/impurity-vertex-correction.md#conservation-bridge)
  does not establish a diffusion pole.

## Model-independent scattering foundations

`LinearResponse.Perturbation.TransitionProbability` gives a squared Dyson
matrix element at fixed time. `QuantumTheory.Disorder.Dynamics` gives the
exact mean and fluctuation equations. `Disorder.CollisionIntegral.Approximation`
bounds the finite-time errors of the Born term and free backward evolution.
`Disorder.CollisionIntegral.Kernel` defines the switched collision integral and
proves convergence at fixed positive switching rate.
`Disorder.CollisionIntegral.Eigenbasis` derives its matrix elements and rate sum rules.
In finite dimension at positive switching rate, the collision integral has
zero trace for every input by cyclicity of the outer commutator. This holds
even when the collision couples populations and coherences.
`Transport.Analysis.BornTransitionRate` takes an on-shell limit against a
supplied weight, not a discrete spectrum. `Transport.Core.ScatteringRate`
translates a damped pole's half-width into a single-particle lifetime;
`MassiveDirac.Disorder.SingleParticleRate` supplies one such Born width.
The [scattering roadmap](../roadmaps/scattering-theory.md) separates these
limits from current relaxation.

The [finite orbital-block specialization](../../LeanCondensedMatter/Transport/Disorder/CollisionIntegral.lean)
uses a free Hamiltonian scalar on each momentum block, scalar orbital-identity
impurity blocks, and a density diagonal in momentum but not necessarily in
orbital index. At positive switching rate, the diagonal momentum output of the
existing Born integral is entrywise loss minus gain, with the same real
nonnegative, symmetric transition weights as the scalar formula. Thus the
kinetic term `−J` has gain-minus-loss sign. This is a projected identity, not
invariance of the momentum-diagonal subspace for arbitrary impurity covariance,
nor a passage to a physical elastic shell as the regulator tends to zero.

## Scalar-impurity T-matrix ownership

`Transport.Disorder.TMatrix` owns the single-impurity scattering equation, norm bound and
quadratic small-strength remainder at a fixed Green loop. In any complex algebra,
`scalarImpuritySelfEnergy` uses the approximation `Σ_T = n_imp T` and
separates the mean potential `n_imp v_imp I`, the quadratic term `n_imp v_imp² G` and the
exact residual `n_imp v_imp² G² T`. This specializes [Onoda et al., Eqs. (12)–(13)](https://arxiv.org/pdf/cond-mat/0605580#page=2)
to a supplied loop, without solving the coupled Dyson equation (5).

For real strength, `star_scalarImpurityTMatrix` transports the inverse and amplitude
to the adjoint loop. The optical theorem `scalarImpurityTMatrix_sub_star`
gives \(T-T^\dagger=T(G-G^\dagger)T^\dagger\). In each scalar channel
of the [Rashba-exchange calculation](../../LeanCondensedMatter/Models/RashbaExchange/Keldysh/Metallic.lean)
this gives \(\operatorname{Im}t=|t|^2\operatorname{Im}g\) without dividing
by the impurity strength.

`Models.RashbaExchange.TMatrix` owns the dressed disk integral and axial equations
for the quadratic Hamiltonian. For the fixed-\(p_z\) model of Onoda et al.,
use `RashbaExchange.HamiltonianParameters` with \(m_\mathrm{eff}=m>0\),
\(\alpha_R=-v\) and \(\Delta=-\Delta_0\). The scalar dispersion remains in the
Dyson shift. Mathlib's `Matrix.conjTranspose_nonsing_inv` and
`intervalIntegral.intervalIntegral_conj` transport the adjoint through the inverse
and both integrals. `IsAxialTMatrixSolution.opposite` uses the same cutoff and
`QuantumTheory.spectralParameter` on opposite sides. The radial pole condition guards
the propagator at every momentum. A separate determinant guards the impurity shift.

`MassiveDirac.Disorder.TMatrix.BornDysonLoop` owns the finite-cutoff Born-Dyson loop at the
spatial origin, its zero-disorder clean-loop identity, and the Born self-energy coefficient
under W = n_imp v_imp². The physical momentum measure is attached once by the loop
realization; the mean-potential term remains separate. The MassiveDirac.Disorder umbrella
imports BornDysonLoop directly.

## Electric-field response in the Keldysh formalism

[Transport.Keldysh](../../LeanCondensedMatter/Transport/Keldysh.lean)
uses Mathlib’s complex algebra operations for the field insertions and the
inverse-propagator identity. No basis or spin dimension enters their proofs.
The finite-dimensional trace formulas use the ordered same-side and RA kernels
from `Transport.Streda`. In the clean II identity the derivative slots are
filled with negative resolvent squares. A derivative interpretation requires
a resolvent away from the spectrum. For dressed propagators these slots must
include the self-energy derivative. The occupation split does not classify
intrinsic and extrinsic mechanisms, as discussed by
[Bonbien and Manchon](https://arxiv.org/abs/2005.04678).

`Transport.Keldysh.LinearField` takes arbitrary momentum and direction types.
At each momentum, `surfaceKernel_add_seaKernel_clean` identifies the sum of
both clean kernels with the Bastin integral for a strict Fermi step on
`[a,b]` plus the surface primitive at `a`. It assumes a self-adjoint Hamiltonian,
positive broadening and `a ≤ μ ≤ b`. No measure on momentum space is required.

[Transport.Keldysh.Disk](../../LeanCondensedMatter/Transport/Keldysh/Disk.lean)
integrates these kernels over a two-dimensional momentum disk for arbitrary
current directions and a finite-dimensional state space. `diskConductivity`
applies the trace normalization and one physical momentum measure.
`LinearField.sigmaI_add_sigmaII_clean` uses
[`MeasureTheory.diskIntegral_add`](../../LeanCondensedMatter/Math/Analysis/PolarDisk.lean)
under separate angular and radial integrability hypotheses.

The [pure-cone comparison](../../LeanCondensedMatter/Models/MassiveDirac/Keldysh/Conductivity.lean)
identifies I with the Born–Dyson surface tensor for the supplied dressed vertex.
II retains the derivatives of the energy-dependent propagators.

### Rashba-exchange field response

[Models.RashbaExchange.Keldysh.TMatrix](../../LeanCondensedMatter/Models/RashbaExchange/Keldysh/TMatrix.lean)
uses the same `HamiltonianParameters` as the equilibrium calculation.
`FieldResponse.response` supplies a `Transport.Keldysh.LinearField` on the momentum plane.
The measured current carries one charge and the source carries the other.
`FieldResponse.IsResponseAt` requires separate ordered RA and RR/AA equations
for the supplied self-energies.
The surface identity dresses only the RA current and retains both bare
same-side terms. See [Onoda et al., Eqs. (18)–(28)](https://arxiv.org/pdf/0712.0210#page=6).

For a supplied axial solution, `Keldysh.Skew` computes the two circular
weights from the diagonal T matrices. `Keldysh.Circular` uses Mathlib's
periodic interval integral and the spin rotation diag(1,i) to reduce the
source and RA pair on the disk. The retarded and advanced shifts are
adjoints, so they are singular together. The explicit zero extension there
preserves the adjoint identity without a self-consistency hypothesis.
`Keldysh.Vertex` checks the solution by
substitution in the operator equation. Exchanging the two amplitudes leaves
the RA pair fixed. Its odd part is half the difference of the two results.
The two channel denominators suffice even if a conserved mode obstructs
inversion of the full ladder.

`Keldysh.Dilution` uses `ConductivityTensor.dimensionlessPair` to project the
resummed tensor. Cyclicity of the finite trace fixes the opposite phases
of the upper source and measured current. Mathlib's `starₗᵢ`,
`LinearIsometry.intervalIntegral_comp_comm` and
`LinearIsometryEquiv.integrable_comp_iff` transport adjoints through the
two real integrals. The model supplies the spin rotation and the signs
from the skew-adjoint source and the factor i in the measured trace.
Thus a single complex ladder correction determines both sheet coordinates.
Both comparisons use `IsMetallicResponse.moments_eq_sheet` in
[`Keldysh.Dilution`](../../LeanCondensedMatter/Models/RashbaExchange/Keldysh/Dilution.lean)
to identify the finite-width moments with the physical tensor.

The [single-circle calculation](../../LeanCondensedMatter/Models/RashbaExchange/Keldysh/Metallic.lean)
uses the same `FieldResponse.moments` for the Keldysh tensor and both limits.
At fixed density, continuity of the disk kernels gives the regulator limit.
For dilution, the [Lorentzian estimates](../../LeanCondensedMatter/Math/Analysis/Lorentzian/DoublePole.lean)
separate the mixed pole from the two same-side poles. Reflection cancels
the dispersive part of the retarded pole. On \([-1,1]\), \(x^2\le |x|\)
bounds the density-scaled occupied integrand by a Lorentzian of width
\(\sqrt n\), giving an integral norm at most \(\pi |M|\sqrt n\).

The occupied response uses energy derivatives of both spectral
propagators. `LinearField.SeaRegular` records differentiability throughout
the closed energy window and integrability of the resulting trace at fixed
momentum. The trace is extended by zero outside the window.
`LinearField.SeaDiskIntegrable` adds the radial and angular integrability
needed for disk conductivity. For a clean self-adjoint Hamiltonian,
`seaRegular_clean` derives energy regularity from positive broadening.

The [intrinsic reference](../../LeanCondensedMatter/Transport/Keldysh/Intrinsic.lean)
keeps the equilibrium propagators and removes both field vertices. Energy
derivatives cancel before integration. `LinearField.SeaBound` collects the
integrability and pointwise estimates for the remaining field insertions.
The [Rashba-exchange comparison](../../LeanCondensedMatter/Models/RashbaExchange/Keldysh/Intrinsic.lean)
adds bounds on the surface contraction and transport denominator.

## Concrete models

The `Models.RashbaExchange` family owns its clean Rashba-exchange Hamiltonian and spectral
identities in `Model`, `Model/Spectral`, and `Model/Interband`. `Current` extends the common
`Transport.Core.FiniteResponseParameters` bundle and supplies the signed current
vertices and ordered projector-current traces. `Operator` defines the bounded
Hamiltonian and velocity. `Model/OperatorSpectral` supplies their spectral
identities. `Response` integrates the clean Středa surface primitive and the
Bastin response over the same finite momentum disk using the trace kernels
from `Transport`.

[Models.Comparison.RashbaDirac](../../LeanCondensedMatter/Models/Comparison/RashbaDirac.lean)
relates the Rashba-exchange Hamiltonian to the Dirac cone at rotated momentum
\((-p_y,p_x)\). The scalar dispersion shifts the band energies and occupation
threshold while preserving the projectors. The [resonance energy and band
thresholds](../../LeanCondensedMatter/Models/RashbaExchange/Model/Resonance.lean)
depend on the quadratic dispersion and belong to `RashbaExchange`.

`Models.Parabolic2DEG` is the public route for the finite isotropic parabolic-band
normalization benchmark. It keeps effective mass, chemical potential, radial cutoff, positive
spectral broadening, signed charge/current convention, reduced Planck constant, and momentum-measure
normalization explicit. `Model` owns only the clean Hamiltonian and velocity;
`Response` owns the finite-response parameter bundle (using `Transport.Core.FiniteResponseParameters`),
cutoff data, charge-current vertices, and conductivity calculation. Its response kernels use
the shared transport resolvents directly. The clean Hamiltonian's
momentum-path derivative contracts velocity with the path tangent. Under the uniform substitution
`p ↦ p − qA`, the negative derivative at zero potential is the same signed current vertex
(`hasDerivAt_hamiltonianOperator_vectorPotential`). The pointwise response consumes the
common finite-broadening Středa I kernel `RA - (RR + AA)/2` through these operators.
`finiteBroadeningRadialKernel_eq_integral` identifies the radial kernel with the angular integral of
this trace times the polar Jacobian. Mathlib’s sine and cosine integrals evaluate the real current
product to `π (q p / m_eff)² δᵢⱼ`; no independent table of harmonic coefficients is needed. The reduced
finite-cutoff response remains a response-level object until the named `ℏ/(2π)` Kubo trace
prefactor is attached; only then is it exposed through `Core.ConductivityTensor`. No thermodynamic,
cutoff-removal, or zero-broadening limit is part of this benchmark.

`Models.MassiveDirac` is the public route for the massive-Dirac transport benchmark.
The clean Hall density is constructed in
`MassiveDirac.ManyBody.PointwiseHall`: at each momentum the two energy bands form a four-state
fermionic Fock system. Its normalized occupied configuration enters the existing causal Kubo
theory. The antisymmetric electric-field response has a clean switching-rate limit, whose band
coefficients agree with the independent Berry density in `Bastin.CleanLimit`. The radial
change of variables and dominated convergence do not require any Fock-space inputs. The pointwise
correspondence connects local Fock responses to the existing clean integrals,
without constructing a single global infinite-volume density operator. The same pointwise
response accepts any normalized occupation-diagonal state; pure occupied configurations and
grand-canonical Gibbs states are realizations of that API. Summing the Gibbs probabilities over
configurations containing a band gives its Fermi--Dirac occupation, so the finite-temperature
clean limit has the same band-density coefficients. This pointwise result does not interchange
the rate limit with momentum integration or a temperature limit. It does not identify
finite switching rate with a finite physical scattering width, or supply a disorder approximation.

Its explicit clean Pauli Green operator and continuum Born self-energy follow the same split as the
generic disorder layer: arbitrary-regulator definitions/theorems own the analytic calculation, while
side-indexed objects are retained only at reusable physical boundaries such as broadening limits,
Born-Dyson dressing, and RA vertex calculations. Physical-side specializations consume the canonical
`SpectralSide.regulator` conversion rather than depending on the sign representation directly.

The current-rung, ladder determinant, solved-vector, dressed-current, and momentum-integral
fixed-cutoff metallic Born-Dyson zero-broadening boundaries share one explicit
`FixedCutoffMetallicBornRegime` domain package. It owns only the common velocity, mass, probe-energy,
disorder, reduced-Planck, cutoff, metallic-shell, and cutoff-orientation data. Conductivity charge
normalization, real Born-renormalization bounds, and ladder determinant nonvanishing remain explicit
at the result boundaries that consume them; the regime package is not a replacement for the scaling
domain or for generic denominator APIs.

The Hall and longitudinal Středa radial integrals use the shared integration law for
the action of `Matrix.planarRotationBlock` via `Matrix.mulVec`. The finite-broadening
denominator identities require a nonzero retarded–advanced product at each momentum.
The endpoint proof derives this from nonzero broadening, positive disorder strength,
and a nonnegative cutoff. The fixed-disorder zero-broadening proofs use the existing
full-vector convergence law for the same action. The ordered Hall sign and the
longitudinal bare RR/AA remainder remain with their respective response constructions.

`MassiveDirac.Streda.BornLadder` groups the finite-broadening trace bridge, radial
integrands and denominator forms, and the separate longitudinal and ordered-Hall
zero-broadening/weak-disorder response boundaries. `BornLadder.LongitudinalSameSide`
owns the bare RR/AA remainder as a distinct contribution to the Středa surface response,
not as part of the singular RA ladder. These response-specific files remain separate
from the generic Born–Dyson denominator and radial-moment laws owned by `Disorder`.
`MassiveDirac.Streda` is the public umbrella for these leaves alongside
the independent `Streda.GaussianCrossed` package.

`Disorder.Propagator.BornDyson.RadialMoments` owns the finite-cutoff Born–Dyson single-pole
logarithmic integral, the retarded–advanced double-pole spectral difference with a weight
integrable on the cutoff interval, and its logarithmic specialization.
The Gaussian-crossed current uses the pointwise resolvent identity from
`Disorder.Propagator.BornDyson.Invertibility` at finite broadening. The radial
Fourier transform of the retarded minus advanced profile gives the zeroth
harmonic. Its radial derivative and traceless Hessian determine the first
and second harmonics. At the origin the isotropic diagonal current uses the
logarithmic moment from `RadialMoments`. The RR/AA same-side remainder stays
in its own response-specific module.

`Disorder.Vertex.BornDyson.DressedCurrent` owns the source-indexed dressed current,
its source evaluations, and its fixed-disorder zero-broadening insertion.
`Transport.Disorder.InPlaneLadder` derives continuity of the solved vector from
`Matrix.continuous_planarRotationBlock` and Mathlib’s `continuousAt_matrix_inv`.
The Pauli current realization belongs to `Model.Operator`.
Středa trace adapters consume these results; the same-side remainder and conductivity normalization
remain separate.

`Disorder.Vertex.BornDyson.RegulatorBoundaryIntegral` owns the common radial
factorization of the zero-broadening current-rung entries. It requires the RA denominator
product to be nonzero on the radial integration interval. The Lorentzian reduction
derives this from positive width. In the transverse limit the real renormalization
eventually falls below one as the positive disorder strength tends to zero, which
gives the same nonvanishing condition.

The massive-Dirac continuum normalization keeps each physical factor at the narrowest owner.
`Analysis.ContinuumMeasure` owns both the bare physical-momentum measure and its exact full-angle
radial prefactor. Its `weightedMomentumMeasurePrefactor` specializes to one external scalar-disorder line times
one bare physical-momentum measure independently of where angular reduction is performed, while
`Streda.ConductivityNormalization` owns the model-independent Bastin/Středa trace prefactor and its
composition with continuum normalization. Momentum-space non-crossing
responses consume the physical-momentum conductivity normalization only after their response
integral is formed. Real-space crossed Fourier blocks already contain their physical momentum
measures upstream, so a later crossed conductivity boundary must consume only the remaining
trace/current normalization rather than attach another momentum measure.

`MassiveDirac.Streda.GaussianCrossed.RealSpaceIntegral` owns the angular projection,
pointwise antisymmetric radial trace tensors, and regulated polar position-space integrals
for both crossed topologies. `MassiveDirac.Streda.GaussianCrossed.ExplicitMoments`
consumes those tensors and reduces their X/Psi antisymmetric components to explicit
K0/K1/K2 momentum moments. Intermediate harmonic reductions stay private in that owner.
`Conductivity.Hall.GaussianCrossed` consumes both the regulated integral boundary and
the explicit moments to attach physical current and trace prefactors. Ordered radial
kernels remain distinct from the antisymmetric trace used for Hall conductivity.

`Streda.GaussianCrossed.OnShell` evaluates the angular Pauli sandwich.
`Disorder.Propagator.BornDyson.RealSpace.ShellMinor` evaluates the clean
retarded/advanced radial minor using the subtracted Green moments.
Mathlib supplies interval integration, Fubini and dominated convergence.
The coincident-frequency Bessel identity and the finite-cutoff projection
in `Math.Analysis.SpecialFunctions.Bessel.FiniteHankel` use the project's
Bessel derivative and decay results. For Ψ, `RealSpace.ShellFinitePart`
retains the real part of the subtracted resolvent. The Bessel modules
`PrincipalValue`, `MixedMoment` and `MixedEndpoint` give the compact interchange,
finite-radius identity and ordered zero limit. `PairEstimate` controls the
centered difference at the pole and `ResolventTail` the two exterior intervals.
`Conductivity.Hall.GaussianCrossedLimit` evaluates both physical traces.
`Conductivity.Hall.GaussianWhiteNoise` adds the finite-width non-crossing Hall
projection and applies the fixed-disk orientation and ladder error estimates
before removing either cutoff.

`LinearAlgebra.Matrix.Pauli` owns the model-independent two-level matrix algebra.
`LinearAlgebra.Matrix.PauliRotation` supplies planar spinor rotations, while
`Analysis.Calculus.EntrywiseIntegral` supplies the general finite-entry linear functional
law for interval integrals, specialized to Pauli coordinates by the model consumers.
`Analysis.Calculus.PlanarRotationIntegral` handles the two-component planar block action.
The general law uses
Mathlib's integral linearity with explicit entrywise integrability; physical spin normalization belongs downstream. `Disorder.Propagator.BornDyson.RealSpace.RadialGreen`
owns the radial Green coefficient integration laws, while
`Streda.GaussianCrossed.RealSpace` owns the crossed-current coefficient integration laws
alongside their pointwise kernels. Both radial Green and crossed-current constructions consume the same model-independent
Pauli integration identities with explicit entrywise integrability.

Concrete models may consume generic Transport and Analysis results, but reusable mathematics or
transport infrastructure should be moved upstream rather than duplicated in a concrete model.
Bastin band, pole, and Berry calculations in both two-band models consume
`Algebra.projectorBlockTrace` with the appropriate matrix or bounded-operator trace.
Its cyclicity is independent of the model, spectral assumptions, and the choice of
measured and perturbing observables. The finite band-sum expansion uses the same
ordered block. Both models use `spectralProjectorResolvent` for finite spectral sums;
the eigenbasis Středa trace uses `scalarResolventCoefficient` directly.
The canonical top-level owner of all three concrete benchmark families is `Models`;
`Transport` contains only reusable model-independent theory.

The total coefficientwise infinite sum over a normed field and its algebraic laws belong to
`Analysis.PowerSeries.CoefficientSum`. The pinned Mathlib provides the underlying norm-summable
Cauchy-product theorems; its `PowerSeries.eval₂` requires topological nilpotence through `HasEval`,
so it does not replace coefficientwise evaluation at arbitrary arguments under explicit
convergence hypotheses. Addition, subtraction, constant and X multiplication compose `HasSum`
witnesses; Cauchy multiplication additionally requires completeness and absolute summability.
Constant and X multiplication also have unconditional total-sum laws.
These laws do not assert convergence. The Bessel analytic Wronskian consumes them alongside the
Bessel J/Y formal-to-analytic bridges; the generic module imports neither bridge.

## Import boundaries

- generic Transport must not import `LeanCondensedMatter.SecondQuantization`;
- generic `Transport` modules must not import concrete `Models` modules;
- model-specific code must not define generic Transport APIs solely for one concrete consumer.
