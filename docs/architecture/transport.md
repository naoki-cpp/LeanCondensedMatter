# Transport ownership

Generic transport theory is upstream of concrete models. This note records stable ownership
boundaries; implementation history belongs in Git history, not here.

## Public routes

```text
LeanCondensedMatter.Math.Analysis
        ↓
LeanCondensedMatter.Transport
        ├── Core
        ├── Resolvent
        ├── KuboBastin
        ├── Streda
        ├── Scattering
        └── Disorder

LeanCondensedMatter.Transport.Analysis   (opt-in analytical utilities)

LeanCondensedMatter.Models
        ├── MassiveDirac
        ├── Parabolic2DEG
        └── RashbaExchange
```

`LeanCondensedMatter.Transport` does not import concrete `Models` or the opt-in
`Transport.Analysis` package. Representation-independent analysis such as finite-dimensional trace,
generic spectral resolvent algebra, and Lorentzian analysis stays under `LeanCondensedMatter.Math.Analysis`.
`OperatorAlgebra.FiniteTrace` owns the continuous ordinary trace, cyclicity, matrix/operator
transport, and differentiation laws. Transport consumers attach response meaning and normalization
separately; the trace module has no disorder or conductivity semantics.

The opt-in mathematical `Geometry.FiniteAngularKernel` owns finite gain-minus-loss
operators, supplied angular moments, and their mode eigenvalue identities. Physical kinetic
closures remain model-owned.

## Generic owners

```text
Transport/
├── Core/          physical volume, normalization, conductivity tensor
├── FiniteConductivityTable.lean
│                  finite Lehmann + contact + positive-volume E-field normalization
├── FiniteConductivityTable/Eigenbasis.lean
│                  statistics-independent eigenbasis/channel-to-scalar adapter
├── OnsagerCasimir.lean   signed reciprocity of normalized transport coefficients
├── KuboSymmetry/  unitary spatial covariance of finite-time conductivity
├── Resolvent/     signed spectral regulator, physical spectral sides, self-energy algebra
├── Spectral/      response-neutral adapters from supplied spectral data to resolvent algebra
├── Analysis/      continuum measure, radial DOS, polar Fourier, Born rates, relaxation time
├── KuboBastin/    Lehmann-to-resolvent response algebra and finite spectral sums
├── Streda/        static response kernels, traces, integration, permutation decomposition
└── Disorder/      exact finite disorder, Green operators, Born, SCBA, ladder algebra
```

`QuantumTheory.LinearResponse.TimeReversal` derives signed exchange of the Kubo
susceptibility from antiunitary covariance and stationarity, without a transport model.
`Transport.OnsagerCasimir` applies it to normalized finite-time conductivities. The finite-time proof
assumes signed covariance of the independent contacts. Unsigned reciprocity holds exactly when nonzero
coefficients connect equal parities, including the all-odd charge-current case.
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

`Transport.KuboBastin.Finite.infiniteTimeAdiabaticResponse_eq_bastinSpectral` identifies the
same unnormalized channel response with its spectral resolvent representation.
The existing generic occupation-resolved and common-energy response equalities then apply
without any lattice, spin, charge or Fock-specific conductivity wrapper. Apply
`finiteVolumeConductivityFromVectorPotential` to either side of a response equality.
Setting the driving frequency to zero at positive switching is not a zero-switching or DC limit.
The normalization is a totalized inverse: at `ω = η = 0` it is zero by Lean's inverse convention,
not a physical DC conductivity. `finiteVolumeConductivityDenominator_ne_zero` requires
`ω ≠ 0 ∨ η ≠ 0`.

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

`Analysis.ContinuumMeasure` owns the opt-in two-dimensional physical-momentum convention
`d²p/(2πℏ)²` and its exact full-angle radial prefactor `2π/(2πℏ)²`; these are continuum conventions,
not dimension-independent transport invariants. `LeanCondensedMatter.Math.Analysis.Fourier.AngularHarmonics`
owns the reusable constant/first/second harmonic
coefficient decomposition and ordinary full-angle cancellation laws. `Transport.Analysis.PolarFourier`
consumes the same coefficient data for phase-weighted radial-axis reduction while keeping the
zeroth, first-cosine, and second-cosine kernels explicit. Model layers supply coefficient values;
Model-independent Pauli algebra belongs to `LinearAlgebra.Matrix.Pauli`; propagator data and
physical radial normalizations remain model-owned. The opt-in mathematical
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
without importing response data. `Spectral.Eigenbasis` is the neutral adapter that combines this
generic resolvent action with `EnergyEigenbasisLehmannData`; Kubo–Bastin and Středa both consume that
adapter rather than owning duplicate pure-point spectral proofs.

`Resolvent.SelfEnergy` owns the representation-independent two-sided Dyson relation
`IsSelfEnergy G₀ G Σ` and its inverse-difference characterization when compatible inverses are
available.

`KuboBastin` owns the finite/pure-point response algebra built on that spectral adapter. `Streda` owns the static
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
uses `ResponseChannel.causalResponse` directly. Its `observableVariation` is the actual derivative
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

The common `ResponseChannel.ofDisplacement` uses `ConservationLaw.heisenbergDerivation` for both measured current and explicit source variation. It directly packages the lifted symmetrized
displacement and the geometric source. For charge use the displacement `q • X`.
`boundedChargeResponseData_eq_properCurrent` in the fermionic conductivity normalization module
identifies all three bond-sum charge response fields with this specialization, including the mixed
Peierls contact. The geometric current is the bounded lift of `LinearMap.oneParticleDirectionalCurrent`, bilinear in the Hamiltonian and direction. The mixed contact composes the same map with the negative source current before lifting, giving the double position commutator. Bond-sum identities give Peierls derivatives and covariance. The one-particle algebraic source `peierlsDiagonalHamiltonian f ℏ q A` uses the exact link difference `(f y - f x) A`: it is diagonal conjugation by mutually inverse phases. For physical real `f`, `A`, `q` and nonzero real `ℏ`, the phases have unit modulus; the complex algebraic API does not impose those conditions. Exact differences telescope around closed paths and do not encode arbitrary magnetic link flux. A general non-exact lattice gauge field and the time-dependent scalar-potential term in a change of gauge require separate model/response arguments. The zero-source link derivative is the negative bond current, and the current derivative supplies the contact; do not infer a physical gauge-equivalence or DC theorem merely from these identities. Frequency, switching-rate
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

The finite-dimensional Gibbs covariance theorem
`finiteTimeGibbsConductivity_linearMixing` derives dynamical and state invariance
from Hamiltonian invariance under a unitary conjugation, and derives finite-time
integrability for nonnegative observation time. Its lattice specialization
`finiteTimeCrystalConductivity_pointGroup` supplies the microscopic operator
covariance from a hopping-preserving configuration symmetry. For a planar rotation
with nonzero sine, `ConductivityTensor.planarRotationInvariant_iff_isPlanarIsotropic`
identifies that constraint with equal longitudinal and opposite off-diagonal
components. This covers three-, four- and sixfold rotations. A half-turn alone
imposes no constraint, and no proper rotation excludes Hall response.

## Static response and regularization boundary

`FiniteConductivityTable.finiteConductivityTableValue_eq_subtractedLehmann` proves the
exact finite spectral subtraction at positive switching rate. The normalized physical
channel theorem in `FiniteConductivityTable.Eigenbasis` uses the existing Lehmann response
and its actual contact. This subtraction assumes equal occupations within degenerate
eigenspaces, a stronger condition than cancellation of the total zero-gap weight. The static
residual is `χ(0,0) + ⟨C⟩`, where the zero-rate value is the algebraic Lehmann evaluation,
not an unsubtracted time integral. The conventional subtracted Kubo–Greenwood term has
one unshifted energy gap and one shifted gap. A static contact cancellation requires
an independently proved physical identity (for example from a consistent gauge coupling).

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

```text
Finite ──→ Resolvent ──→ AveragedSelfEnergy
  │            │
  └──→ Moments ├──→ Born
               ├──→ Ladder
               └──→ SCBA
```

`Disorder.Finite` owns the normalized finite ensemble. `Disorder.Resolvent` owns exact clean,
configuration, and averaged Green operators at arbitrary signed regulator `γ`. Exact configuration
Dyson expansions are owned at arbitrary nonzero `γ`; physical consumers specialize the regulator
locally when branch semantics are required.

`FiniteDisorderEnsemble.average` specializes the mathematical weighted-sum map
`LinearMap.finiteWeightedAverage` (`Math/LinearAlgebra/FiniteAverage.lean`) to the ensemble's
normalized real weights. Norm estimates belong to `Math/Analysis/Inequalities/FiniteAverage.lean`.
The general map and bilinear centering laws apply to arbitrary complex
modules; trace and fixed-operator multiplication use the same linear-map law. Real ensemble weights also
make operator adjunction commute with averaging. Averaging does not factor products of two
configuration-dependent observables. The ensemble-independent connected two-point subtraction belongs to
`connectedCorrelation`. Its definition requires only a
functional and ordered multiplication of observables, not Gibbs, KMS, or Gaussianity.
For a normalized expectation it is the physical second cumulant; normalization makes
identity insertions vanish.
`Disorder.ConnectedCorrelation` takes a scalar-valued function on any multiplicative domain for each
configuration and averages the connected subtraction **after** evaluating each configuration's function.
Normalization and linearity are not needed for these identities; physical expectations specialize them.
The disconnected product remains inside the average; its difference from the product of
separately averaged one-point functions is the disorder covariance. A four-leg expansion
must be supplied explicitly.
The module needs neither a Fock-space realization nor spectral data or a conductivity definition;
an eigenbasis density state can be supplied by a physical consumer.

`LinearAlgebra.FiniteAverage` owns the scalar and commuting-element identities for
weighted algebra sandwiches. `Disorder.Moments` owns the exact second-moment action `C₂(X) = E[Vω X Vω]` and centered-disorder
data.

`Disorder.AveragedSelfEnergy` is exact: at arbitrary nonzero `γ` it proves invertibility of the exact
averaged Green operator on an arbitrary complete complex Hilbert space and defines
`exactSelfEnergyOfRegulator = G₀⁻¹ - Ḡ⁻¹`, satisfying `IsSelfEnergy`.

`Disorder.Born` owns `bornSelfEnergyOfRegulator`, the conventional first-Born self-energy obtained by
applying the exact second-moment action to the clean Green operator at arbitrary `γ`.

`Disorder.SCBA` records supplied algebraic self-consistent approximation equations and derives
their side-indexed consequences. The second-moment map represents the centered covariance only
for centered disorder. The retarded/advanced labels specify the regulator and adjoint convention;
the Green and self-energy spectral-sign conditions are equivalent but not automatic.
The exact bounded resolvent has the time-evolution representation in `Transport.Resolvent.Basic`;
at fixed positive broadening a contractive second-moment update constructs a dissipative SCBA
solution under `‖C₂‖ η⁻² < 1`. For centered disorder and a supplied SCBA Green operator
with the appropriate dissipativity sign, `norm_averagedGreen_sub_green_le_of_centered`
bounds the difference from the exact averaged resolvent by its cubic Born remainder and a
fourth-order term. The estimate is not uniform as the regulator tends to zero. No global
Stieltjes-transform representation or unconditional zero-broadening limit is proved for SCBA. `Disorder.Ladder` owns the RA kernel for supplied Green operators and the generic
fixed-point/resummation algebra for bounded complex-linear endomorphisms. Conditional resummation
and uniqueness use the canonical `IsUnit (1 - L)` hypothesis on the space where the ladder is
represented; no geometric-series convergence is assumed. Concrete invariant subspaces, such as the
massive-Dirac in-plane Pauli coefficient space, may therefore use the same resummation theorem after
proving their restricted shift is a unit. The disorder layer does not expose separate inverse-data,
one-rung, or residual routing APIs. The separate `Disorder.Ward` layer proves conditional
charge-vertex consistency and a homogeneous charge-insertion norm divergence along supplied
SCBA families; see the [conservation bridge](../roadmaps/impurity-vertex-correction.md#conservation-bridge). Neither result supplies a momentum-dependent diffuson or DC conductivity.

## Model-independent scattering foundations

`Transport.Analysis.BornTransitionRate` gives the Lorentzian transition kernel and
its on-shell limits for supplied continuous weights. `Disorder.QuantumKinetics` supplies
finite-ensemble matrix elements, not a continuum density.

`QuantumTheory.ScatteringRate` owns the scalar half-width/rate/lifetime convention and the
squared scalar damped-pole amplitude law. These facts do not require a Dirac band or an impurity
ensemble, and they do not identify arbitrary exact dynamics with exponential decay.
`MassiveDirac.Disorder.SingleParticleRate` supplies the model's Born damping as its input;
model consumers use the generic lifetime directly rather than a second model-named reciprocal.

`LinearResponse.Perturbation.TransitionProbability` takes matrix elements of the existing Dyson
first variation and proves the leading squared transition weight at fixed finite time for
orthogonal vectors. For normalized vectors under unitary evolution this is the corresponding
transition probability. This finite-time, weak-coupling statement is separate from a golden-rule
rate, which needs a continuous final-state measure and an appropriately justified long-time limit.
The static-eigenstate reduction uses individual free eigenvector phases from Dynamics.Eigenstate
and the mathematical finite-time integral from Analysis.Fourier.OscillatoryIntegral; it yields both the
nonresonant sine kernel and the resonant quadratic-in-time squared amplitude without a full basis.
The remaining steps are recorded in [the scattering-theory roadmap](../roadmaps/scattering-theory.md).

## Scalar-impurity T-matrix ownership

`Transport.Disorder.TMatrix` owns the single-impurity scattering equation, norm bound and
quadratic small-strength remainder at a fixed Green loop. In any complex algebra,
`scalarImpuritySelfEnergy` uses the approximation `Σ_T = n_imp T` and
separates the mean potential `n_imp v_imp I`, the quadratic term `n_imp v_imp² G` and the
exact residual `n_imp v_imp² G² T`. This specializes [Onoda et al., Eqs. (12)–(13)](https://arxiv.org/pdf/cond-mat/0605580#page=2)
to a supplied loop, without solving the coupled Dyson equation (5).

MassiveDirac.Disorder.TMatrix.BornDysonLoop owns the finite-cutoff Born-Dyson loop at the
spatial origin, its zero-disorder clean-loop identity, and the Born self-energy coefficient
under W = n_imp v_imp². The physical momentum measure is attached once by the loop
realization; the mean-potential term remains separate. The MassiveDirac.Disorder umbrella
imports BornDysonLoop directly.
## Concrete models

The `Models.RashbaExchange` family owns its clean Rashba-exchange Hamiltonian and spectral
identities in `Model`, `Model/Spectral`, and `Model/Interband`. The finite-response bundle
and momentum disk live in `Current`, using `Transport.Core.FiniteResponseParameters`. The clean bounded Hamiltonian and velocity are defined in `Operator`; their band-projector
spectral identities are in `Model/OperatorSpectral`. The signed charge and bounded current
vertices, including ordered projector-current traces, live in `Current`; retarded/advanced
resolvents are in `Green`. Berry/force-matrix bridges and finite Bastin/Středa response stay
in model-owned downstream modules. Generic trace, measure, and conductivity constructions remain upstream
under `Transport`.

`Models.Parabolic2DEG` is the public route for the finite isotropic parabolic-band
normalization benchmark. It keeps effective mass, chemical potential, radial cutoff, positive
spectral broadening, signed charge/current convention, reduced Planck constant, and momentum-measure
normalization explicit. `Model` owns only the clean Hamiltonian and velocity;
`Green` owns the finite-response parameter bundle (using `Transport.Core.FiniteResponseParameters`),
cutoff data, and finite-broadening scalar/operator resolvents; and `Response` owns
charge-current vertices together with the finite conductivity calculation. The clean Hamiltonian's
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
coefficients equal the canonical Berry density. `Bastin.CleanLimit` uses these coefficients as
the clean local density; radial change-of-variables and dominated-convergence consumers use its
proved Berry representation. This connects local Fock responses to the existing clean integrals,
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
`inPlaneLadderAction` from `Transport.Disorder.InPlaneLadder`. Their fixed-disorder zero-broadening proofs use
the existing full-vector convergence law for the same action. The ordered Hall sign and the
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
logarithmic integral, the arbitrary-weight retarded–advanced double-pole spectral difference,
and its logarithmic specialization. These are model-level denominator identities independent
of a particular response channel. The Gaussian-crossed K0/K2 current harmonics
consume the common owner directly, rather than importing the longitudinal same-side
Středa remainder merely to obtain a radial logarithmic primitive. The RR/AA
same-side remainder stays in its own response-specific module.

`Disorder.Vertex.BornDyson.DressedCurrent` owns the source-indexed dressed current,
its source evaluations, and its fixed-disorder zero-broadening insertion. Continuity of the in-plane coefficient action belongs to `Transport.Disorder.InPlaneLadder`;
the Pauli current realization belongs to `Model.Operator`.
Středa trace adapters consume these results; the same-side remainder and conductivity normalization
remain separate.

`Disorder.Vertex.BornDyson.RegulatorBoundaryIntegral` owns the common radial
factorization of the zero-broadening current-rung entries. The weak-disorder Lorentzian reduction
and the scaled transverse limit consume that identity, while keeping their distinct limit arguments
and assumptions local.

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

`LinearAlgebra.Matrix.Pauli` owns the model-independent two-level matrix algebra.
`LinearAlgebra.Matrix.PauliRotation` supplies planar spinor rotations, while
`Analysis.Calculus.EntrywiseIntegral` supplies the general finite-entry linear functional
law for interval integrals, specialized to Pauli coordinates by the model consumers. The law uses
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
