# Transport roadmap

Current ownership is summarized in [`../architecture/transport.md`](../architecture/transport.md).
This file tracks proved chains and open transport targets.

## Proved clean-response chain

```text
time-dependent perturbation
  → causal Kubo response
  → current/contact response
  → finite-time harmonic response
  → finite pure-point Lehmann form
  → finite-volume conductivity normalization
  → Kubo–Greenwood / Kubo–Bastin representation
  → regularized Středa surface-plus-sea response
```

The bounded resolvent layer is dimension-independent. Finite spectral sums require a finite index;
the unrestricted traces of bounded operator products in the finite spectral/Středa chain require finite dimension. Trace-class density expectations and bounded reciprocity do not. These assumptions are kept separate.

Středa response matrices are not physical conductivity tensors. Physical prefactors, volume or
continuum normalization, and required limits remain explicit before constructing
`Transport.Core.ConductivityTensor`.

## Tensor symmetry and magnetic reciprocity

`Transport.Core.ConductivityTensor` carries physical, already-normalized conductivity.
Its `symmetricComponent` and `hallComponent` are complementary index-exchange projections;
`component_eq_symmetricComponent_add_hallComponent` reconstructs the ordered component.
The former contains the longitudinal response, while the latter is the Hall response.

`ConductivityTensor.IsOnsagerReciprocal` is an **explicit hypothesis** on a family of
conductivity tensors indexed by a reversed control parameter (e.g. magnetization).
Under this hypothesis, the symmetric projection and longitudinal conductivity are even under
reversal, and the Hall projection is odd. These are algebraic consequences, not a
derivation of microscopic reciprocity.

The `Transport.Reciprocity.Data` module defines
`KuboTimeReversalData` on a complex Hilbert space with bounded Hamiltonians. It uses a
positive normalized density operator commuting with the Hamiltonian, a
Hilbert-space antiunitary inducing conjugation on bounded operators,
and the transformation laws of the Hamiltonian, density, independently selected
observables with signs of time reversal. The independently supplied contact
operators and their covariance are arguments only to the current/current
conductivity results. The canonical `DensityOperator.expectation` and `toNormalizedFunctional` APIs
supply state expectations without choosing an eigenbasis. In particular, there is no
same-label pairing requirement that would exclude Kramers systems.

`Transport.Reciprocity.Kubo` derives the reversed
Schrödinger/Heisenberg evolution, stationarity, and the reciprocal two-point
observable correlation with the product of their reversal parities. The contact
expectation obeys the same signed exchange by its required operator covariance
and Hermiticity. `conductivityFamily_reverse` proves the signed law for the
finite-time, exponentially switched response with common electric-field normalization;
`conductivityFamily_isOnsagerReciprocal_iff` characterizes ordinary unsigned reciprocity:
the opposite-parity blocks must vanish, not just for one value of the control
parameter but throughout the family. Equal-parity blocks need no such restriction.
For the sign convention compare [Jacquod et al., Table IV](https://arxiv.org/pdf/1207.1629#page=8);
the scattering conductances there are not identified with the finite-time Kubo response.
Mixed spin/orbital and charge response needs the
appropriate conjugate source/force identification and contact covariance; these are
not implied by parity alone.

For a family of displacement observables, `displacementForceResponse_reverse`
instead uses the force perturbation `-F D_j` and measured derivative of `D_i`.
The existing displacement-response integration-by-parts identity cancels the
contact boundary and yields signed reciprocity at positive switching rate and
infinite observation time. No independent contact covariance is needed in this
case. Symmetric position/spin or position/orbital displacement gives the proper
current. In the spin/charge convention of
[Shi et al., Eqs. (5), (7)–(8)](https://arxiv.org/pdf/cond-mat/0503505#page=2),
spin displacement is odd and charge displacement is even. At a control fixed by
time reversal, the spin-current response to an electric field is therefore
the **negative transpose** of the charge-current response to the conjugate spin
force. This sign concerns displacement derivatives, not a conventional spin
current chosen independently of its force. Model-specific identifications are
still required. The two-site theorem `orbitalChargeForceResponse_eq_neg_reverse`
tests the same parity product, not a transverse Hall coefficient.

The `OperatorAlgebra.Conjugation.Antiunitary` module constructs the action
`A ↦ Θ A Θ⁻¹` from a conjugate-linear isometric equivalence. It preserves
multiplication and exponentiation. Trace conjugation uses the two absolutely
summable diagonal series in antiunitarily related Hilbert bases. Here the
density operators on both sides are trace class, hence so are their products
with bounded observables. No trace per volume or limit of finite systems is involved.

The next targets are to instantiate the induced operator action in a
spin-half model with time reversal squared equal to minus identity,
derive Peierls contact covariance from a magnetic Hamiltonian family,
and prove an infinite-time Kubo limit under explicit convergence
hypotheses. No DC, zero-switching, or thermodynamic limit follows
automatically. Concrete AMR additionally requires a magnetization-dependent
Hamiltonian, model-specific conductivity response, tensor invertibility,
and the resistivity (rather than conductivity) angular comparison.
Planar Hall resistivity must not be identified with the Hall projection
of conductivity.

## Proved disorder chain

```text
finite normalized ensemble
  → exact configuration and averaged Green operators G(E,γ)
  → exact second moment C₂(X) = E[Vω X Vω]
  → averaged-Green invertibility for γ ≠ 0
  → exact self-energy Σ_exact(E,γ) = G₀(E,γ)⁻¹ - Ḡ(E,γ)⁻¹
```

The exact Green and self-energy analytic core is parameterized by the signed regulator
`z(E,γ) = E + iγ`. Physical retarded/advanced consumers specialize through the canonical
`SpectralSide.regulator` conversion. `spectralParameter` and `spectralResolvent` own the side-indexed
physical boundary; named retarded/advanced APIs are consumed specializations rather than parallel
analytic implementations.

The exact averaged Green operator is invertible for arbitrary nonzero `γ` on an arbitrary complete
complex Hilbert space. `exactSelfEnergyOfRegulator` satisfies the two-sided `IsSelfEnergy` relation
and is not identified with Born or SCBA data.

The first-Born layer is kept directly in `Disorder.Born`:
`bornSelfEnergyOfRegulator E γ = C₂(G₀(E,γ))`. No separate R/A Born routing modules or
closure/truncation API are maintained.

For *centered* finite disorder (`E[V] = 0`), the exact configuration Dyson identities give
`Ḡ = G₀ + G₀ C₂(G₀) G₀ + E[G₀ V G₀ V Gω V G₀]` at any nonzero signed regulator.
The last term is an exact cubic-in-impurity **remainder expression** (containing the exact
configuration propagator `Gω`). `Disorder.BornNormBound` proves the unconditional fixed-regulator
estimate `‖R₃‖ ≤ |γ|⁻⁴ E[‖V‖³]` and hence the same error bound for the centered second-order
Born approximation. The bound is not uniform in `γ → 0` and does not identify an exact
continuum white-noise scalar-disorder strength or yield a DC/Hall conductivity estimate.


`Disorder.TwoGreen` proves the **exact finite-ensemble two-Green decomposition**
`E[G₁ J G₂] = E[G₁] J E[G₂] + E[(G₁-E[G₁]) J (G₂-E[G₂])]`
for independently supplied signed regulators and an arbitrary bounded insertion `J`.
The connected term is a disorder covariance, not a diffuson, non-crossing vertex correction,
or an assertion that a supplied Born/SCBA ladder equals the exact connected response.
The same module derives a fixed-regulator uniform-amplitude estimate
`‖C(Gᴸ,J,Gᴿ)‖ ≤ M² ‖J‖ / (|γᴸ|² |γᴿ|²)` from the exact Dyson identity and
self-adjoint resolvent norm bounds, where `‖Vω‖ ≤ M` for all configurations.
The left factor can be recentered at its clean value because the right fluctuation has
zero mean. Applied to each test vector, the right fluctuation has mean norm at most
the radius of its clean-centered ball by the variance identity and Mathlib’s finite
Cauchy–Schwarz inequality (`Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul`).
This argument uses Hilbert-space vectors, not a Hilbert norm on bounded operators.
It needs no centering of the disorder or Gaussian statistics, but is **not** a proof of equality or closeness to a ladder
resummation and is not uniform at vanishing broadening.

`Disorder.TraceBridge` now proves that finite-ensemble averaging commutes with the ordinary
finite-dimensional operator trace and connects the exact two-Green insertion to the canonical
`twoGreenVertexTraceKernel`. This establishes the exact RA (or other two-regulator) trace
identity, not a full conductivity formula. Contact/same-side/sea response, physical normalization,
and controlled limits remain separate.

The `OperatorAlgebra.FiniteTrace` estimate `‖Tr(A)‖ ≤ (finrank ℂ H) ‖A‖`
propagates the exact connected two-Green operator-norm bound into a finite-dimensional
scalar trace comparison:
`|E[Tr(Jx Gᴸ Jy Gᴿ)] - Tr(Jx E[Gᴸ] Jy E[Gᴿ])| ≤ d M² ‖Jx‖ ‖Jy‖ / (|γᴸ|² |γᴿ|²)`.
The two-component massive-Dirac x/y-current specialization proves this with `d = 2`.
This pointwise RA trace comparison is not a dressed-vertex or DC conductivity approximation,
and does not establish momentum integration, same-side/sea/contact contributions, or an
error estimate against the model's Born-Dyson ladder.

For centered finite disorder with `‖Vω‖ ≤ M`, `Disorder.LinearizedFluctuation`
proves the configuration-to-average Green fluctuation differs from `G₀ Vω G₀`
by at most `2 |γ|⁻³ M²`. The canonical first-rung insertion
`G₀ᴸ C₂(G₀ᴸ J G₀ᴿ) G₀ᴿ` is the average of products of first Dyson insertions.
`Disorder.FirstRungNormBound` controls the exact connected two-Green insertion minus
this first rung by
`[|γᴸ|⁻³ |γᴿ|⁻² + |γᴸ|⁻² |γᴿ|⁻³] M³ ‖J‖`.
The covariance splits into two ordered errors, one for each replaced leg.
`norm_connectedOperatorInsertion_le` uses the Hilbert-space variance about deterministic
reference operators, not the worst pointwise fluctuation. The first Dyson remainder
about the clean propagator is bounded by `|γ|⁻³ M²` before centering.
The next finite-ensemble resummation step is in `Disorder.LadderNormBound` and
`Disorder.ConnectedLadderNormBound`. At fixed nonzero signed regulators and `‖Vω‖≤M`,
the exact finite second moment and clean-operator ladder obey
`‖C₂(X)‖≤M²‖X‖` and `‖L‖≤q=M²/(|γL||γR|)`.
If `q<1`, `I-L` is a unit and the vertex after `n` rungs converges to the resummed
fixed point with error at most `q^(n+1) ‖J‖/(1-q)`. For centered disorder, combining
the `n = 1` bound with
the cubic first-rung comparison yields a bound on
`‖C_LR(J)-G₀ᴸ(Γ_res-J)G₀ᴿ‖` by
`[B_L³ B_R² + B_L² B_R³] M³ ‖J‖ + B_L B_R q² ‖J‖/(1-q)`.
This controls **all finite-ensemble clean-ladder iterations** under an explicit
microscopic smallness condition, without identifying the result with the
continuum massive-Dirac Born–Dyson/SCBA ladder or a physical DC conductivity.

The cubic truncation bound compares the covariance with a single Born rung.
The additional geometric-tail estimate above controls its comparison with the resummed
finite clean ladder under `q < 1`. Neither comparison is a bound against a dressed
continuum vertex. All bounds are at fixed nonzero regulators.

The exact two-Green Středa trace also admits an algebraic decomposition of its difference from a
*supplied* dressed-vertex RA trace: left/right mean-Green mismatches plus a connected-vertex
remainder. The `Models.MassiveDirac.Streda.BornLadder.DisorderComparison` specialization compares
this exact trace with the pointwise finite-cutoff Born-Dyson **RA-dressed/bare-same-side**
candidate and keeps the RR/AA remainder explicit. It assumes neither matching microscopic
impurity statistics nor control of any mismatch, and it is not a proof that the approximation
equals the exact AHE conductivity.

The generic `Disorder.DressedTraceNormBound` now bounds the fixed-regulator exact-vs-
supplied-dressed RA trace by `d ‖J_meas‖` times three *independent* residual norms:
`‖Ḡᴸ-Gᴸ_sup‖ ‖J_src‖ |γᴿ|⁻¹`, `‖Gᴸ_sup‖ ‖J_src‖ ‖Ḡᴿ-Gᴿ_sup‖`, and
`‖C_LR(J_src)-Gᴸ_sup(Γ_sup-J_src)Gᴿ_sup‖`. The massive-Dirac Born–Dyson
surface candidate specializes `d=2` and includes the extra `‖RR/AA remainder‖`
term. This is an **a-posteriori conditional error estimate**, not a proof that
the vertex residual vanishes or is small. In particular, pointwise Hall traces
are not the momentum-integrated DC conductivity.

The explicit massive-Dirac clean Green operator, its angular/radial reduction, common continuum Born
denominator, polar-integral bridge, and finite-cutoff continuum Born self-energy use the same
arbitrary-`γ` analytic ownership. Side-indexed forms remain only where broadening-limit, Born-Dyson,
or RA vertex consumers require physical branch semantics, and those specializations consume
`SpectralSide.regulator` rather than reconstructing the sign representation where practical.

Finite-cutoff real-space Fourier reduction uses explicit full-angle zeroth, first-cosine,
and second-cosine kernels as the canonical radial intermediate. Mathlib v4.35.0 introduces
`Complex.besselJ` in `Mathlib.Analysis.SpecialFunctions.Bessel`, including integer-order
analyticity and parity laws. The project now proves the normalized zeroth-kernel bridge
`PolarRadialKernels.polarFourierZerothAngularKernel_eq_besselJ`: `K₀(z) = 2π J₀(z)` for real `z`,
using cosine moments and justified termwise integration. Consequently, the zeroth-kernel
evenness theorem can be obtained from Mathlib's integer-order Bessel parity.

The first-cosine bridge is also proved:
`PolarRadialKernels.polarFourierFirstCosineAngularKernel_eq_besselJ` gives
`K₁(z) = 2π i J₁(z)` by comparing the derivative of the J₀ bridge with the
existing derivative of the angular kernel. The needed special-function
derivative is established from Mathlib's regularized hypergeometric series.

The second-cosine bridge is also established:
`PolarRadialKernels.polarFourierSecondCosineAngularKernel_eq_besselJ` gives
`K₂(z) = -2π J₂(z)`. Its proof connects the angular-integration-by-parts
recurrence to the Bessel recurrence `2 J₁(z) = z (J₀(z) + J₂(z))`, derived
from regularized hypergeometric coefficients; the origin is handled by the
canonical angular harmonic evaluation. All three full-angle Bessel bridges
are now proved for real arguments. Retain the explicit angular-integral
definitions as the Fourier-reduction API. Do not introduce local Bessel definitions.

## Harmonic and measure boundaries

The implementation uses `AngularHarmonics.AngularHarmonicCoefficients` from `Analysis.Fourier.AngularHarmonics` as the single
constant/first/second-harmonic representation. `Transport.Analysis.PolarFourier` consumes it for phase-weighted reduction at an arbitrary polar point; concrete
massive-Dirac consumers specialize it to the radial axis where the sine and mixed channels drop out.
Continuum measure factors are kept separate from trace/current normalization.
`Analysis.ContinuumMeasure` owns both the bare two-dimensional physical-momentum prefactor and its
exact full-angle radial specialization, while `Streda.ConductivityNormalization` owns the
model-independent static Bastin/Středa trace prefactor and its composition with an explicit measure.
The massive-Dirac Born disorder stage attaches a scalar disorder line to the bare physical-momentum
measure. Crossed real-space Fourier blocks retain their momentum measure upstream.

## SCBA and ladder boundary

SCBA stores algebraic retarded fixed-point data using the same exact second-moment action
`C₂` and derives the advanced side by adjoint. The spectral label alone does not impose
dissipativity. For fixed `η > 0` and `‖C₂‖ η⁻² < 1`, the
[SCBA contraction theorem](impurity-vertex-correction.md#scba-boundary) selects a unique
dissipative solution, not an identification with the exact disorder average.

`Disorder.Ladder` owns the reusable retarded-advanced action

```text
L_RA(Γ) = C₂(Gᴿ Γ Gᴬ)
```

together with finite iteration and conditional resummation/uniqueness under the canonical
`IsUnit (1 - L_RA)` hypothesis. Separate inverse-data, one-rung, and residual-routing wrappers are
not public APIs. For the clean finite-ensemble ladder, `Disorder.LadderNormBound` proves
Neumann invertibility under `q = M²/(|γL||γR|) < 1` and bounds the resummed tail;
`Disorder.ConnectedLadderNormBound` controls the exact covariance comparison for centered disorder.
For supplied propagators the sharper second-moment norm bound in the [ladder boundary](impurity-vertex-correction.md#ladder-boundary) already gives a contraction criterion when its product is below one. SCBA well-posedness and physical dressed-ladder convergence outside the proved norm regimes remain open.
The [conditional charge-vertex Ward identity](impurity-vertex-correction.md#conservation-bridge)
in `Disorder.Ward` uses two supplied SCBA solutions for the same ensemble, a charge symmetry,
and an invertible RA ladder shift. The homogeneous insertion norm diverges as the complex
spectral separation vanishes if the charge-weighted Green jump stays bounded away from zero.
This does not establish such a family, a full electromagnetic Ward–Takahashi identity,
a momentum-dependent diffuson, or a conductivity/DC limit.

## Proved model-specific checkpoints

These Lean endpoints make physical content of the clean and finite-response
models directly discoverable. They concern the **stated model or supplied
spectral data**; none alone establishes an integrated Hall conductivity,
an exact disorder-averaged transport coefficient, or an unrestricted
thermodynamic/DC limit.

- **Periodic projector topology** ([source](../../LeanCondensedMatter/Transport/Topology.lean)).
  `QuantumTheory.Transport.Topology.PeriodicBlochProjector.berryCurvature_periodic`
  proves `Ω(k + G; u, v) = Ω(k; u, v)` for a supplied smooth, reciprocal-lattice-periodic
  orthogonal-projector family on a finite-dimensional complex Hilbert space.
  `QuantumTheory.Transport.Topology.PeriodicBlochProjector.berryCurvature_eq_pointwiseBerryCurvature_of_rankOne`
  identifies `i Tr(P [∂ᵤP, ∂ᵥP])` with the eigenvector Berry curvature when
  the **local** rank-one projector and its two derivative identities are supplied;
  it needs no global eigenvector gauge. Neither theorem constructs an occupied
  projector from a gapped Hamiltonian or proves Chern-number integrality.
- **Massive Dirac Berry curvature**
  ([symmetries](../../LeanCondensedMatter/Models/MassiveDirac/Model/Basic.lean),
  [eigenbasis bridge](../../LeanCondensedMatter/Models/MassiveDirac/Model/Berry/Bridge.lean)).
  `QuantumTheory.Models.MassiveDirac.berryCurvature_oppositeBand` and
  `QuantumTheory.Models.MassiveDirac.berryCurvature_neg_mass` respectively
  reverse the closed-form curvature on band exchange and mass reversal.
  `QuantumTheory.Models.MassiveDirac.pointwiseBerryCurvature_xy_eq_berryCurvature`
  identifies the geometric and closed-form `-s_b m v²/(2 E³)` curvature,
  **assuming `E ≠ 0`**. Unconditional closed-form algebra at `E = 0` is not
  an eigenbundle-curvature assertion at a degeneracy.
- **Rashba–exchange curvature**
  ([source](../../LeanCondensedMatter/Models/RashbaExchange/Model/Interband.lean)).
  `QuantumTheory.Models.RashbaExchange.forceMatrixBerryCurvature_eq_berryCurvature`
  matches the interband force-matrix formula with
  `-s_b Δ α_R²/(2 |d|³)` when the spin-orbit energy **does not vanish**.
- **Isotropic parabolic 2DEG**
  ([source](../../LeanCondensedMatter/Models/Parabolic2DEG/Response.lean)).
  `QuantumTheory.Models.Parabolic2DEG.finiteCutoffConductivityTensor_hallComponent_eq_zero`
  follows from scalar current exchange, not planar rotation symmetry alone.
  `QuantumTheory.Models.Parabolic2DEG.finiteCutoffConductivityTensor_component_eq_ite`
  gives the stronger `σᵢⱼ = σₓₓ δᵢⱼ` after full-angle integration at fixed cutoff and broadening.
  The [model-independent normalization](../../LeanCondensedMatter/Transport/Streda/ConductivityNormalization.lean)
  `QuantumTheory.Transport.lifetimeOfDamping_mul_lorentzianNumerator`
  needs only `η ≠ 0`. If `η` is a physical half-width and `ℏ > 0`, the lifetime in
  `τ_q (η/π) = ℏ/(2π)` is the single-particle lifetime. The transport rate has
  an extra `1 − cos θ` weight ([Das Sarma and Hwang, Eq. (11)](https://arxiv.org/pdf/1403.4256#page=5)).
  The finite regulator alone fixes neither physical lifetime; neither result takes a limit.
- **Massive Dirac Born transport lifetime in RTA**
  ([source](../../LeanCondensedMatter/Models/MassiveDirac/Conductivity/Longitudinal/BornRelaxationTime.lean)).
  `QuantumTheory.Models.MassiveDirac.zeroTemperatureRelaxationTimeLongitudinalConductivity_bornTransportLifetime_eq`
  proves the benchmark
  `σₓₓ = e² ℏ v²(ε_F²-m²) / [π W(ε_F²+3m²)]`;
  `QuantumTheory.Models.MassiveDirac.disorderStrength_mul_zeroTemperatureRelaxationTimeLongitudinalConductivity_bornTransportLifetime_eq`
  proves the corresponding finite `W σₓₓ` coefficient.
  Assumptions include `v ≠ 0`, `ℏ > 0`, `W > 0`, and `|m| < ε_F`.
  These are Born-lifetime **RTA benchmark** identities, not an equality with
  exact disorder-averaged Kubo–Středa conductivity.

## Collision and relaxation-time boundary

The collision equation is a kinetic model, distinct from an exact quantum
disorder average. [FiniteCollision](../../LeanCondensedMatter/Math/LinearAlgebra/FiniteCollision.lean)
proves that the finite gain-minus-loss operator conserves the unweighted sum
for every input exactly when the total incoming and outgoing weights agree
at each state (`sum_finiteCollision_eq_zero_iff`). Symmetry is sufficient,
not necessary. This is not the SCBA charge Ward identity.

[Transport.Analysis.FermiSurface](../../LeanCondensedMatter/Transport/Analysis/FermiSurface.lean)
uses the normalized full-circle angular mean and a supplied kernel W:

```text
C_W f(φ) = mean_θ W(θ) [f(φ + θ) - f(φ)]
r_tr = mean_θ W(θ) (1 - cos θ).
```

For continuous W with reflection symmetry, `circleCollision_firstHarmonic`
proves that a cos φ + b sin φ is an eigenmode of C_W with eigenvalue −r_tr.
The total loss rate is the unweighted mean of W; it need not equal r_tr.
`circleCollision_stationary_electricField` gives the stationary first-harmonic
solution with lifetime τ when prefactor × r_tr × τ = 1, and
`circle_electricField_current_eq` evaluates its current as
E q² ν v² τ/2. This is a derived solution of the supplied stationary shell
equation, not a relaxation-time ansatz for an arbitrary distribution.

The [Massive Dirac transport rate](../../LeanCondensedMatter/Models/MassiveDirac/Disorder/TransportRate.lean)
specializes the scalar-disorder projector overlap to that collision eigenmode.
For nonzero Fermi energy the rate ratio is
r_tr/r_sp = (ε_F² + 3m²)/(2(ε_F² + m²)) when r_sp is nonzero;
the proved multiplicative identity also holds at zero disorder.
`stationaryBornFermiCircle_current_eq` in
[BornRelaxationTime](../../LeanCondensedMatter/Models/MassiveDirac/Conductivity/Longitudinal/BornRelaxationTime.lean)
establishes the driven equation and the Born-RTA current for positive ℏ,
positive disorder, nonzero velocity and |m| < ε_F. This supplies the transport
lifetime inside the kinetic model; a generic supplied lifetime in
`Transport.Analysis.RelaxationTime` remains phenomenological unless so identified.
The weak-disorder comparison quantity at fixed metallic parameters is W σxx,
not a finite limit of σxx at W = 0.

## Open targets

The following targets have distinct mathematical endpoints; the detailed
[impurity roadmap](impurity-vertex-correction.md) owns the disorder/vertex
assumptions.

- **R047 — disorder approximation:** extend SCBA and dressed-ladder control
  beyond the contraction regimes, and match microscopic continuum disorder.
- **R048 — diffuson:** construct a suitable limiting Green/vertex family and
  obtain the finite-momentum and frequency dependence and diffusion coefficient.
  A homogeneous Ward divergence alone is insufficient.
- **R052 — kinetic bridge:** derive the stationary shell collision equation from
  microscopic dynamics or Kubo vertices; relate its transport lifetime and
  Born-RTA current to the microscopic response. A diffuson derivation is one
  possible route, not an assumption of the existing shell theorem.
- **R031 — conductivity identification:** justify the broadened spectral
  representation of microscopic Kubo response, control the dressed-trace
  residuals and same-side/sea/contact terms with explicit normalization, and
  connect the resulting full response to a physical conductivity tensor.
- **R032 — limits:** trace per unit volume and controlled thermodynamic,
  frequency, switching-rate, broadening and weak-disorder limits. Keep their
  ordering explicit, and compare the scaled microscopic longitudinal
  coefficient with R052 when appropriate.
- Crossed-diagram, weak-localization, skew-scattering, and side-jump extensions;
  unbounded Hamiltonian/current/position operators and gauge equivalence.

## Spin Hall specialization

The spin-Hall-specific model, current-definition, disorder-vertex, and inverse-
response work is tracked separately in the [spin Hall roadmap](spin-hall.md).
The generic current/source architecture is documented in
[transport ownership](../architecture/transport.md); the spin-Hall roadmap
covers Rashba and impurity specializations without duplicating generic
transport targets.
