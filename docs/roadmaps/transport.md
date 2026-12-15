# Transport roadmap

See [transport ownership](../architecture/transport.md) for module boundaries and the
[spin Hall roadmap](spin-hall.md) for Rashba currents and inverse response.

## Proved clean-response chain

**Causal response.** The [bounded Kubo formula](../../LeanCondensedMatter/QuantumTheory/LinearResponse/Response/KuboFormula.lean)
is a first variation at zero coupling, with a differentiable observable, bounded
interaction and the stated integrability and a.e. self-adjointness hypotheses.
The observable variation supplies the contact term. For bounded free dynamics
and a stationary expectation, the [observation-time limit](../../LeanCondensedMatter/QuantumTheory/LinearResponse/Frequency/InfiniteTime.lean)
exists at fixed switching rate `η > 0`.

With a finite energy eigenbasis and diagonal state, the same channel has two descriptions:

- [`infiniteTimeAdiabaticResponse_eq_bastinSpectral`](../../LeanCondensedMatter/Transport/KuboBastin/Finite.lean):
  spectral resolvent sum plus contact;
- [`infiniteTimeAdiabaticResponse_conductivity_eq_finiteTable`](../../LeanCondensedMatter/Transport/FiniteConductivityTable/Eigenbasis.lean):
  the Lehmann sum plus contact, divided by `V(iω − η)` for positive volume `V`.

After the long-time limit, [both local orders of `ω → 0` and `η → 0⁺`](../../LeanCondensedMatter/QuantumTheory/LinearResponse/Lehmann/Eigenbasis/Limits.lean)
give the algebraic static **susceptibility** iff the **sum** of the zero-gap
transition weights vanishes. This is not a limit after division by `V(iω − η)`.

**Regularized Středa identity.** [Integration by parts](../../LeanCondensedMatter/Transport/Streda/Integration.lean)
splits a finite-window energy integral into conventional surface and sea terms.
For the [finite-dimensional traced kernels](../../LeanCondensedMatter/Transport/Streda/TraceRepresentation.lean),
`TracedStredaAnalyticData` requires a self-adjoint Hamiltonian, positive spectral
broadening, a continuous occupation differentiable in the interior with integrable
derivative, and a vanishing endpoint term for the chosen current pair.
`RegularizedStredaRepresentation.response_eq_energyIntegral` is an **input**:
identifying this broadened integral with microscopic response is R031.
Switching and spectral broadening are not interchangeable.

## Tensor symmetry and magnetic reciprocity

[`ConductivityTensor`](../../LeanCondensedMatter/Transport/Core/ConductivityTensor.lean)
splits an ordered component into symmetric and antisymmetric (Hall) parts.
Unsigned `IsOnsagerReciprocal` makes the symmetric part even and the Hall part
odd under control reversal. Neither tensor projection supplies physical normalization.

[`KuboTimeReversalData`](../../LeanCondensedMatter/Transport/Reciprocity/Data.lean)
uses bounded Hamiltonians, stationary trace-class densities, and an antiunitary
transforming both families and each observable with its prescribed parity.
No choice of paired eigenvectors or restriction on the antiunitary square is required.
The [signed exchange laws](../../LeanCondensedMatter/Transport/Reciprocity/Kubo.lean)
distinguish two source conventions:

- `conductivityFamily_reverse` needs signed covariance of the independent
  Hermitian contacts. At finite duration the reversed transpose carries the
  product of the observable parities. `conductivityFamily_isOnsagerReciprocal_iff`
  gives unsigned reciprocity exactly when all opposite-parity blocks vanish
  throughout the family. Compare [Jacquod et al., Table IV](https://arxiv.org/pdf/1207.1629#page=8)
  for the signs, not an identification with scattering conductances.
- `displacementForceResponse_reverse` uses perturbation `−F D_j` and measured
  derivative of `Dᵢ`. Its contact cancels the lower boundary at infinite
  observation time and positive switching rate. Odd spin and even charge
  displacements give a **negative transpose** at a reversal-fixed control
  ([Shi et al., Eqs. (5), (7)–(8)](https://arxiv.org/pdf/cond-mat/0503505#page=2)).
  The [two-site orbital example](../../LeanCondensedMatter/Models/OrbitalTransport/TwoSite.lean)
  realizes that parity product, not a transverse Hall coefficient.

Open: instantiate spin-half reversal with `Θ² = −I`, derive magnetic Peierls
contact covariance, and specialize the channel limit to the corresponding
conductivity family. Anisotropic magnetoresistance requires a magnetization-dependent
model and inversion of the conductivity tensor; planar Hall resistivity is
not its antisymmetric conductivity projection.

## Proved disorder chain

For a [finite normalized ensemble](../../LeanCondensedMatter/Transport/Disorder/Finite.lean)
of bounded self-adjoint potentials on a complex Hilbert space, let
`z = E + iγ`, `γ ≠ 0`. [`averagedGreenOfRegulator_isUnit`](../../LeanCondensedMatter/Transport/Disorder/AveragedSelfEnergy.lean)
gives an invertible mean Green operator and exact self-energy
`Σ = G₀⁻¹ − Ḡ⁻¹`, without a finite-dimensional assumption.

[Born theory](../../LeanCondensedMatter/Transport/Disorder/Born.lean) uses the raw
second moment `C₂(X) = E[V X V]`. Only for `V = u I` on the **whole** space
does the scalar specialization `bornSelfEnergyOfRegulator_of_scalar` apply
directly; `E[u²] G₀` uses a variance only for centered amplitudes.
For `E[V] = 0`, the [second-order expansion](../../LeanCondensedMatter/Transport/Disorder/BornNormBound.lean) satisfies

```text
Ḡ = G₀ + G₀ C₂(G₀) G₀ + R₃,     R₃ = E[G₀ V G₀ V Gω V G₀],
‖R₃‖ ≤ |γ|⁻⁴ E[‖V‖³].
```

The exact configuration propagator `Gω` inside the remainder prevents
discarding it on the basis of a vanishing signed third moment.

For independent nonzero signed regulators (not necessarily RA) put
`B_L = 1/|γ_L|`, `B_R = 1/|γ_R|`,
and assume `‖Vω‖ ≤ M`. The [connected insertion](../../LeanCondensedMatter/Transport/Disorder/TwoGreen.lean)
`C(J) = E[Gᴸ J Gᴿ] − Ḡᴸ J Ḡᴿ` obeys `‖C(J)‖ ≤ B_L² B_R² M² ‖J‖`
without centering. For centered disorder:

- The [first Born rung](../../LeanCondensedMatter/Transport/Disorder/FirstRungNormBound.lean)
  `G₀ᴸ C₂(G₀ᴸ J G₀ᴿ) G₀ᴿ` differs from `C(J)` by at most
  `(B_L³ B_R² + B_L² B_R³) M³ ‖J‖`.
- For `q = M² B_L B_R < 1`, comparison with the [resummed clean ladder](../../LeanCondensedMatter/Transport/Disorder/ConnectedLadderNormBound.lean)
  `G₀ᴸ(Γ_res − J)G₀ᴿ` adds at most `B_L B_R q² ‖J‖/(1−q)` to that bound.
  Neither estimate is uniform as the regulators vanish.

In finite dimension `d`, the [trace comparison](../../LeanCondensedMatter/Transport/Disorder/TraceNormBound.lean)
multiplies the covariance bound by `d ‖J_meas‖`. For a [supplied dressed vertex](../../LeanCondensedMatter/Transport/Disorder/DressedTraceNormBound.lean),
the residuals are the two mean-Green mismatches and
`C(J) − Gᴸ_sup(Γ_sup − J)Gᴿ_sup`. The [Massive Dirac comparison](../../LeanCondensedMatter/Models/MassiveDirac/Streda/BornLadder/DisorderComparison.lean)
has `d = 2` and retains the bare RR/AA remainder when comparing an exact
RA trace with the dressed surface candidate. The bound is pointwise, not
a smallness proof for the residuals or a momentum-integrated error estimate.

## SCBA and ladder boundary

The [SCBA contraction](impurity-vertex-correction.md#scba-boundary) selects a unique
**dissipative** solution at `η > 0` and `‖C₂‖ η⁻² < 1`. Equality with the
exact average does not follow.
For the [ladder action](impurity-vertex-correction.md#ladder-boundary)
`L(Γ) = C₂(Gᴿ Γ Gᴬ)`, invertibility of `I − L` gives a unique fixed point
`Γ = J + L(Γ)`; convergence of iterates needs separate control.
The [Ward identity](impurity-vertex-correction.md#conservation-bridge) assumes two SCBA
solutions for the same ensemble, a charge symmetry and an invertible ladder shift.
As the spectral separation vanishes, an eventual positive lower bound on the
charge-weighted Green jump forces the **homogeneous insertion norm** to diverge.
It supplies neither the family nor a finite-momentum diffusion pole.

## Harmonic and measure boundaries

For real arguments the [full-angle Fourier kernels](../../LeanCondensedMatter/Math/Analysis/Fourier/PolarRadialKernels/Bessel.lean)
are `K₀ = 2π J₀`, `K₁ = 2π i J₁`, `K₂ = −2π J₂` using Mathlib's `Complex.besselJ`.
For nonreal spectral center and nonzero velocity and radial argument,
[`RadialResolvent.tendsto_fourierIntegral`](../../LeanCondensedMatter/Math/Analysis/Fourier/RadialResolvent/CutoffLimit.lean)
removes the radial cutoff. [`HasOutgoingHankelTransform.of_one`](../../LeanCondensedMatter/Math/Analysis/Fourier/RadialResolvent/HankelScaling.lean)
**assumes** the outgoing identity at unit velocity; convergence does not evaluate the transform.

The [2D measure](../../LeanCondensedMatter/Transport/Analysis/ContinuumMeasure.lean)
`d²p/(2πℏ)²` is separate from [trace normalization](../../LeanCondensedMatter/Transport/Streda/ConductivityNormalization.lean).
The crossed real-space blocks already contain the momentum measures; their
conductivity prefactor restores only the two current scales and `ℏ/(2π)`.

## Proved model-specific checkpoints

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
  needs only nonzero width `γ`. If `γ` is a positive physical half-width and `ℏ > 0`,
  the lifetime in `τ_q (γ/π) = ℏ/(2π)` is the single-particle lifetime. For the isotropic elastic shell,
  the transport rate has an extra `1 − cos θ` weight ([Das Sarma and Hwang, Eq. (11)](https://arxiv.org/pdf/1403.4256#page=5)).
  The finite regulator alone fixes neither physical lifetime; neither result takes a limit.
- **Massive Dirac clean Hall response.**
  [`tendsto_bastinCleanHallConductivityCutoff_atTop_massiveDirac`](../../LeanCondensedMatter/Models/MassiveDirac/Conductivity/Hall/CleanBastin.lean)
  gives `−(e²/2h)(m/ε_F)` as the radial cutoff is removed from the **clean**
  occupied interband profile, for `|m| ≤ ε_F` (physically `ε_F, ℏ > 0`).
  This does not interchange a finite-broadening limit and momentum integration.
- **Massive Dirac non-crossing surface response.**
  For a [fixed cutoff containing the metallic shell](../../LeanCondensedMatter/Models/MassiveDirac/TransportDomain.lean),
  the [longitudinal](../../LeanCondensedMatter/Models/MassiveDirac/Conductivity/FiniteBroadeningBornLadderLongitudinalZeroBroadening.lean)
  and [ordered xy](../../LeanCondensedMatter/Models/MassiveDirac/Conductivity/Hall/FiniteBroadeningBornLadderZeroBroadening.lean)
  Born–Dyson limits take broadening to zero at fixed positive disorder,
  with real renormalization below one and nonzero limiting ladder determinant.
  For `ℏ > 0`, `v ≠ 0`, `|m| < ε_F`, `ε_F² − m² < v² p_max²`, the **boundary formulas**
  then have weak-disorder limits: [`tendsto_hallComponent`](../../LeanCondensedMatter/Models/MassiveDirac/Conductivity/Hall/FiniteBroadeningBornLadderProjection.lean)
  for the Hall projection and [`tendsto_disorder_mul_conductivity_born_rta`](../../LeanCondensedMatter/Models/MassiveDirac/Conductivity/FiniteBroadeningBornLadderLongitudinalWeakDisorder.lean)
  for the scaled longitudinal benchmark below. These are not joint limits
  or exact disorder-averaged results.
- **Massive Dirac Gaussian crossed terms.** Both [regulated X and Ψ contributions](../../LeanCondensedMatter/Models/MassiveDirac/Conductivity/Hall/GaussianCrossed.lean)
  reduce to radial moment integrals for nonzero broadening, nonnegative
  disorder strength and nonnegative momentum cutoff. [`adoCrossedXConcreteBesselReference_tendsto_benchmark`](../../LeanCondensedMatter/Models/MassiveDirac/Conductivity/Hall/GaussianCrossedBenchmark.lean)
  evaluates a separate reference limit. Matching the physical X integral to
  that limit and proving Ψ cancellation in the intended regime remain open.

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

For continuous W with `W(2π−θ) = W(θ)`, `circleCollision_firstHarmonic`
proves that a cos φ + b sin φ is an eigenmode of C_W with eigenvalue −r_tr.
The total loss rate is the unweighted mean of W; it need not equal r_tr.
`circleCollision_stationary_electricField` gives the stationary first-harmonic
solution for positive τ when `prefactor × r_tr × τ = 1`, and
`circle_electricField_current_eq` evaluates its current as
E q² ν v² τ/2. This is a derived solution of the supplied stationary shell
equation, not a relaxation-time ansatz for an arbitrary distribution.

The [Massive Dirac scalar-disorder rate](../../LeanCondensedMatter/Models/MassiveDirac/Disorder/TransportRate.lean)
satisfies `r_tr = [(ε_F² + 3m²)/(2(ε_F² + m²))] r_sp` for `ε_F ≠ 0`,
including zero disorder. Write `W` here for disorder strength, not the
angular kernel. For `v ≠ 0`, `ℏ > 0`, `W > 0` and `|m| < ε_F`,
[`stationaryBornFermiCircle_current_eq`](../../LeanCondensedMatter/Models/MassiveDirac/Conductivity/Longitudinal/BornRelaxationTime.lean)
gives the driven upper-band current with the Born transport lifetime.
The zero-temperature benchmark
`disorderStrength_mul_zeroTemperatureRelaxationTimeLongitudinalConductivity_bornTransportLifetime_eq`
is `W σₓₓ = e² ℏ v²(ε_F²−m²) / [π(ε_F²+3m²)]`,
not a finite limit of unscaled `σₓₓ` at `W = 0`.

## Open targets

- **R047 — disorder approximation:** extend [SCBA](impurity-vertex-correction.md) and dressed-ladder control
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
- Match the regulated crossed diagrams to the reference integrals, separate
  skew scattering and side jump microscopically, and address weak localization.
  Treat unbounded observables, unbounded Hamiltonians and gauge equivalence
  separately.
