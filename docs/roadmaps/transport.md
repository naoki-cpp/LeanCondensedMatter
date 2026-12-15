# Transport roadmap

See [transport ownership](../architecture/transport.md) for module boundaries and the
[spin Hall roadmap](spin-hall.md) for Rashba currents and inverse response.

## Proved clean-response chain

**Causal response.** The [bounded Kubo formula](../../LeanCondensedMatter/QuantumTheory/LinearResponse/Response/KuboFormula.lean)
is a first variation at zero coupling under the stated differentiability, integrability
and a.e. self-adjointness assumptions. The observable derivative supplies the contact. The
[long-time limit](../../LeanCondensedMatter/QuantumTheory/LinearResponse/Frequency/InfiniteTime.lean)
exists at fixed `η > 0` for bounded free dynamics and a stationary expectation.

For a diagonal state in a finite energy eigenbasis:

- [`infiniteTimeAdiabaticResponse_eq_bastinSpectral`](../../LeanCondensedMatter/Transport/KuboBastin/Finite.lean)
  gives a spectral vertex sum plus contact. The [common-energy integral](../../LeanCondensedMatter/Transport/KuboBastin/CommonEnergy.lean)
  also needs an [occupation interpolation](../../LeanCondensedMatter/Transport/KuboBastin/Occupation.lean):
  probabilities must agree within each degenerate energy level.
- [`infiniteTimeAdiabaticResponse_conductivity_eq_finiteTable`](../../LeanCondensedMatter/Transport/FiniteConductivityTable/Eigenbasis.lean)
  divides the Lehmann sum plus contact by `V(iω − η)`, `V > 0`.
- After the long-time limit, [both local orders of `ω → 0` and `η → 0⁺`](../../LeanCondensedMatter/QuantumTheory/LinearResponse/Lehmann/Eigenbasis/Limits.lean)
  give the static **susceptibility** iff the zero-gap weights sum to zero.
  Individual weights need not vanish. This is not a conductivity limit.

**Static Středa representation.** [Integration by parts](../../LeanCondensedMatter/Transport/Streda/Integration.lean)
gives conventional I and II. [`TracedStredaAnalyticData`](../../LeanCondensedMatter/Transport/Streda/TraceRepresentation.lean)
requires a finite-dimensional self-adjoint Hamiltonian, positive broadening, an
occupation continuous on the window and differentiable inside with integrable
derivative, and cancellation of the two weighted endpoints for the current pair.
The [permutation decomposition](../../LeanCondensedMatter/Transport/Streda/PermutationDecomposition.lean)
exchanges the two operators. The symmetric part uses the boundary condition in
both orders. The antisymmetric part generally differs from conventional II and
allows any integrable occupation, even a step.

`RegularizedStredaRepresentation.response_eq_energyIntegral` is an **input**.
For a [channel](../../LeanCondensedMatter/QuantumTheory/LinearResponse/Response/Channel.lean) with
zero vertices and identity observable variation, the response is one but the integral is zero.
R031 must specify the source and contact; switching is not spectral broadening.

## Tensor symmetry and magnetic reciprocity

[`ConductivityTensor`](../../LeanCondensedMatter/Transport/Core/ConductivityTensor.lean)
splits an ordered component into symmetric and antisymmetric (Hall) parts.
Unsigned `IsOnsagerReciprocal` makes the symmetric part even and the Hall part
odd under control reversal. Neither tensor projection supplies physical normalization.

[`KuboTimeReversalData`](../../LeanCondensedMatter/QuantumTheory/LinearResponse/TimeReversal.lean)
uses bounded Hamiltonians, stationary trace-class densities, and an antiunitary
transforming both families and each observable with its prescribed parity.
No choice of paired eigenvectors or restriction on the antiunitary square is required.
The [signed exchange laws](../../LeanCondensedMatter/Transport/OnsagerCasimir.lean)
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

Open: realize single-particle spin-½ reversal (`Θ² = −I`), derive magnetic
Peierls contact covariance and take the conductivity-family limit. To study
anisotropic magnetoresistance, model the magnetization and invert the tensor:
planar Hall resistivity is not the antisymmetric conductivity projection.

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

For `η > 0` and `‖C₂‖ < η²`, [SCBA](impurity-vertex-correction.md#scba-boundary)
has a unique dissipative solution, not necessarily the exact mean. For
`L(Γ) = C₂(Gᴿ Γ Gᴬ)`, [invertibility of `I − L`](impurity-vertex-correction.md#ladder-boundary)
gives a unique `Γ = J + L(Γ)`, not convergence of the iteration.
The [Ward identity](impurity-vertex-correction.md#conservation-bridge) needs two SCBA
solutions for the same ensemble, a charge symmetry and an invertible ladder shift.
As the spectral points coalesce, an eventual positive lower bound on the
charge-weighted Green jump forces the homogeneous insertion norm to diverge.
No finite-momentum diffusion pole follows.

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
  For a smooth reciprocal-lattice-periodic orthogonal projector in finite dimension,
  `QuantumTheory.Transport.Topology.PeriodicBlochProjector.berryCurvature_periodic`
  gives `Ω(k + G; u, v) = Ω(k; u, v)`.
  `QuantumTheory.Transport.Topology.PeriodicBlochProjector.berryCurvature_eq_pointwiseBerryCurvature_of_rankOne`
  identifies `i Tr(P [∂ᵤP, ∂ᵥP])` with eigenvector curvature given a local
  rank-one representation and both derivative identities. No global gauge,
  construction from a gap or Chern-number integrality follows.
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
  gives `τ_q (γ/π) = ℏ/(2π)` for `γ ≠ 0`. A physical single-particle lifetime
  requires an actual half-width `γ > 0` and `ℏ > 0`, not just a regulator. Transport
  adds a [`1 − cos θ` weight](https://arxiv.org/pdf/1403.4256#page=5) on the isotropic elastic shell.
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

[FiniteCollision](../../LeanCondensedMatter/Math/LinearAlgebra/FiniteCollision.lean)
conserves the unweighted sum for every input iff total incoming and outgoing
weights agree at each state (`sum_finiteCollision_eq_zero_iff`). Symmetry
suffices but is not necessary. This kinetic statement is not the SCBA Ward identity.

On the [Fermi circle](../../LeanCondensedMatter/Transport/Analysis/FermiSurface.lean),
let `⟨·⟩` be the normalized angular mean and `w` a continuous kernel:

```text
C_w f(φ) = ⟨w(θ) [f(φ + θ) − f(φ)]⟩,    r₁ = ⟨w(θ) (1 − cos θ)⟩.
```

For continuous `f` and `⟨w⟩ ≠ 0`, `circleCollision_eq_neg_source_iff_gain_fixedPoint`
rewrites `C_w f = −s` as `f(φ) = (s(φ) + ⟨w(θ) f(φ + θ)⟩)/⟨w⟩`.
This is not a microscopic ladder or uniqueness result: constants lie in the kernel.
Reflection symmetry `w(2π−θ) = w(θ)` gives eigenvalue `−r₁` on first harmonics
(`circleCollision_firstHarmonic`). With collision prefactor `A`, `τ > 0` and
`A r₁ τ = 1`, `circleCollision_stationary_electricField` gives a particular solution
`q E v τ cos φ` of `A C_w f = −q E v cos φ`; `circle_electricField_current_eq`
gives current `E q² ν v² τ/2`.

For [Massive Dirac scalar disorder](../../LeanCondensedMatter/Models/MassiveDirac/Disorder/TransportRate.lean),
`r_tr = [(ε_F² + 3m²)/(2(ε_F² + m²))] r_sp` at `ε_F ≠ 0`.
Both rates vanish at zero disorder, so the identity does not allow division by the rate.
For strength `W > 0`, `v ≠ 0`, `ℏ > 0`, `|m| < ε_F`,
[`stationaryBornFermiCircle_current_eq`](../../LeanCondensedMatter/Models/MassiveDirac/Conductivity/Longitudinal/BornRelaxationTime.lean)
uses the upper-band Born transport lifetime. The zero-temperature benchmark
`disorderStrength_mul_zeroTemperatureRelaxationTimeLongitudinalConductivity_bornTransportLifetime_eq`
gives `W σₓₓ = e² ℏ v²(ε_F²−m²) / [π(ε_F²+3m²)]`; for `e ≠ 0` the
unscaled conductivity grows as `1/W`.

## Open targets

- **R047 — disorder approximation:** extend [SCBA](impurity-vertex-correction.md) and dressed-ladder
  control beyond contraction and match microscopic continuum disorder.
- **R048 — diffuson:** construct the limiting Green/vertex family and derive
  the finite-momentum and frequency dependence and diffusion coefficient.
- **R052 — kinetic bridge:** derive the shell equation, transport lifetime and
  Born-RTA current from microscopic dynamics or Kubo vertices.
- **R031 — conductivity identification:** justify the static representation for
  a specified physical response, controlling dressed-trace residuals, same-side,
  sea and contact terms and normalization.
- **R032 — limits:** define the trace per unit volume and justify the order of
  thermodynamic, frequency, switching, broadening and weak-disorder limits.
  Compare the scaled microscopic longitudinal coefficient with R052.
- Match the regulated crossed diagrams to the reference integrals, separate
  skew scattering and side jump microscopically, and address weak localization.
  Treat unbounded observables, unbounded Hamiltonians and gauge equivalence
  separately.
