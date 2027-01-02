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

- [`infiniteTimeAdiabaticResponse_eq_lehmannResolvent`](../../LeanCondensedMatter/Transport/LehmannResolvent/Finite.lean)
  gives a sum of retarded poles at width `ℏη` plus contact. The
  [occupation integral](../../LeanCondensedMatter/Transport/LehmannResolvent/Occupation.lean)
  needs an additional assumption:
  one interpolant must be continuous on every transition interval with an
  integrable right derivative in the interior. Probabilities must agree at
  equal energies.
- [`infiniteTimeAdiabaticResponse_conductivity_eq_finiteTable`](../../LeanCondensedMatter/Transport/FiniteConductivityTable/Eigenbasis.lean)
  divides the Lehmann sum plus contact by `V(iω − η)`, `V > 0`.
- After the long-time limit, [both local orders of `ω → 0` and `η → 0⁺`](../../LeanCondensedMatter/QuantumTheory/LinearResponse/Lehmann/Eigenbasis/Limits.lean)
  give the static **susceptibility** iff the zero-gap weights sum to zero.
  Individual weights need not vanish. For example, take `H = 0` on two levels,
  populations `(1,0)` and `A = B = σₓ`: the opposite transition weights cancel,
  but no occupation function fits both populations. The limit does not give
  conductivity, which still involves division by `V(iω − η)`.

**Finite DC interband bridge.** [The finite conductivity table](../../LeanCondensedMatter/Transport/FiniteConductivityTable.lean)
has a finite real zero-switching-rate limit at fixed zero frequency exactly when
the imaginary part of its zero-gap residue and the real part of its static contact
residual vanish. Full complex cancellation is stronger than this real criterion. The [complete finite-window interband sum](../../LeanCondensedMatter/Transport/Streda/LehmannLimit.lean)
converges to the same `finiteLehmannDCSpectralCoefficient` for continuous sampled
occupations, using an independent width parameter: the source-centered double-pole contribution
and off-shell intervals vanish for continuous occupations. The cutoff must
contain disjoint neighborhoods of distinct energies. The equal-energy sector
and its treatment in the full traced Hall response remain separate; no
thermodynamic or disorder limit follows from the finite interband comparison.

**Static Středa representation.** [The traced decomposition](../../LeanCondensedMatter/Transport/Streda/TraceRepresentation.lean)
applies Mathlib integration by parts to the conventional I primitive `P`, giving
`[f P]ₐᵇ + I + II`. `TracedStredaKernelFacts` requires a finite-dimensional self-adjoint Hamiltonian, positive broadening and
a continuous occupation with an integrable derivative on the interior.
The [symmetric projection](../../LeanCondensedMatter/Transport/Streda/PermutationDecomposition.lean)
retains the **average** cutoff term under vertex exchange; the two terms may
cancel without vanishing separately. The antisymmetric projection generally
differs from II and allows any integrable occupation. A strict Fermi step
inside the window gives `P(μ) − P(a) + ∫[a,μ] II` by cutting at `μ`, without
differentiating the jump.

Identifying a response with the static energy integral requires a separate argument.
For a [channel](../../LeanCondensedMatter/QuantumTheory/LinearResponse/Response/Channel.lean) with
zero vertices and identity observable variation, the response is one but the integral is zero.
Matching the two requires a physical source and contact; the switching rate is
not the energy broadening of a one-particle resolvent.

## Tensor symmetry and magnetic reciprocity

[`ConductivityTensor`](../../LeanCondensedMatter/Transport/Core/ConductivityTensor.lean)
splits an ordered component into symmetric and antisymmetric (Hall) parts.
Unsigned `IsOnsagerReciprocal` makes the symmetric part even and the Hall part
odd under control reversal. Neither tensor projection supplies physical normalization.

**Spatial symmetry.** At finite observation time, invariant dynamics and state,
covariant operators and contact, and interval integrability give the
[intertwiner](../../LeanCondensedMatter/QuantumTheory/LinearResponse/Frequency/FiniteTime.lean)
`ρ_out(g) χ = χ ρ_in(g)`. For [Gibbs charge transport](../../LeanCondensedMatter/SecondQuantization/Fermionic/Transport/ConductivityNormalization.lean)
use symmetries preserving the actual finite sample and hopping, not just the
Bravais lattice. A quarter-turn then forces `σₓₓ = σᵧᵧ` and `σᵧₓ = −σₓᵧ`, not
zero Hall response. A unitary symmetry reversing the orientation of that plane
forces the charge Hall part to vanish, but can leave a symmetric off-diagonal
component in a frame not aligned with the mirror. The distinction follows from
the same polar transformation on both slots ([Seemann et al., Eqs. (37), (39)
and Table V](https://arxiv.org/abs/1507.04947)); it does not apply to a mirror
composed with time reversal. For spin or orbital currents, derive the transformation
of the axial polarization as well as the flow direction before applying this law.

**Time reversal.** [`KuboTimeReversalData`](../../LeanCondensedMatter/QuantumTheory/LinearResponse/TimeReversal.lean)
uses bounded Hamiltonians, stationary trace-class densities, and an antiunitary
transforming both families and each observable with its prescribed parity.
No choice of paired eigenvectors or restriction on the antiunitary square is required.
The [signed exchange laws](../../LeanCondensedMatter/Transport/OnsagerCasimir.lean)
distinguish two source conventions:

- For `(ω,η) ≠ (0,0)`, `conductivityFamily_reverse_iff` gives signed exchange
  exactly when the [contact means](https://arxiv.org/pdf/1101.1585#page=3)
  have the same parity product under reversed transposition. Operator covariance
  suffices but is not necessary. The zero-frequency, zero-switching point is
  excluded from the conversion. With matching means, `conductivityFamily_isOnsagerReciprocal_iff`
  equates unsigned reciprocity with vanishing opposite-parity blocks. Compare [Jacquod et al., Table IV](https://arxiv.org/pdf/1207.1629#page=8)
  for the signs, not an identification with scattering conductances.
- `displacementForceResponse_reverse` uses perturbation `−F D_j` and measured
  derivative of `Dᵢ`. Its contact cancels the lower boundary at infinite
  observation time and positive switching rate. Odd spin and even charge
  displacements give a **negative transpose** at a reversal-fixed control
  ([Shi et al., Eqs. (5), (7)–(8)](https://arxiv.org/pdf/cond-mat/0503505#page=2)).
  The [two-site orbital example](../../LeanCondensedMatter/Models/OrbitalTransport/TwoSite.lean)
  realizes that parity product, not a transverse Hall coefficient.

**Magnetic triangle.** The [spinless three-site model](../../LeanCondensedMatter/Models/MagneticTriangle.lean)
uses positions (0,0), (1,0), (0,1) and cyclic hopping −z. In units q = ℏ = 1,
the currents are i[H,Xᵢ] and the contacts i[−Jⱼ,Xᵢ]. In the stationary pure
state (1,1,1)/√3, the mean current commutator is z² − conj(z)², hence
±i√3 at z = (√3 ± i)/2. The same commutator has zero expectation in
the maximally mixed state. The Hall component is odd under conjugation of z
and nonzero for all sufficiently short positive windows at these two phases
when (ω,η) ≠ (0,0). On nonnegative observation windows,
`conductivityFamily_component_eq_finiteTimeAdiabaticResponse` identifies the
stationary-lag result with the normalized causal `ResponseChannel` result,
using the same current slots and mixed contact. The magnetic triangle checks
nonzero Hall response and odd flux reversal in that causal representation.
This is not a DC limit. Mathlib's matrix/Euclidean equivalence realizes
operators; antiunitary conjugation here acts entrywise, without transposition.
A spin-½ example with Θ² = −I and a resistivity model remain open.

## Orbital currents and local balance

With the source fixed, a local balance determines the flux on test-function
differentials, not a unique current density. A localizer may commute with an
internal moment but not with continuum angular momentum.

- **Internal orbitals.** In the [two-site model](../../LeanCondensedMatter/Models/OrbitalTransport/TwoSite.lean),
  both site projectors commute with the internal moment, and hopping conserves
  that moment in total. For a coordinate equal to one at site zero and zero at
  site one, the orbital displacement derivative is the crystal-field torque
  **minus** the conventional outgoing flux. The negative transpose law concerns
  the one-particle Gibbs displacement responses.
- **Orbital sign selection rule.** For orbital-diagonal hopping, the one-particle
  Gibbs displacement-force coefficients vanish with their induced contacts at
  positive switching rate. The negative Onsager transpose alone does not imply
  this cancellation. Orbital-mixing hopping need not respect the symmetry.
- **Continuum angular momentum.** The [rotation generator](../../LeanCondensedMatter/QuantumTheory/Dynamics/OrbitDerivative.lean)
  has [Cartesian form `L_z = X P_y − Y P_x`](../../LeanCondensedMatter/QuantumMechanics/SingleParticle/Continuum/OrbitalRotation.lean). For this expression
  and a multiplication localizer `M = N(df)` commuting with both positions on a common
  invariant domain, `[M,L_z] = X[M,P_y] − Y[M,P_x]`. Given a velocity
  representation of localizer evolution, nonzero ℏ and `P_j = −iℏ ∂_j`, the
  multiplication rule `[M,P_j] = iℏ (∂_j M)` rewrites the [flux correction](../../LeanCondensedMatter/Math/Analysis/ConservationLaw/SymmetricLocalizationAlgebra.lean)
  `[v,[M,L_z]]/4` as `(iℏ/4)[v, X∂_y M − Y∂_x M]`.
  [`orbitalTransport_eq_symmetrizedCurrentFlux_comp_iff`](../../LeanCondensedMatter/Transport/OrbitalCurrent.lean)
  proves the conventional flux
  represents the weak transport exactly when this outer commutator vanishes for every
  test `f`. Nonzero `[M,L_z]` rules out the localizer-commutation hypothesis, not
  necessarily the representative. For example, on Cartesian polynomials in units ℏ = 1,
  `M = X` gives `[X,L_z] = −iY`: the correction is zero for `v = P_x` but `−I/4`
  for `v = P_y`. Agreement on exact differentials does not select a unique extension.
- **Planar rotation generator.** The [inverse rotation and its signed Jacobian](../../LeanCondensedMatter/Math/Geometry/PlanarRotation.lean)
  use Mathlib's `HasFDerivAt.hasLineDerivAt` for the two coordinate directions.
  The half-density pullback has a derivative at angle zero for functions valued
  in any real normed space, assuming pointwise differentiability of the function
  and angular speed. In the [Cartesian realization](../../LeanCondensedMatter/QuantumMechanics/SingleParticle/Continuum/OrbitalRotation.lean),
  multiplying this derivative by iℏ yields the symmetrically localized orbital
  observable. Global invertibility and unitarity remain separate questions.

For [spin pumping](../architecture/linear-response.md#continuum-exchange-driven-spin-current-response),
derive the interface flux from regional balance with boundary conditions;
a local exchange torque is not itself the transferred current.

## Proved disorder chain

For a finite ensemble of bounded self-adjoint Hamiltonians, the averaged
resolvent is invertible off the real axis, even in infinite dimension.

For a [normalized finite ensemble](../../LeanCondensedMatter/QuantumTheory/Disorder/Finite.lean)
with bounded self-adjoint `H₀, Vω`, write `Gω = (z − H₀ − Vω)⁻¹`,
`Ḡ = E[Gω]` and `G₀ = (z − H₀)⁻¹` for `z = E + iγ`, `γ ≠ 0`.
[`averagedGreenOfRegulator_isUnit`](../../LeanCondensedMatter/QuantumTheory/Disorder/Resolvent.lean)
allows the exact self-energy definition `Σ = G₀⁻¹ − Ḡ⁻¹`.
At this width, `Im ⟨Ḡv, ΣḠv⟩ = −γ E[‖Gωv − Ḡv‖²]`. Surjectivity of
`Ḡ` gives the signed dissipative inequality for every vector
(`exactSelfEnergyOfRegulator_dissipative`), without centering or a Born closure.

The configuration law is a Mathlib `Convexity.StdSimplex ℝ Ω`. Its real weights
give the complex-linear ensemble average by a finite sum. Uniform norm bounds
use both nonnegativity and normalization. The variance identity also holds for
signed weights summing to one.

[Born theory](../../LeanCondensedMatter/Transport/Disorder/Born.lean) uses the raw
second moment `C₂(X) = E[V X V]`. Only for `V = u I` on the **whole** space
does the scalar specialization `bornSelfEnergyOfRegulator_of_scalar` apply
directly; `E[u²] G₀` uses a variance only for centered amplitudes.
For `E[V] = 0`, the [second-order expansion](../../LeanCondensedMatter/QuantumTheory/Disorder/Resolvent.lean) satisfies

```text
Ḡ = G₀ + G₀ C₂(G₀) G₀ + R₃,     R₃ = E[G₀ V G₀ V Gω V G₀],
‖R₃‖ ≤ |γ|⁻⁴ E[‖V‖³].
```

The exact configuration propagator `Gω` inside the remainder prevents
discarding it on the basis of a vanishing signed third moment.

For finitely many fermionic modes, identify the clean energy basis with
`H₀ − μI` and take `E = μ`, `γ = (2m + 1)π/β` with `β > 0`.
[`average_connected_twoPoint_order_two`](../../LeanCondensedMatter/SecondQuantization/Fermionic/Diagrammatics/ImpurityGreen.lean)
recovers `G₀ C₂(G₀) G₀` by averaging the second-order
[connected two-point coefficient](linked-cluster-theorem.md#two-point-series-and-self-energy).
Thermal normalization is performed separately for each configuration.
This coefficient uses the raw second moment even when `E[V] ≠ 0`.
Placing one first-order coefficient on each side of a fixed current vertex
gives the [first Born rung and its disorder covariance](impurity-vertex-correction.md#first-rung-from-fermionic-matsubara-coefficients).

For dissipative self-energies at a common nonreal spectral parameter, the
[Green operator stability bound](../../LeanCondensedMatter/Math/OperatorTheory/Spectral/Resolvent.lean)
gives `‖G₁ − G₂‖ ≤ |γ|⁻² ‖Σ₁ − Σ₂‖`. Applying the second moment map
gives the Lipschitz estimate for the SCBA iteration.

Let `L,R` denote position in a product, not spectral side. Take nonzero
signed regulators with `B_L = 1/|γ_L|`, `B_R = 1/|γ_R|`
and assume `‖Vω‖ ≤ M`. The [connected insertion](../../LeanCondensedMatter/QuantumTheory/Disorder/Resolvent.lean)
`C(J) = E[Gᴸ J Gᴿ] − Ḡᴸ J Ḡᴿ` obeys `‖C(J)‖ ≤ B_L² B_R² M² ‖J‖`
without centering. This keeps the unit coefficient by applying the finite
average inequality to the fluctuations on each Hilbert-space vector, rather
than multiplying two pointwise deviation bounds. For centered disorder:

- The [first Born rung](../../LeanCondensedMatter/Transport/Disorder/Born.lean)
  `G₀ᴸ C₂(G₀ᴸ J G₀ᴿ) G₀ᴿ` differs from `C(J)` by at most
  `(B_L³ B_R² + B_L² B_R³) M³ ‖J‖`.
- For `q = M² B_L B_R < 1`, comparison with the [resummed clean ladder](../../LeanCondensedMatter/Transport/Disorder/Born.lean)
  `G₀ᴸ(Γ_res − J)G₀ᴿ` adds at most `B_L B_R q² ‖J‖/(1−q)` to that bound.
  Neither estimate is uniform as the regulators vanish.

In finite dimension `d`, the [trace comparison](../../LeanCondensedMatter/Transport/Disorder/TwoGreenTrace.lean)
multiplies the covariance bound by `d ‖J_meas‖`. It compares with the product
of **exact means**, not with an approximate dressed vertex.

## Dressed traces and conductivity

A pointwise two-Green trace is one term of a conductivity calculation.
Its error depends separately on both propagators and the dressed source.

For a common positive broadening and a smooth occupation on a finite energy
window, the [exact quenched Středa decomposition](../../LeanCondensedMatter/Transport/Disorder/Streda.lean)
puts the normalized ensemble average of the ordered RA insertion inside the
occupation-weighted integral. The RR/AA, conventional sea and both weighted
cutoff terms remain configuration-wise averages. A supplied RA trace changes the
integral by `retardedAdvancedCorrection`. Its norm estimate uses arbitrary supplied
propagators and a dressed vertex. The [finite MassiveDirac
comparison](../../LeanCondensedMatter/Models/MassiveDirac/ManyBody/FiniteBornLadder.lean)
uses the two Green operators of a single SCBA solution and assumes invertibility
of the ladder shift built from the same second moment. The dynamical contact,
static Ward cancellation and positive-volume normalization remain explicit in
the separate Fock-to-static comparison; the trace identity alone does not
derive any of them or exchange a regulator limit with a volume limit.

In finite dimension `d`, fix measured and source vertices `K, J`.
Let `Gᴸ, Gᴿ` be the left and right resolvents of the same disorder
configuration. Approximate the ensemble means `Ḡᴸ, Ḡᴿ` by `P, Q` and
the dressed vertex by `Γ`. With `C(J) = E[Gᴸ J Gᴿ] − Ḡᴸ J Ḡᴿ`, the
[trace estimate](../../LeanCondensedMatter/Transport/Disorder/TwoGreenTrace.lean)
for right regulator `γ_R ≠ 0` is

```text
|E[Tr(K Gᴸ J Gᴿ)] − Tr(K P Γ Q)|
  ≤ d ‖K‖ (‖Ḡᴸ − P‖ ‖J‖ / |γ_R| + ‖P‖ ‖J‖ ‖Ḡᴿ − Q‖
           + ‖C(J) − P (Γ − J) Q‖).
```

The vertex residual subtracts only the **correction** to the bare source.
The [Massive Dirac comparison](../../LeanCondensedMatter/Models/MassiveDirac/Streda/BornLadder/DisorderComparison.lean)
takes `d = 2`: comparing the exact retarded–advanced trace with a dressed
surface term also leaves the bare retarded–retarded and advanced–advanced terms.

**Open:** bound and integrate the residuals for a specified disorder model.
Match the surface, sea and contact contributions to the [causal Kubo response](../architecture/transport.md#static-response-and-regularization-boundary).
With charge included in the currents, apply the [trace prefactor](../../LeanCondensedMatter/Transport/Streda/ConductivityNormalization.lean)
`ℏ/(2π)` and the volume or momentum normalization once. The dimension factor
is not a volume normalization.

## SCBA and ladder boundary

The [self-consistent Born approximation](impurity-vertex-correction.md#scba-boundary)
selects a unique dissipative solution under contraction. Inverting the
[ladder shift](impurity-vertex-correction.md#ladder-boundary) need not imply
convergence of its iterates. The [homogeneous Ward identity](impurity-vertex-correction.md#conservation-bridge)
does not determine the momentum dependence of a diffusion pole.

## Harmonic and measure boundaries

For real arguments the [full-angle Fourier kernels](../../LeanCondensedMatter/Math/Analysis/Fourier/PolarRadialKernels/Bessel.lean)
satisfy `Kₙ(z) = 2π iⁿ Jₙ(z)` for every natural order using Mathlib's `Complex.besselJ`.
The quadratic angular projection uses only orders zero through two.
For nonreal spectral center and nonzero velocity and radial argument,
[`RadialResolvent.tendsto_fourierIntegral`](../../LeanCondensedMatter/Math/Analysis/Fourier/RadialResolvent/CutoffLimit.lean)
removes the radial cutoff. [`RadialResolvent.fourierTransform_eq_hankel_of_one`](../../LeanCondensedMatter/Math/Analysis/Fourier/RadialResolvent/HankelScaling.lean)
**assumes** the outgoing identity at unit velocity; convergence does not evaluate the transform.

The [2D measure](../../LeanCondensedMatter/Transport/Analysis/ContinuumMeasure.lean)
`d²p/(2πℏ)²` is separate from [trace normalization](../../LeanCondensedMatter/Transport/Streda/ConductivityNormalization.lean).
The crossed real-space blocks already contain the momentum measures; their
conductivity prefactor restores only the two current scales and `ℏ/(2π)`.

## Clean TKNN target

For a clean 2D finite-band insulator with a smooth occupied projector,
the dc Hall conductivity equals (e²/h) C with integer C. A two-band lattice model realizes C = 1.

The [periodic Bloch model](../../LeanCondensedMatter/Transport/Topology.lean)
takes a smooth occupied projector `P` as input. In finite dimension
`QuantumTheory.Transport.Topology.PeriodicBlochProjector.berryCurvature_periodic`
gives reciprocal periodicity of `Ω = i Tr(P [∂ₓP, ∂ᵧP])`.
`QuantumTheory.Transport.Topology.PeriodicBlochProjector.berryCurvature_complement`
gives `Ω(1−P) = −Ω(P)` for the traced curvature.
For smooth families with `PQ = 0`, `berryCurvature_orthogonalSum` gives
`Ω(P+Q) = Ω(P) + Ω(Q)`. Transitions between the two groups cancel in the
antisymmetric part, not in the full quantum geometric tensor.
`QuantumTheory.Transport.Topology.PeriodicBlochProjector.berryCurvature_eq_pointwiseBerryCurvature_of_rankOne`
uses local eigenvector derivative identities.

The [gapped system](../../LeanCondensedMatter/Transport/Topology.lean) requires the
Fermi energy to avoid the spectrum at each momentum and **supplies** the
projector with its action on eigenvectors.
`QuantumTheory.Transport.Topology.PeriodicBlochHamiltonian.exists_uniform_fermi_gap`
gives a uniform resolvent disk on a supplied compact momentum cell. A pointwise
gap by itself on noncompact momentum space does not give that disk.
Constructing the smooth projector from the gap alone remains separate.

1. `PeriodicBlochProjector.exists_int_chernIntegral_parallelogram`
   proves integrality by transporting a frame over the square and tracking
   its transition determinants. The frame on the cover need not be periodic.
   `chernIntegral_on_quotient` descends the curvature to the additive quotient.
   Use primitive periods for a single Brillouin zone. A larger period cell
   counts multiple copies. The Jacobian for volume is absolute, while
   the curvature evaluated on the ordered period vectors uses the signed
   determinant.
   In ordered Cartesian coordinates `PeriodicBlochProjector.chernIntegral`
   is the real integral `C = −∫_F Ω d²k / (2π)`. It is independent of the
   reciprocal fundamental cell for a countable translation group by Mathlib’s
   `IsAddFundamentalDomain.setIntegral_eq`, and additive for orthogonal groups
   with separately integrable curvatures. The sign follows
   [Monaco et al., Eq. (2.2)](https://arxiv.org/pdf/1612.09552#page=7).
   [`chernIntegral_eq_zero_of_periodicFrame`](../../LeanCondensedMatter/Transport/Topology/PeriodicFrame.lean)
   proves the obstruction direction for a globally normalized `C²` line frame:
   opposite edges of a rectangular reciprocal cell cancel. The nonzero occupied
   QWZ integrals then exclude such a periodic frame in both inner phases
   (`QWZ.not_exists_periodic_lowerFrame`). The converse question of existence of a periodic
   frame remains separate from integrality.
2. The clean zero-temperature interband expression uses the actual wave-vector
   derivatives of the Hamiltonian, with measured index first.
   `GappedBlochSystem.interbandHallWeightInBasis_eq_neg_berryCurvature`
   specializes `BerryGeometry.interbandSum_eq_projectorCurvature` to the
   Fermi level. The pointwise identity uses differentiated commutation
   and a spectral partition independent of any lattice. Only transitions
   across the partition require nonzero energy differences and
   degeneracies within an occupied or empty subspace are allowed.
   `GappedBlochSystem.interbandHallIntegral_eq_chernIntegral` gives
   `σ_H = (e²/h) C` for this spectral expression, using
   `vᵢ = ∂ᵢH/ℏ`, `d²k/(2π)²` and `h = 2πℏ`.
3. [`GappedBlochSystem.exists_tknn_dc_limit`](../../LeanCondensedMatter/Transport/Topology/Kubo.lean)
   takes the real antisymmetric part of the static-subtracted finite
   Lehmann conductivity. At each wave vector the positive regularization
   tends to zero before integration. No exchange of limit and integral
   is assumed. The resulting integrable density gives the same signed
   integer and conductance quantum.
4. `PeriodicBlochProjector.WindingModel.two_band_hall` checks the positive
   sign on a smooth two-band lattice Hamiltonian with energies −1 and +1.
   Its occupied line has a single phase winding across the square and
   gives `C = 1` and `σ_H = e²/h`. The construction uses smooth plateaus,
   so the projector requires smoothness of all orders without analyticity.
   An isolated continuum Dirac cone does not satisfy the periodic hypotheses.

## Proved model-specific checkpoints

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
  the [longitudinal and ordered xy](../../LeanCondensedMatter/Models/MassiveDirac/Conductivity/FiniteBroadeningBornLadderZeroBroadening.lean)
  Born–Dyson limits take broadening to zero at fixed positive disorder,
  with real renormalization below one and nonzero limiting ladder determinant.
  For `ℏ > 0`, `v ≠ 0`, `|m| < ε_F`, `ε_F² − m² < v² p_max²`, the **boundary formulas**
  then have weak-disorder limits: [`tendsto_hallComponent`](../../LeanCondensedMatter/Models/MassiveDirac/Conductivity/Hall/FiniteBroadeningBornLadderProjection.lean)
  for the Hall projection and [`tendsto_disorder_mul_conductivity_born_rta`](../../LeanCondensedMatter/Models/MassiveDirac/Conductivity/FiniteBroadeningBornLadderLongitudinalWeakDisorder.lean)
  for the scaled longitudinal benchmark below. These are not joint limits
  or exact disorder-averaged results.
- **Finite-site fourth-order RA trace.** At fixed positive regulator the
  [finite-site expansion](../../LeanCondensedMatter/Transport/Disorder/FiniteSiteTrace.lean)
  derives all five placements of a local scalar potential, retaining the two words
  with all impurities on one propagator. Diagonal pair moments and a separate fourth
  Wick identity give the two noncrossing contractions and the opposite-site contraction.
  At two insertions per branch the noncrossing terms are respectively the product
  of two Born insertions and the second iterate of the finite RA ladder.
  The pointwise X and Ψ identity uses only a finite internal fiber. The ambient
  normed space and site set may be infinite. The full operator trace still requires
  finite dimension, and the crossing sum ranges over an arbitrary finite site window.
  For self-adjoint local insertions and currents, separation-dependent internal matrix
  blocks identify the three mixed-branch crossed terms with X and Ψ; the source block
  is `R Y A`, whereas the measured block is `A X R`. On a [finite Fourier lattice](../../LeanCondensedMatter/Transport/Disorder/FiniteSiteFourier.lean)
  these blocks are normalized inverse Fourier sums of the two distinct momentum products;
  the unrestricted pair sum carries one factor of the site count per displacement. Below Nyquist,
  the [zero-padded square torus](../../LeanCondensedMatter/Transport/Analysis/MomentumGrid.lean)
  samples exactly the same points as the Cartesian cutoff disk, with physical normalization
  after division by the position-cell area. The finite identity does not
  construct the dressed continuum massive-Dirac propagators or their conductivity measure.
  For the actual regulated massive-Dirac symbols, the [iterated finite-window limit](../../LeanCondensedMatter/Models/MassiveDirac/Streda/GaussianCrossed/DisplacementGrid.lean)
  first refines momentum and then displacement with cell area `(2πℏ/M)²`. Its target is the
  mixed-order X or Ψ integral on the fixed physical disk; no displacement tail or regulator is removed.
- **Massive Dirac Gaussian crossed terms.** Both [regulated X and Ψ contributions](../../LeanCondensedMatter/Models/MassiveDirac/Conductivity/Hall/GaussianCrossed.lean)
  reduce to radial moment integrals for nonzero broadening, nonnegative disorder
  strength and nonnegative momentum cutoff. At fixed metallic momentum cutoff,
  [`tendsto_weightedFourier_current_onShell_ordered`](../../LeanCondensedMatter/Models/MassiveDirac/Streda/GaussianCrossed/CurrentInPlaneResolvent.lean)
  identifies the disorder-weighted diagonal current at fixed displacement with
  the phase-weighted clean on-shell Pauli sandwich. The shell mass
  `1/[2(E²+m²)]` and the limiting diagonal vertex factor are included. The same
  limit holds in both sandwich orders. On the radial axis, set
  `p_F = √((E²−m²)/v²)`, `s = p_F r/ℏ`, and `D = E²+3m²`.
  The [two on-shell currents](../../LeanCondensedMatter/Models/MassiveDirac/Streda/GaussianCrossed/OnShell.lean)
  have longitudinal and transverse Pauli coefficients
  `(v p_F)² (J₀(s)−J₂(s))/D` and `(v p_F)² (J₀(s)+J₂(s))/D`.
  The traceless second harmonic therefore contributes at leading order.
  Each disorder correlator supplies the weight for one current.

  [`tendsto_integral_univ_weightedCrossedOrientationError` and
  `tendsto_integral_univ_weightedCrossedDressingError`](../../LeanCondensedMatter/Models/MassiveDirac/Streda/GaussianCrossed/OrientationTail.lean)
  control the change in the whole-plane X and Ψ integrals from replacing the
  diagonal source orientation and dropping the transverse part of the full
  ladder, respectively. These are limits of the differences at fixed metallic
  momentum cutoff, first removing the external width at positive disorder and
  then taking weak disorder. The diagonal-current exterior bound and
  disorder-weighted Green L² bounds control the tails of those differences.

  [The ordered X conductivity](../../LeanCondensedMatter/Models/MassiveDirac/Conductivity/Hall/GaussianCrossedLimit.lean)
  is `(4e²/h) E m (E²−m²)/(E²+3m²)²` for `|m| < E`, nonzero velocity and positive ℏ.
  The limits remove external broadening, disorder, momentum cutoff and
  displacement radius in that order. At fixed momentum cutoff the logarithmic
  subtraction cancels in the retarded/advanced minor. A finite Hankel
  projection gives its cutoff dependence before integration over radius.
  For each fixed momentum cutoff above the shell, the real Born
  renormalization is proportional to the disorder strength with a finite
  logarithmic coefficient. It tends to zero before removing the cutoff,
  so the shell parameters in the answer are the clean ones. No fixed-disorder
  ultraviolet limit or exchange of the two cutoffs is used.

  For Ψ the real part of the retarded moment survives. The
  [subtracted radial moment](../../LeanCondensedMatter/Models/MassiveDirac/Disorder/Propagator/BornDyson/RealSpace/ShellFinitePart.lean)
  fixes both the principal value and the imaginary jump. The
  [mixed Bessel moment](../../LeanCondensedMatter/Math/Analysis/SpecialFunctions/Bessel/MixedMoment.lean)
  splits into a boundary term and a cutoff error. Integration by parts removes
  the error at fixed radius. A centered difference near the pole and a uniform
  estimate away from it give the [zero boundary limit](../../LeanCondensedMatter/Math/Analysis/SpecialFunctions/Bessel/MixedEndpoint.lean).
  This proves `σₓᵧ^Ψ = 0` without prescribing Neumann endpoint data.

  [The Gaussian white-noise Hall response](../../LeanCondensedMatter/Models/MassiveDirac/Conductivity/Hall/GaussianWhiteNoise.lean)
  combines the regulated Born–ladder tensor with both crossed traces to obtain
  `−(8e²/h) E m³/(E²+3m²)²`. The fixed-disk error theorems give the same result
  with the full ladder in A–R order for x and R–A for y.
  The ordered continuum result makes no identification with a fixed finite-system DC value.

## Collision and relaxation-time boundary

[FiniteCollision](../../LeanCondensedMatter/Math/LinearAlgebra/FiniteCollision.lean)
conserves the unweighted sum for every input iff total incoming and outgoing
weights agree at each state (`sum_finiteCollision_eq_zero_iff`). Symmetry
suffices but is not necessary. This kinetic statement is not the SCBA Ward identity.

On the [Fermi circle](../../LeanCondensedMatter/Transport/Analysis/FermiCircle.lean),
let `⟨·⟩` be the normalized angular mean and `w` a continuous kernel:

```text
C_w f(φ) = ⟨w(θ) [f(φ + θ) − f(φ)]⟩,    r₁ = ⟨w(θ) (1 − cos θ)⟩.
```

For continuous `f` and `⟨w⟩ ≠ 0`, `circleCollision_eq_neg_source_iff_gain_fixedPoint`
rewrites `C_w f = −s` as `f(φ) = (s(φ) + ⟨w(θ) f(φ + θ)⟩)/⟨w⟩`.
This is not a microscopic ladder or uniqueness result: constants lie in the kernel.
On continuous periodic profiles, the collision conserves the mean, annihilates
constant profiles, and has quadratic form
`⟨f C_w f⟩ = −⟨w(θ)⟨[f(φ + θ) − f(φ)]²⟩_φ⟩_θ / 2`.
A nonnegative kernel thus gives a nonpositive form without assuming reflection
symmetry. The constant mode also prevents inversion of the normalized gain
fixed-point equation on the whole angular space at zero frequency and wavevector.
Reflection symmetry `w(2π−θ) = w(θ)` separately gives eigenvalue
`−⟨w(θ) (1 − cos(n θ))⟩` on each integer harmonic
(`circleCollision_harmonic`), with `n = 0` the density mode and
`n = 1` the existing transport rate. For uniform angular scattering at rate `r > 0`, the
[Fourier–Laplace response](../../LeanCondensedMatter/Transport/Analysis/FermiCircleDiffusion.lean)
solves streaming and collision together for a unit density source, without
a first-harmonic truncation. With Laplace rate `s = ε² z > 0` and streaming
strength `b = ε q v`, the density response multiplied by `ε²` tends to
`1/(z + D q²)` with `D = v²/(2r)`. This does not eliminate higher harmonics
for general kernels, identify the finite-`q` microscopic RA vertex, or
continue the result to real frequency.
With collision prefactor `A`, `τ > 0` and
`A r₁ τ = 1`, `circleCollision_stationary_electricField` gives a particular solution
`q E v τ cos φ` of `A C_w f = −q E v cos φ`; `circle_electricField_current_eq`
gives current `E q² ν v² τ/2`.

For [Massive Dirac scalar disorder](../../LeanCondensedMatter/Models/MassiveDirac/Disorder/TransportRate.lean),
`r_tr = [(ε_F² + 3m²)/(2(ε_F² + m²))] r_sp` at `ε_F ≠ 0`.
The [weak-disorder longitudinal rung](../../LeanCondensedMatter/Models/MassiveDirac/Disorder/Vertex/Born/WeakDisorder.lean)
equals the normalized gain `⟨w cos θ⟩/⟨w⟩` for the upper-band overlap `w`.
Its complement multiplies the single-particle rate. This divides by a
positive angular mean, not by a rate that vanishes at zero disorder.
For strength `W > 0`, `v ≠ 0`, `ℏ > 0`, `|m| < ε_F`,
[`stationaryBornFermiCircle_current_eq`](../../LeanCondensedMatter/Models/MassiveDirac/Conductivity/Longitudinal/Drude.lean)
uses the upper-band Born transport lifetime. The zero-temperature Drude benchmark
`disorderStrength_mul_zeroTemperatureRelaxationTimeLongitudinalConductivity_bornTransportLifetime_eq`
gives `W σₓₓ = e² ℏ v²(ε_F²−m²) / [π(ε_F²+3m²)]`; for `e ≠ 0` the
unscaled conductivity grows as `1/W`.

**Open:** derive the shell drive and collision kernel from
[finite-time dynamics](scattering-theory.md#finite-time-kinetic-error)
or a projected Kubo vertex. Control coherences, principal-value terms and
the approximation error on the chosen kinetic scale. For Massive Dirac,
show that `W(σₓₓ^Kubo − σₓₓ^Born-RTA) → 0` as `W → 0⁺` after specifying
the other limits. The [Born–Dyson boundary](#proved-model-specific-checkpoints)
alone does not give this for the exact disordered system.

## Open targets

- **R031 — conductivity:** [Control the dressed traces](#dressed-traces-and-conductivity)
  before taking limits. A spectral width is not the switching rate of an external field.
- **R032 — limits:** Identify the [covariant trace per unit volume](../references.md#analytic-foundations-and-roadmap-boundaries)
  with a spatial average under explicit ergodicity and integrability assumptions.
  Bellissard et al. Prop. 1 and Bouclet et al. Prop. 3.20 compress an already defined
  covariant observable. Still needed: bound the difference between its compression
  and the response computed with a finite-box Hamiltonian, per volume at fixed
  regulators and with specified boundary conditions. Specify the
  [order of frequency and switching limits](../../LeanCondensedMatter/QuantumTheory/LinearResponse/Frequency/LimitOrder.lean)
  and of spectral-width removal. A weak-disorder limit is additional;
  justify any exchange of limits. Gauge changes must transport the domains of the
  Hamiltonian, position and current.
- **R047–R048 — disorder and diffusion:** [Match the continuum disorder model and resolve the charge mode](impurity-vertex-correction.md#open-work).
- **R052 — kinetic bridge:** In an isotropic metal test `σ = e² ν_F D`
  with the [shell density of states](#collision-and-relaxation-time-boundary)
  and the diffusion coefficient from the same charge mode.
- **R060–R061 — Hall mechanisms.** The ordered Gaussian result includes X and Ψ.
  Separate skew scattering from side jump under explicit scattering assumptions.
  For weak localization, construct the
  time-reversed scattering channel (Cooperon) separately.
