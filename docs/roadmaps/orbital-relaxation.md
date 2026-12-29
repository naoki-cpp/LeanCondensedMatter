# Orbital and spin relaxation in centrosymmetric models

[Sohn et al.](https://arxiv.org/pdf/2404.11780#page=2) treat a perturbative
`p`-orbital rate at fixed momentum magnitude. The spherical `t₂g` crossover
below assumes a different orbital basis and scattering model.

## Target and boundary

**Matrix coefficient.** For dimensionless Cartesian spin-1 matrices `Lᵢ`,
the supplied three-dimensional `p`-orbital model omits a scalar kinetic
term that drops out of commutators:

```text
Hₒₘ(k) = c₁ ∑ᵢ kᵢ² Lᵢ² + c₂ ∑_{i < j} kᵢ kⱼ {Lᵢ, Lⱼ}.
```

Here `{A,B} = AB + BA` and each pair occurs once: `c₁ = c₂` gives `c₁(k·L)²`.
Counting ordered pairs as in [Sohn et al., Eqs. (2), (5)](https://arxiv.org/pdf/2404.11780#page=2)
would double the mixed term at fixed `c₂`; their `c₁ = 2c₂` must not be
imposed on this matrix. [The real matrix](../../LeanCondensedMatter/Models/OrbitalRelaxation/Finite.lean)
is symmetric and even in momentum. `orbitalDoubleCommutator_eq_polynomial`
reduces its double-commutator coefficient to a quartic. For **this integrand**,
[`orbitalRate_eq_sphericalAverage`](../../LeanCondensedMatter/Models/OrbitalRelaxation/SphereMoments.lean)
equates the finite cubature and normalized continuous spherical average.
The cubature is not a probability measure on that sphere: its weights sum
to `7/15` and one node is `(k,k,k)`, off the radius-`k` sphere for `k > 0`.

**Conditional dynamics.** On a finite grid, [`AngularKernelMoments`](../../LeanCondensedMatter/Math/Geometry/AngularKernel.lean)
assumes unit directions, nonnegative weights and specific zeroth, first and
second gain moments. The coordinate and traceless quadratic modes then have
collision eigenvalues `−I₁` and `−I₂` when nonzero. For each incoming `p`,
`lossRates_eq_legendre` gives `Iₗ = ∑q K(p,q)(1 − Pₗ(p·q))` for `l = 1,2`,
even if `K` is not zonal. The gap `3 I₁ − I₂ = (3/2) ∑q K(p,q)(1 − p·q)²`
implies `I₁ > 0` and `0 < I₂/I₁ < 3` when `I₂ > 0` and the grid is nonempty
(`momentumRate_pos_and_angularRateRatio_mem_Ioo`).

[`QuasistationaryOrbitalKineticClosure`](../../LeanCondensedMatter/Models/OrbitalRelaxation/KineticClosure.lean) additionally requires
`ℏ > 0`, positive degree-two loss and a nonzero selected quadrupole.
It **assumes** both quasistationary quadrupole balance and the coupling to
polarization at every time. Under these hypotheses `polarization_eq_exp`
and `polarization_eq_exp_momentumScatteringTime` give, at radius `k`,

```text
τₘ = 1/I₁,    τ₂ = 1/I₂,    γₒ = τₘ/τ₂ = I₂/I₁,
P(t) = P(0) exp(−Γₒ t),
Γₒ = [2 k⁴/(15 ℏ²)] (2 c₁² + 3 c₂²) τ₂,    τ₂ = τₘ/γₒ.
```

Neither collision time is the orbital polarization lifetime. A strictly
positive decay rate also needs `k ≠ 0` and `(c₁,c₂) ≠ (0,0)`. Setting
`k = k_F` as in Sohn et al., Eq. (4), is a separate approximation;
the closure does not justify an extrapolation to the clean limit.
The [source note](../references.md#centrosymmetric-orbital-and-spin-relaxation)
records the reciprocal ratio printed in supplemental Eqs. (18), (36) and
(55); `angularRateRatio` follows the definitions of the times.

## Finite and continuous angular benchmarks

- [Six directions](../../LeanCondensedMatter/Models/OrbitalRelaxation/OctahedralScattering.lean).
  For weights nonnegative at `−1, 0, 1`, the signed coordinate axes give
  `I₁ = 2 W(−1) + 4 W(0)` and `I₂ = 6 W(0)` as **sums**.
  By `octahedral_quadrupole_nonzero_iff`, only diagonal quadrupoles
  are visible. `octahedral_polarization_eq_exp` needs the supplied diagonal
  closure, hence `W(0) > 0`; backward scattering alone does not relax that mode.
- [Continuous zonal profiles](../../LeanCondensedMatter/Models/OrbitalRelaxation/ContinuousZonalScattering.lean).
  For incoming direction `p = R e_z` and outgoing `q = R k` in an orthogonal
  frame, integrate `W(p·q)(f(q) − f(p))` over the normalized unit-sphere chart
  of `k`. This models elastic isotropic scattering in [Sohn et al., Eq. (3)](https://arxiv.org/pdf/2404.11780#page=2).
  `continuousCollision_coordinate` and `continuousCollision_quadrupole` give
  `−I₁ pᵢ` and `−I₂ (pᵢ pⱼ − δᵢⱼ/3)` in every such frame, including `i ≠ j`,
  with `Iₗ = (1/2) ∫_{−1}¹ W(u)(1 − Pₗ(u)) du`. The [latitude moments](../../LeanCondensedMatter/Math/Geometry/SphericalMoments.lean)
  use Mathlib’s trigonometric integrals; monotone substitution gives the polar
  integral without a general Funk–Hecke theorem.
  For a nonnegative integrable density with support of positive measure in
  `(−1,1)`, `continuousRates_pos_and_angularRateRatio_mem_Ioo` gives
  `I₁, I₂ > 0` and `0 < γₒ < 3`. The integral identities alone do not imply
  positivity: Lean assigns zero to a nonintegrable integral.
  Scaling a fixed profile by a positive constant preserves the ratio for
  positive rates. In the specific family `W(u) = a + c u²` with
  `a,c ≥ 0`, `a+c > 0`, the formulas `I₁ = a + c/3`, `I₂ = a + c/5`
  give `3/5 ≤ γₒ ≤ 1`; this is not a bound for arbitrary zonal profiles.

**Controlled two-mode benchmark.** For an integrable nonnegative zonal density
nonzero on a set of positive angular measure, use `d = I₂ > 0` from the
continuous loss-rate theorem and let `A = orbitalRate(axis,ℏ,1,c₁,c₂,k) > 0`.
The [explicit two-mode dynamics](../../LeanCondensedMatter/Models/OrbitalRelaxation/DynamicClosure.lean)
assume `P′ = −A Q` and `Q′ = P − d Q`. The supplied ODE is not a microscopic
derivation from Sohn et al., Eq. (3). Since `P² + A Q²` is nonincreasing,
`M = √(A (P(0)² + A Q(0)²))` bounds `|P′|`. The quadrupole
error `Q − P/d` has the decaying initial mismatch and a forced term
bounded by `(M/d²)(1 − exp(−dt))`. With `Q(0)=P(0)/d`, the polarization
error against `P(0)exp(−(A/d)t)` is at most
`(M/d)(1 − exp(−(A/d)t))` for all `t ≥ 0`.
The two rates `d` and `A/d` are distinct; the bound controls the reduction
when the quadrupole decays rapidly relative to the polarization.
This does not justify extrapolating to `d → 0` or setting `k = k_F`.

**Exact overdamped modes.** If `d² > 4 A > 0`, the same two-mode
system has exact rates `λ₋ = (d − √(d²−4A))/2` and
`λ₊ = (d + √(d²−4A))/2`. For arbitrary initial data, the polarization
is the sum of these two exponentials with coefficients
`(λ₊P₀ − A Q₀)/(λ₊−λ₋)` and `(A Q₀ − λ₋P₀)/(λ₊−λ₋)`.
The slow coefficient can vanish; this is not a universal single
long-time rate for every initial condition. The quasistationary rate
`Γ = A/d` underestimates the slow eigenvalue:
`λ₋−Γ = λ₋²/d ≤ 4 A²/d³`. This comparison concerns the strictly
overdamped two-mode model.

**Critical and oscillatory modes.** With `b=d/2` and `B=bP₀−A Q₀`,
the repeated root `A=b²` gives `P(t)=e^(−bt)(P₀ + Bt)`. Below critical
damping (`A>b²`), write `ν=√(A−b²)`; then
`P(t)=e^(−bt)(P₀ cos(νt) + (B/ν) sin(νt))` and the amplitude
is bounded by `e^(−bt) √(P₀²+(B/ν)²)`. In both cases the exact
quadrupole follows from the other component of the same two-mode solution,
`A Q=−P′`. The oscillatory envelope rate is `d/2`, not `A/d`.
This is not a derivation of a microscopic weak-scattering lifetime.

## Matrix kinetic equation and its finite-shell projection

On a finite fixed-radius direction grid, [KineticProjection](../../LeanCondensedMatter/Models/OrbitalRelaxation/KineticProjection.lean)
supplies the density equation from [Sohn et al., Eq. (3)](https://arxiv.org/pdf/2404.11780#page=2)
with the ordered precession `Tₚ X = (iℏ)⁻¹[Hₚ,X]` and a specified
entrywise gain-minus-loss kernel. Assume the symmetric, nonnegative
transition weights and angular moment identities; neither a Born derivation
of those weights nor the neglect of direct impurity orbital torque follows
from centrosymmetry. The finite angular mean uses equal weights on the
chosen direction indices. Use the ordered-pair conversion in the model
definition above when comparing coefficients with the paper.

The collision operator kills the constant dipole probe `L` and acts by
`−I₂` on `Kₚ = Tₚ L`, a traceless quadratic angular field.
Trace cyclicity transfers precession with a minus sign to the probe.
[MicroscopicReduction](../../LeanCondensedMatter/Models/OrbitalRelaxation/MicroscopicReduction.lean)
therefore derives, without assuming a two-mode span,

```text
P = mean Re Tr(L ρ),     Q = mean Re Tr(K ρ)/A,
P′ = −A Q,              Q′ = P − I₂ Q + R,
R = mean Re Tr((−T K − A L) ρ)/A.
```

Here `A > 0` is the existing sphere-averaged double-commutator coupling.
The finite weighted average gives that same coefficient if the pure and mixed
fourth moments agree with the sphere. The residual as written also captures a
possible mismatch of the finite angular sample. On a finite time interval the
weighted error against a homogeneous two-mode solution is bounded by its
initial value plus `√A t sup |R|`. The
[full-matrix energy estimate](../../LeanCondensedMatter/Models/OrbitalRelaxation/KineticEnergy.lean)
makes the squared Frobenius sum nonincreasing, so an explicit finite-window
bound uses the residual probe and initial density, with no supplied residual
bound. This coarse estimate grows linearly in time and does not prove the
feedback is small at the relaxation timescale.

For the same finite kinetic equation, `integral_orbitalAngularDissipation` gives
the exact energy drop on `[a,b]`: it equals the time integral of
`∑_{p,q} W(p,q) ‖ρ_q − ρ_p‖²_F` over **ordered** angular pairs (both densities
at the same time). If `W ≥ m > 0`, `angularSpread_integral_le_energy_drop`
bounds the time integral of the unweighted pair spread by this drop divided by
`m`. This controls a time integral, not the instantaneous feedback: the spread
also vanishes on every angularly constant matrix, including non-dipole ones.

There is a sharper tracking bound when the finite grid centers the **matrix**
probe `B = −T K − A L`, i.e. `∑ₚ Bₚ = 0`. With `N>0` grid points,
`d=I₂>0`, positive `m` as above, and
`σ² = N⁻¹ ∑ₚ ‖Bₚ‖²_F`, write `e = (P−u)² + A(Q−v)²` for the squared error
against an unforced two-mode solution. Then
`e(t) ≤ e(a) + σ² [E(a)−E(t)]/(4 N² A d m)` on the kinetic window, where
`E = ∑ₚ ‖ρₚ‖²_F`. Indeed, the centered trace pairing only sees differences,
and completing the square gives `e′ ≤ A R²/(2d)`. This estimate has no
factor growing with the length of the window. It is not a pointwise decay
estimate on `R`, and a scalar fourth-moment fit alone does not supply matrix
centering.

For the actual six signed axes, `octahedral_sum_shellFeedbackProbe` evaluates
the entire matrix sum as `[12r⁴(c₁²−c₂²)/(5ℏ²)] L`, independently of the
three sampled scattering weights. Thus for nonzero radius and ℏ this grid
centers the probe **iff** `c₁²=c₂²`; cubic symmetry alone is insufficient.
On that locus `octahedral_centered_feedback_energy` gives
`∑ₚ ‖Bₚ‖²_F = 6A²`. In the positive-coupling, positive-rate regime above
the tracking estimate specializes to
`e(t) ≤ e(a) + A [E(a)−E(t)]/(144 d m)` since `N=6`.
This is neither pointwise cancellation at the nodes nor a decay time.
The axes-and-corners quadrature takes eight copies of each signed axis and
nine of each normalized cube corner, giving 120 equally weighted labels.
For a unit direction, write `P = n nᵀ` using Mathlib's `Matrix.vecMulVec`.
The rank-one multiplication and transpose identities give `P L P = 0`
for a skew-symmetric dipole, so `[P,[P,L]] = P L + L P`
(`CartesianProjectors.outer_double_commutator`). Up to a scalar matrix the
Hamiltonian is `−c₁ r² P` on axes and `−c₂ r² P` on corners. Their projector
sums, including multiplicity, are `16 I` and `24 I`. Keeping these sums
separate gives the full matrix cancellation for arbitrary couplings
(`axesCorners_sum_shellFeedbackProbe`).
`axesCornersConstantMoments` realizes the grid with a nonnegative constant
scattering kernel, and strictly positive rate supplies the lower bound for
the existing two-mode energy estimate. This is a finite-grid example:
an anisotropic physical shell still requires its own centering argument.

On a centered finite grid, `shellDipole_exp_error_sq_le` compares **the actual
kinetic dipole** directly to an exponential, without assuming an unforced
comparison solution. Put `k=A/d²`, `C=Σₚ‖Bₚ‖²_F/(2N³Adm)`,
and `u(t)=P(a)exp(−(A/d)(t−a))`. The bound is

```text
|P(t)−u(t)|² ≤ A|Q(a)−P(a)/d|² + C [E(a)−E(t)] + k² P(a)²/2.
```

The terms separate preparation of the initial quadrupole, dissipation
available to all discarded modes, and finite quadrupole inertia. The proof
uses the full matrix equation: the squared two-moment error plus
`C E + k²u²/2` cannot increase. In particular the estimate remains valid at
`t=a+d/A` (one predicted relaxation time). On the axes-and-corners shell,
`axesCornersConstant_shellDipole_exp_error_sq_le` establishes it with
`N=120`, `d=120m`, and no centering hypothesis. For fixed Hamiltonian and
bounded initial energy, the second term is bounded by a constant times
`m⁻²`; the third is proportional to `m⁻⁴` for fixed initial dipole. Small
total error also requires the displayed initial mismatch to be small. This
controls a finite matrix trajectory, not a material or continuum lifetime.

Nor can the residual be set to zero on grounds of parity:
[ModeObstruction](../../LeanCondensedMatter/Models/OrbitalRelaxation/ModeObstruction.lean)
shows that at nonzero radius and `c₁² ≠ c₂²`, the second Hamiltonian
commutator of the Cartesian z dipole has nonzero equatorial contrast
`4r⁴(c₁²−c₂²)` in its normalized real trace. The contrast annihilates
all matrix-valued polynomials of degree at most two on that equator.
This disproves invariance of that ansatz under the Hamiltonian commutator,
not invariance in every parameter regime.

## Multipolar disorder-dependent target

For the assumed spherical model without spin-orbit or phonon scattering,

```text
H(k) = t |k|² I + r (k · L)²,
N∥ = k kᵀ,    N⊥ = |k|² I − N∥,
|k|² H(k) = t |k|² N∥ + (t+r) |k|² N⊥.
```

**Fixed-momentum commutator equation.** For nonzero momentum let `P = N⊥/|k|²`, `Q = I−P`,
`δ = r|k|²` and `Ω = ω + 2iΓ` with real `ω, Γ` and `Γ ≠ 0`.
[`t2g_commutator_equation_solution`](../../LeanCondensedMatter/Models/OrbitalRelaxation/CommutatorEquation.lean)
solves `ΩY−[H,Y]=X` uniquely for any supplied source matrix `X`:

```text
Y = (PXP + QXQ)/Ω + PXQ/(Ω−δ) + QXP/(Ω+δ).
```

The scalar kinetic energy in `H` cancels in the commutator. Mathlib's
associative-ring identities and the
[idempotent block calculation](../../LeanCondensedMatter/Math/RingTheory/Idempotents/Commutator.lean)
give the solution directly, without requiring `|δ/Ω| < 1`.
Nonzero width makes all three denominators nonzero. At `δ = 0` they
coincide; the formula does not divide by the splitting.
No self-consistency, on-shell integral, low-frequency replacement, or
relaxation rate follows from this fixed-momentum solve alone.

[Cartesian projectors](../../LeanCondensedMatter/Math/LinearAlgebra/Matrix/CartesianProjectors.lean)
give scaled idempotence and mutual annihilation, including at zero momentum.
`transverse_eq_orbitalHamiltonian` matches `N⊥` to the Cartesian matrix
with `c₁ = c₂ = 1`; `t2gHamiltonian_spectral_decomposition` is the **scaled**
identity above. For `q = |k|² ≠ 0` and `z` away from both energies,
[`resolvent_t2gHamiltonian_eq_projectors`](../../LeanCondensedMatter/Models/OrbitalRelaxation/Resolvent.lean)
gives [Manchon et al., Eq. (4)](https://arxiv.org/pdf/2512.06355v1#page=2):

```text
G(z) = (N∥/q)/(z − tq) + (N⊥/q)/(z − (t+r)q).
```

The unnormalized inverse and `trace_resolvent_t2gHamiltonian` also hold
at `k = 0`. The trace weights are one and two; if `rq = 0`, both terms
share a single pole. This is a fixed-momentum identity, not a DOS integral.
Mathlib's `spectrum.resolvent_eq` requires resolvent-set membership;
the [scaled-idempotent identity](../../LeanCondensedMatter/Math/RingTheory/Idempotents/WeightedSum.lean)
proves it directly from `X² = rq X` for `X = r N⊥`, without dividing by `rq`.

**Finite-width source.** For real energy `ε`, nonzero scalar width `Γ`, and
fixed `k ≠ 0`, [the orbital source](../../LeanCondensedMatter/Models/OrbitalRelaxation/Resolvent.lean)
follows directly from the resolvents at `ε ± iΓ`. The plus branch is retarded
for `Γ > 0`; changing the sign of the width exchanges the half-planes. Write `P = N⊥/q`,
`gⱼᴿ/ᴬ = (ε ± iΓ − Eⱼ)⁻¹`, `Eₜ = tq`, `Eᵣ = (t+r)q`:

```text
XGᴬ − GᴿX = 2i LΓ(ε−Eₜ) X + (gᵣᴬ−gₜᴬ) XP − (gᵣᴿ−gₜᴿ) PX.
```

Here `LΓ(x) = Γ/(Γ²+x²)` uses the
[scalar Lorentzian API](../../LeanCondensedMatter/Math/Analysis/Lorentzian/Kernel.lean).
If `XP = PX = 0`, only the longitudinal term survives; replacing its
weight by the transverse one agrees only at equal band energies or their
midpoint. At fixed nonzero splitting on the longitudinal shell, the
longitudinal weight is `1/Γ` while the transverse weight is
`Γ/(Γ²+(Eᵣ−Eₜ)²)`. Taking an on-shell limit does not justify exchanging
the poles. The separate frequency replacement `ω+2iΓ → 2iΓ` concerns
`|ω| ≪ 2Γ`; it is not part of the source identity. Neither the shell
integration nor the low-frequency closure is established here.

**Angular block weights.** At unit radius let `Q=nnᵀ` and `P=I−Q`.
The [Cartesian fourth moment](../../LeanCondensedMatter/Math/Geometry/SphericalMoments.lean)
is the sum of the three Kronecker-delta pairings divided by 15. Thus
the [entrywise block averages](../../LeanCondensedMatter/Models/OrbitalRelaxation/AngularBlocks.lean)
are

```text
⟨QXQ⟩ = (Tr(X) I + X + Xᵀ)/15,
⟨PXQ⟩ = ⟨QXP⟩ = (4X − Xᵀ − Tr(X) I)/15.
```

For an antisymmetric real dipole generator the mixed blocks each give
`X/3`; for a symmetric traceless quadrupole they give `X/5`. This
explains an angular factor of `3/5` in the spherical calculation of
[Manchon et al., Appendix A](https://arxiv.org/pdf/2512.06355v1#page=6).
The formal average is the normalized spherical-coordinate chart,
not a radial or finite-temperature average. A relation between physical
relaxation rates also requires radial integration and self-consistent
kinetics.

**DOS convention (not formalized).** Eq. (5) of v1 prints the advanced
trace without an explicit imaginary part. For `t, t+r > 0` and scalar
`z = ε − iη` with `η > 0`, use `+Im Tr G(z)/π` as the broadened DOS
integrand. In the unbounded continuum, `|k|² Re Tr G(z)` tends to
`−1/t − 2/(t+r)`, so the full complex trace is not radially integrable.

[Manchon et al., Eqs. (5), (9)–(11)](https://arxiv.org/pdf/2512.06355v1#page=2)
use short-range scalar impurities and Born/ladder kinetics. For positive
`ℏ, ε, Γ, t, t+r`, the 3D **target**, not a projector identity, is

```text
1/τ_Lz = [Nₜ ξₜ²/(1+ξₜ²) + Nᵣ ξᵣ²/(1+ξᵣ²)] / (2τ N),    τ = ℏ/(2Γ),
N = Nₜ + 2 Nᵣ,    1/τ(Q_{z²}) = 1/τ(Q_{xy}) = (3/5)(1/τ_Lz).
```

This target follows [App. A, Eqs. (A14)–(A16)](https://arxiv.org/pdf/2512.06355v1#page=7):
for `u = t, t+r` respectively, the single-branch DOS is `√ε/(4π² u^(3/2))`
and `ξ = (ε/2Γ)(r/u)`. The times printed after Eq. (10) give the reciprocal
**band factor** `u/r` in `τ/τₐ`. The appendix choice agrees with splitting
`r k²` at `k² = ε/u` and gives zero rate for `r = 0`.

The appendix takes `Ω = ω + 2iΓ ≈ 2iΓ`; the series needs `|ξ| < 1` on both
branches. The authors report a direct solution beyond this range.
For fixed nonzero splitting the rational **rate** scales as `τ` for short and
`1/τ` for long scattering times. The latter does not imply spin flips.
In the [cylindrical model](https://arxiv.org/pdf/2512.06355v1#page=4) the self-energy
is not scalar, `L_x, L_y` couple to `Q_yz, Q_zx`, and `1/τ(Q_{xy})` is **half**
the out-of-plane dipole rate, not three fifths.

### Missing orbital-to-band bridge

Separate the cell Fourier transform from the choice of orbital positions
inside a cell. Neither construction selects the local orbitals.

**Proved.** For finitely many orbitals and hopping terms,
[`cellFourier_comp_orbitalHopping`](../../LeanCondensedMatter/Crystal/OrbitalBloch.lean)
intertwines hopping and the periodic matrix on finite-support states.
Moving a ket from `x` to `x − R` gives a factor `exp(+i k·R)` with Fourier
phase `exp(−i k·x)`. A permutation matching reversed displacements to adjoint
blocks suffices for Hermiticity.

For any finite cell matrix `H(k)`, `orbitalEmbeddingUnitary` is
`D(k) = diag(exp(i k·δ_a))`; `embeddedBlochMatrix_eq_conjTranspose_mul_mul`
gives `D(k)† H(k) D(k)`. If `H(k+G) = H(k)`,
`embeddedBlochEntry_add` multiplies entry `ab` by `exp(i G·(δ_b − δ_a))`.
The shift uses **G**, as in [Fuchs and Piéchon, Appendix A](https://arxiv.org/pdf/2106.03595#page=8),
not the k printed immediately after [Eq. (60) in the Cayssol–Fuchs preprint](https://arxiv.org/pdf/2012.11941v4#page=19).
For a full discrete lattice in finite dimension, `embeddedBlochMatrix_periodic_iff`
and double reciprocity give strict periodicity at k exactly when `δ_b − δ_a`
is a lattice vector for every nonzero `H_ab(k)`, assuming cell periodicity.
An identically zero coupling imposes no condition on the two positions.

**Fourier target.** For a full lattice in finite dimension, normalize Haar
measure on the reciprocal torus to mass one. Extend the cell transform to
a unitary from square-summable lattice states onto square-integrable orbital
amplitudes and prove that hopping becomes matrix multiplication in each fiber.
Include derivatives of `D` when comparing Berry connections; entrywise
covariance does not make them equal.
A reciprocal fundamental cell need not be the first Brillouin zone.

**Model target.** In the [atomic construction](atomic-orbitals.md), use the
orthonormal triplet `(d_yz,d_zx,d_xy)` for Cartesian slots `(x,y,z)`. A different
order requires conjugating every operator by the same permutation. The sign
in `Q Jᵢ Q = −ℏ Lᵢ` drops out of the spherical Hamiltonian but not out of an
orbital observable. Supply symmetry-compatible hopping and bound the remainder
of the expansion near Γ, or state the spherical truncation as an assumption.
Cubic symmetry alone fixes neither that form nor its coefficients.

## Open kinetic work

1. **Transfer the finite relaxation-window control to a physical shell.** Use the finite
   projection above and an independent coercivity bound on the mean-zero angular
   sector, not `I₂` as a proxy for all angular loss rates. A symmetric finite kernel
   with a positive uniform lower bound `w₀` has a gap lower bound `N w₀` for the
   unnormalized gain/loss sum over `N` directions. For the centered tracking bound above, establish the
   matrix cancellation and quantify the probe size on physical angular grids;
   without centering a mean-mode remainder must also be controlled. In the two-mode model `A/I₂²` is the scale ratio.
   Neglect of direct impurity orbital relaxation is a different approximation;
   weakening a fixed-shape kernel at fixed `A>0` makes this ratio larger.
   Separately derive the physical elastic collision and on-shell geometry before
   interpreting the reduced rate as a Fermi-surface or device lifetime.
2. Construct the physical quadrupoles and invariant kinetic blocks. Derive
   the rational rates, asymptotes and component ratio, separating cylindrical modes.
3. Specialize [R047, R048 and R052](transport.md#open-targets) to orbital disorder.
   A 2D first harmonic does not fix 3D quadrupole lifetimes. Diffusion lengths
   and Pt interfaces need spatial dynamics, material data and boundary conditions.
4. Add spin-½, spin-orbit coupling and an orbital band or projector. Resolve
   degeneracies before deriving spin rates. Strong coupling and total-angular-momentum
   relaxation are distinct targets.
