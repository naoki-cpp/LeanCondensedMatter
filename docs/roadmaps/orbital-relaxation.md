# Orbital and spin relaxation in centrosymmetric models

The [Sohn–Lee–Lee benchmark](https://arxiv.org/pdf/2404.11780#page=2)
concerns a perturbative orbital rate at fixed momentum magnitude. The
[Manchon et al. benchmark](https://arxiv.org/pdf/2512.06355v1#page=2)
concerns a disorder crossover in a spherical `t₂g` model. Neither the orbital
basis nor the scattering times are identified across the two models.

## Target and boundary

**Matrix coefficient.** For dimensionless Cartesian spin-1 matrices `Lᵢ`,
the supplied three-dimensional `p`-orbital model omits a scalar kinetic
term that drops out of commutators:

```text
Hₒₘ(k) = c₁ ∑ᵢ kᵢ² Lᵢ² + c₂ ∑_{i < j} kᵢ kⱼ {Lᵢ, Lⱼ}.
```

Each unordered pair occurs once. [The real matrix](../../LeanCondensedMatter/Models/OrbitalRelaxation/Finite.lean)
is symmetric and even in momentum. `orbitalDoubleCommutator_eq_polynomial`
reduces its double-commutator coefficient to a quartic. For **this integrand**,
[`orbitalRate_eq_sphericalAverage`](../../LeanCondensedMatter/Models/OrbitalRelaxation/SphereMoments.lean)
equates the finite cubature and normalized continuous spherical average.
It does not equate the scattering kernels or supply a Fermi-surface measure.

**Conditional dynamics.** On a finite grid, [`AngularKernelMoments`](../../LeanCondensedMatter/Math/Geometry/FiniteAngularKernel.lean)
assumes unit directions, nonnegative weights and specific zeroth, first and
second gain moments. The coordinate and traceless quadratic modes then have
collision eigenvalues `−I₁` and `−I₂` when nonzero.
[`momentumRate_pos_and_angularRateRatio_mem_Ioo`](../../LeanCondensedMatter/Models/OrbitalRelaxation/KineticClosure.lean)
gives `I₁ > 0` and `0 < I₂/I₁ < 3` for a nonempty grid with `I₂ > 0`.

In the same file `QuasistationaryOrbitalKineticClosure` additionally requires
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
  At the north pole use `Iₗ = (1/2) ∫_{−1}¹ W(u)(1 − Pₗ(u)) du`.
  `continuousZonalCollisionAtNorth_P2` evaluates the collision on `P₂`
  there; `continuousDegreeTwoRate_eq_sphericalAverage` gives the sphere
  integral for continuous `W`. This is not an all-directions eigenfunction theorem.
  Scaling a fixed profile by a positive constant preserves the ratio for
  positive rates. In the specific family `W(u) = a + c u²` with
  `a,c ≥ 0`, `a+c > 0`, the formulas `I₁ = a + c/3`, `I₂ = a + c/5`
  give `3/5 ≤ γₒ ≤ 1`; this is not a bound for arbitrary zonal profiles.

## Multipolar disorder-dependent target

For the assumed spherical model without spin-orbit or phonon scattering,

```text
H(k) = t |k|² I + r (k · L)²,
N∥ = k kᵀ,    N⊥ = |k|² I − N∥,
|k|² H(k) = t |k|² N∥ + (t+r) |k|² N⊥.
```

[Cartesian projectors](../../LeanCondensedMatter/Math/LinearAlgebra/Matrix/CartesianProjectors.lean)
give scaled idempotence and mutual annihilation, including at zero momentum.
`transverse_eq_orbitalHamiltonian` matches `N⊥` to the Cartesian matrix
with `c₁ = c₂ = 1`; `t2gHamiltonian_spectral_decomposition` is the **scaled**
identity above. Normalizing by `|k|²` for `k ≠ 0` and proving the two-pole
resolvent formula off the spectrum remain separate targets.

[Manchon et al., Eqs. (9)–(11)](https://arxiv.org/pdf/2512.06355v1#page=3)
use a short-range scalar impurity model and Born/ladder kinetics. Their
three-dimensional rates are **targets**, not consequences of the projectors:

```text
1/τ_Lz = (1/(2τ)) [(Nₜ/N) ξₜ²/(1+ξₜ²) + (Nᵣ/N) ξᵣ²/(1+ξᵣ²)],
ξₐ = τ/τₐ,   τ = ℏ/(2Γ),   1/τ(Q_{z²}) = 1/τ(Q_{xy}) = (3/5)(1/τ_Lz).
```

Here `Nₜ,Nᵣ` are density-of-states weights, not projector numerators.
For fixed nonzero crystal-field time scales and positive weights the dipole
**rate** scales as `τ` for short scattering times and `1/τ` for long ones;
the lifetime scales oppositely. The clean-side EY-like scaling does not
imply a spin-flip mechanism. In the [cylindrical model](https://arxiv.org/pdf/2512.06355v1#page=4)
the self-energy is not scalar and `L_x, L_y` couple to `Q_yz, Q_zx`, respectively;
the reported `1/τ(Q_{xy})` is **half** the out-of-plane dipole rate, not three fifths.

### Missing orbital-to-band bridge

[`cellFourier_comp_orbitalHopping`](../../LeanCondensedMatter/Crystal/OrbitalBloch.lean)
intertwines finite-range hopping and the cell-periodic Bloch matrix on
finite-support states. A ket moved from `x` to `x − R` contributes
`exp(+i k·R)` with Fourier evaluation `exp(−i k·x)`. Reverse adjoint pairing
suffices for Hermiticity. For [embedded phases](https://arxiv.org/pdf/2106.03595#page=8),
`embeddedBlochEntry_add` gives the entrywise shift `exp(i G·(δ_b − δ_a))`,
not a completed unitary decomposition or an identification of Berry observables.

Deriving this particular Hamiltonian from a crystal still needs the
[local orbital construction](atomic-orbitals.md) and these model-specific steps:

1. An explicitly labeled local orbital fiber (`d_xy, d_yz, d_zx`) at each
   crystal site and a specified inner product. State whether these are atomic
   functions, symmetry-adapted Wannier functions, or abstract local basis
   vectors; an orbital label alone does not identify a continuum wavefunction.
2. A derivation or stated projection of the physical `l = 2` angular-momentum
   operators onto that fiber. Fix phases, basis order, units, and the sign of
   the effective `l = 1` representation. Its matrix similarity to a `p`-orbital
   representation does not identify the underlying atomic orbitals.
3. Model-specific hopping blocks for the existing orbital Bloch transform,
   and a proof that its three-by-three fiber Hamiltonian has the chosen
   symmetry. Crystal symmetry alone constrains allowed terms; it does not
   determine the coefficients `t` and `r`.
4. An explicit near-Γ, quadratic, spherical-approximation hypothesis or a
   derived expansion with a controlled remainder that identifies the Bloch
   fiber with `t |k|² I + r (k · L)²` up to an energy shift. Track which
   conclusions concern the truncated model and which survive a remainder.

## Open kinetic work

1. Prove the continuous all-directions degree-two collision law (Funk–Hecke)
   and derive the closure from specified microscopic dynamics with a controlled
   error. Check positivity if a linearized density matrix is used as a state.
   Fermi-surface averaging and finite temperature are separate steps.
2. Construct the physical traceless quadrupoles and invariant blocks of a
   specified kinetic generator, then derive the rational rates, their asymptotes
   and the component ratio. Treat cylindrical coupled modes separately.
3. Specialize [R047, R048 and R052](transport.md#open-targets) to orbital
   disorder. A 2D first-harmonic result does not determine 3D quadrupole
   lifetimes. Diffusion lengths, interfaces and Pt data require additional
   spatial dynamics, material parameters and boundary conditions.
4. Add spin-½, spin-orbit coupling and an orbital band or projector, resolving
   degeneracy and the source coefficient conventions before a spin-rate claim.
   Strong coupling and total-angular-momentum relaxation are distinct targets.
