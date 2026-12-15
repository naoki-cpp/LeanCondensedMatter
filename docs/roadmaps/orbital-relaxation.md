# Orbital and spin relaxation in centrosymmetric models

This roadmap has two related targets: the perturbative orbital relaxation of
Sohn, Lee, and Lee (2024), and the disorder-dependent dipolar and quadrupolar
relaxation of Manchon et al. (2025). Lean statements must be defined from
explicit models and hypotheses, not copied from approximate calculations.
Finite matrix and conditional collision results do not yet prove either
paper's full kinetic derivation.

They also do not yet derive an orbital Bloch Hamiltonian from a crystal. Until
the model-origin bridge below is proved, a theorem about a supplied `H(k)` is
a theorem about that matrix model, not about a crystal built from atomic orbitals.

## Target and boundary

The first target is the orbital sector of a centrosymmetric, three-dimensional
spin-1 `p`-orbital model. At a fixed momentum magnitude `k`, let `Lᵢ` be the
dimensionless spin-1 orbital matrices and set

```text
Hₒₘ(k) = c₁ ∑ᵢ kᵢ² Lᵢ² + c₂ ∑_{i < j} kᵢ kⱼ {Lᵢ, Lⱼ}.
```

The off-diagonal sum uses **one term per unordered pair**; an ordered
`i ≠ j` sum would count each pair twice. With real `c₁,c₂`, the
Cartesian orbital Hamiltonian is real symmetric and even in momentum:
`orbitalHamiltonian_transpose` and `orbitalHamiltonian_neg` in
[`Models/OrbitalRelaxation/Finite.lean`](../../LeanCondensedMatter/Models/OrbitalRelaxation/Finite.lean)
prove these finite-matrix properties. The scalar `c₀|k|² I` does not affect
the commutator dynamics.

For a nonnegative rotationally invariant elastic-scattering kernel `W`, define

```text
Iₗ = (1/2) ∫_{-1}^{1} W(u) (1 - Pₗ(u)) du,
τₘ = 1/I₁,       τ₂ = 1/I₂,       γₒ = τₘ/τ₂ = I₂/I₁.
```

Here `τₘ` is the momentum scattering time and `τ₂` the degree-two angular
relaxation time (`τ*` in the supplement's orbital calculation). Neither is
the orbital polarization decay time `τₒ`. The Lean definition `angularRateRatio`
uses the loss rates directly. Its interpretation as the dimensionless factor
`γₒ` of Sohn et al., Eq. (4), uses this scattering model, integrability and
`I₁,I₂ > 0`. The conditional orbital rate at fixed radius is

```text
Γₒ(k) = (2 k⁴ / (15 ℏ²)) (2 c₁² + 3 c₂²) τ₂
      = (2 k⁴ / (15 ℏ² γₒ)) (2 c₁² + 3 c₂²) τₘ,
```

with `ℏ > 0`, fixed `|k|`, and the stated perturbative closure. The exact matrix and continuous spherical-angular coefficient are
proved by `orbitalDoubleCommutator_eq_polynomial`,
`sphericalAverage_orbitalDoubleCommutator`, and
`orbitalRate_eq_sphericalAverage`. Under the stated kinetic closure the
corresponding exponential decay is also proved. Positivity and any inference
about the inverse dependence of the relaxation time on `τₘ` require the
appropriate nonzero-coupling and positive-scattering assumptions.

This is a conditional second-order result for its stated regime, not a uniform
law for every disorder strength. It must not be extrapolated to the clean
limit. The angular collision times `τₘ` and `τ₂` are not automatically the
lifetime `τ` derived from a short-range-impurity self-energy below.

The perturbative density-matrix ansatz and second-order kinetic equation in
the supplement are approximations. An initial formalization may take the
effective double-commutator equation as a named physical hypothesis. A later,
stronger result could derive it from a specified Boltzmann equation with a
remainder estimate or a controlled weak-coupling limit. Neither route may
silently turn `≈` into equality. The linearized matrix ansatz is not
automatically positive for arbitrary polarization, so positivity is either a
separate bounded-polarization hypothesis or outside the linearized statement.

## Multipolar disorder-dependent target

Manchon et al. study the spherical approximation to a three-dimensional
`t₂g` model without spin-orbit coupling or phonon scattering:

```text
H(k) = t |k|² I + r (k · L)².
```

Here `L` is dimensionless spin-1 orbital angular momentum. Reuse of the first
model's matrix lemmas requires an explicit basis, units, and coefficient
identification; the `p`-orbital and `t₂g` interpretations are not interchangeable
by name alone. For `|k| > 0`, in the supplied Cartesian spin-1 representation, the longitudinal
and transverse projectors are `P∥ = kkᵀ/|k|²` and
`P⊥ = I - P∥ = (k · L)²/|k|²`, with energies `t|k|²` and `(t+r)|k|²`, respectively.
The unnormalized numerator identities and scaled Hamiltonian decomposition are proved.
Normalized projector and two-pole resolvent endpoints remain separate finite-matrix targets.
This Cartesian labeling does not identify the crystal orbital fiber or the paper's band labels.

### Missing orbital-to-band bridge

The [atomic orbital roadmap](atomic-orbitals.md) specifies the local basis.
The finite-support algebraic Fourier intertwining theorem for finite-range hopping is available. It does not provide a unitary Fourier transform or a direct-integral decomposition of a completed Hilbert space. Deriving this particular
`H(k)` still requires the following inputs and proofs.

1. An explicitly labeled local orbital fiber (`d_xy`, `d_yz`, `d_zx`) at each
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

The exact projector identities below can be proved before this bridge, but
their physical interpretation stays conditional on it. This boundary is also
needed before identifying a matrix expectation with a measured orbital moment.

The paper assumes scalar, short-range, delta-like impurity scattering and
uses a Born self-energy and ladder-equivalent kinetic equation. Its
three-dimensional dipole rate, in the paper's notation, is

```text
1/τ_L = (1/(2τ)) [(Nₜ/N) ξₜ²/(1+ξₜ²) + (Nᵣ/N) ξᵣ²/(1+ξᵣ²)],
ξₐ = τ/τₐ,  τ = ℏ/(2Γ).
```

The rate is proportional to `τ` when `τ` is small relative to both crystal-field
times, and to `1/τ` when it is large. The *orbital relaxation time* has the
opposite scalings. The paper calls these DP-like and EY-like, respectively;
clean-side EY-like scaling does not assert an ordinary spin-flip mechanism.
For the specified three-dimensional components, the quadrupole rate is
`1/τ_Q = (3/5)(1/τ_L)`. First formalize these as consequences of an explicit
finite-dimensional kinetic generator. Deriving that generator from a
disorder-averaged Green function, energy/momentum integration, and controlled
approximations is a separate, stronger target. The rational rate is
nonperturbative in the scattering/crystal-field ratio *within* those
approximations, not an exact theorem for arbitrary disorder.

In the cylindrical `k_z = 0` model the self-energy is no longer scalar. The
in-plane dipoles `L_x,L_y` couple to `Q_yz,Q_zx`, respectively, and the
corresponding two-by-two kinetic blocks can have damped oscillatory solutions.
This is a subsequent symmetry-reduced target. Diffusion coefficients and
relaxation lengths require additional velocity/current, spatial-gradient,
and transport-normalization assumptions.

## Work sequence

1. **Orbital-to-band foundations.** Reuse the local representation in
   [atomic orbitals](atomic-orbitals.md) (R001) and the lattice/Fourier bridge
   (R046). Specialize the local three-orbital fiber, projected angular momentum
   and hopping to this model; full crystal classification is not required. Record the
   near-Γ spherical reduction as an explicit hypothesis or prove it with a
   remainder bound. Until this is available, label model-specific matrix
   results as conditional.
2. **Finite orbital benchmark (proved).** The Cartesian orbital generators,
   real-symmetric and inversion-even Hamiltonian, and exact matrix
   double-commutator polynomial are implemented in `Finite.lean`.
   These are identities of the specified matrix model; deriving the model
   from a crystal belongs to step 1.
3. **Angular and collision benchmark.** The normalized continuous sphere moments
   (including fourth-order moments), six-direction collision eigenvalues, and
   continuous zonal `P₂` loss rate at a reference pole are proved. The
   **all-directions** isotropic collision operator and its full degree-two
   eigenfunction/Funk–Hecke theorem remain to be established; distinguish
   that target from the momentum mode `I₁`.
4. **Orbital relaxation endpoint.** The rate `Γₒ(k)` and exponential
   polarization decay are proved **conditional on a supplied quasistationary
   second-order kinetic closure**; they do not derive that closure from
   microscopic dynamics. A controlled closure derivation, Fermi-surface
   average, and finite-temperature extension remain open.
5. **Multipolar finite benchmark.** The Cartesian longitudinal/transverse numerator identities
   and scaled `t₂g` Hamiltonian decomposition are proved. Define the physical traceless
   quadrupole sector, complete the normalized projector and two-pole resolvent endpoints,
   identify invariant
   dipole/quadrupole blocks of a specified kinetic generator; and prove the
   rational rate, both limiting scalings, and the three-dimensional rate ratio.
6. **Disorder-to-kinetics bridge.** Specialize the shared [disorder and kinetic
   targets](transport.md#open-targets) (R047, R048, R052) to the orbital
   Hamiltonian and impurity ensemble. Identify its angular collision times
   with the microscopic lifetime under explicit measure, approximation and
   convergence hypotheses. The two-dimensional first-harmonic theorem is not
   the three-dimensional degree-two closure. Cylindrical coupled modes and
   spatial diffusion require their own model-specific statements.
7. **Spin extension.** Add spin-1/2 on the tensor product, spin-orbit coupling,
   and a specified orbital band or projector. Treat the degenerate orbital
   subspace explicitly before deriving a spin rate. Strong spin-orbit coupling
   and total-angular-momentum relaxation form a later, distinct benchmark.

The paper's Pt tight-binding simulations, fitted device relaxation lengths,
interface effects, anisotropy, and the conversion from length to time require
additional material, boundary, and diffusion assumptions. They are evidence
for the mechanism, not consequences of the finite kinetic benchmark.

## Existing repository boundary

`LinearAlgebra.Matrix.CartesianProjectors` uses Mathlib's finite-coordinate outer products
and owns their unnormalized transverse complements over commutative rings, with scaled
idempotence and mutual annihilation even at zero momentum. The spherical `t₂g` realization
under `Models.OrbitalRelaxation.Finite` supplies `transverse_eq_orbitalHamiltonian`
and `t2gHamiltonian_spectral_decomposition` for the assumed Cartesian matrix model.

`Geometry.FiniteAngularKernel` owns the gain-minus-loss collision action,
`AngularKernelMoments`, and the conditional coordinate and traceless-quadratic eigenmode
identities. The octahedral model proves the moment hypotheses for its six-direction kernel
and consumes this general finite algebra; neither module proves the continuous all-directions
Funk–Hecke theorem.

The normalized continuous spherical-coordinate average and its Cartesian fourth moments
live in `Geometry.SphericalMoments`.
[`Models/OrbitalRelaxation/SphereMoments.lean`](../../LeanCondensedMatter/Models/OrbitalRelaxation/SphereMoments.lean)
proves `sphericalAverage_orbitalDoubleCommutator` and
`orbitalRate_eq_sphericalAverage`: the physical double commutator has its
continuous spherical-coordinate average, and the finite-cubature rate agrees
with it **for this quartic integrand**. These results do not identify the
spherical chart measure with an arbitrary Fermi-surface probability measure.

[`Models/OrbitalRelaxation/ContinuousZonalScattering.lean`](../../LeanCondensedMatter/Models/OrbitalRelaxation/ContinuousZonalScattering.lean)
proves `sphericalAverage_zonal` for continuous polar-angle profiles,
`continuousDegreeTwoRate_eq_sphericalAverage` for continuous `W`, and
`continuousZonalCollisionAtNorth_P2` for the reference incoming north-pole
direction. At fixed angular profile, `angularRateRatio_zonal_scale` proves
that rescaling `W` by a nonzero constant preserves `γₒ`. This is independence
from the overall strength, not from the shape of the scattering kernel.
For `W(μ) = a + cμ²`, the two angular integrals give `I₁ = a + c/3` and
`I₂ = a + c/5`. With nonnegative coefficients and `a + c > 0`,
`quadraticZonal_angularRateRatio_mem_Icc` gives `3/5 ≤ γₒ ≤ 1`; pure quadratic
and constant profiles attain the respective endpoints. The algebraic ratio
uses Lean's total division; zero rates do not represent finite lifetimes.
These are genuine continuous angular **integrals**, but they do not prove an
SO(3)-equivariant collision operator, degree-two eigenfunctions for all
incoming directions, or a microscopic kinetic closure.


`QuantumTheory.DensityOperator` and finite-dimensional expectations provide
state-level foundations. `QuantumTheory.SpinHalf.spinMatrix` provides the
physical spin-1/2 normalization, while `LinearAlgebra.Matrix.Pauli` provides
dimensionless representation matrices. The existing
`Analysis.Fourier.AngularHarmonics` API concerns a two-dimensional polar
angle; it does not supply the three-dimensional sphere moments needed here.
The finite disorder and transport response APIs describe different observables
and should only be connected by a separate identification theorem. The finite
spin-1 orbital module proves matrix and conditional-rate identities, but does
not supply a Keldysh lesser Green function, a model-specific Born self-energy,
or the multipolar kinetic closure.
`Crystal.AtomicConfiguration` supplies site/species geometry;
`Crystal.Brillouin` supplies the angular-wave-vector Bloch character; use Mathlib's additive quotient for the Brillouin quotient. No Brillouin-cell geometry or completed Fourier decomposition is supplied by that phase theorem.
`Crystal.OrbitalBloch` defines `periodicBlochMatrix` in the cell convention,
proves reciprocal periodicity and Hermiticity under reverse adjoint pairing,
and gives the linear-map intertwining theorem `cellFourier_comp_orbitalHopping`
on finite-support states. For [position-embedded phases](https://arxiv.org/pdf/2106.03595#page=8),
`embeddedBlochEntry_add` proves the shift factor `exp(i G · (δ_b − δ_a))` entrywise.
The finite-support Fourier evaluation uses `exp(-i k·x)` and the hopping symbol uses `exp(+i k·R)` for a term moving a ket from cell `x` to `x - R`. An embedded matrix and its unitary covariance, completed Fourier/Plancherel theory, the local `t₂g` basis and physical `l = 2` compression remain separate tasks. The entrywise shift identity alone does not identify Berry connections or band observables.

The explicit six-direction cubic scattering benchmark in
[`Models/OrbitalRelaxation/OctahedralScattering.lean`](../../LeanCondensedMatter/Models/OrbitalRelaxation/OctahedralScattering.lean)
has proved, physically interpretable endpoints:

- `QuantumTheory.Models.OrbitalRelaxation.octahedral_momentumRate`:
  the degree-one collision rate is `I₁ = 2 W(-1) + 4 W(0)`.
- `QuantumTheory.Models.OrbitalRelaxation.octahedral_degreeTwoRate`:
  the diagonal quadrupole rate is `I₂ = 6 W(0)`;
  `QuantumTheory.Models.OrbitalRelaxation.octahedral_degreeTwoRate_eq_legendre`
  identifies it with the **six-direction finite** `W(1 - P₂(cos θ))`
  collision sum, not a continuous spherical integral.
- `QuantumTheory.Models.OrbitalRelaxation.octahedral_polarization_eq_exp`:
  `P(t) = P(0) exp[-Γₒ t]` with
  `Γₒ = orbitalRate(axis, ℏ, (6 W(0))⁻¹, c₁, c₂, r)`.
  This requires an explicitly **supplied quasistationary kinetic closure**;
  the finite collision kernel alone does not derive that closure.

The kernel samples `±e₁, ±e₂, ±e₃`, with `W(-1), W(0), W(1) ≥ 0`.
It does not establish the continuous, rotationally invariant
scattering result or the full disorder-to-kinetics approximation.

## Source checks before stating the endpoint

- The supplement defines `1/τₘ = I₁` and `1/τ* = I₂`, but prints
  `γ = τₘ/τ* = I₁/I₂` in Eq. (18), repeated in Eqs. (36) and (55). Algebra
  gives `γ = I₂/I₁`. Its rate formula uses `τ* = τₘ/γ` and is consistent with
  the verbal definition of `γ`. Use the definitions above and record any
  comparison with the printed ratio as a source discrepancy.
- Confirm the coefficient and orbital-coupling notation across the main text
  and supplement before stating the spin endpoint; their displayed
  Hamiltonians use different coefficient labels.
- The replacement of a momentum average by `k = k_F` is an additional
  low-energy approximation. It is not part of the fixed-radius theorem.

## Source

Jeonghun Sohn, Jongjun M. Lee, and Hyun-Woo Lee, “Dyakonov-Perel-like Orbital
and Spin Relaxations in Centrosymmetric Systems,” *Physical Review Letters*
**132**, 246301 (2024), [DOI: 10.1103/PhysRevLett.132.246301](https://doi.org/10.1103/PhysRevLett.132.246301),
and its supplemental material, Sec. I.

Aurélien Manchon, Xiaobai Ning, Chi Sun, Tetsuya Sato, Takeo Kato, and Tatiana
G. Rappoport, “Multipolar orbital relaxation of the t2g states,”
[arXiv:2512.06355v1](https://arxiv.org/abs/2512.06355) (2025), especially
Eqs. (1)–(11) and (20)–(28). Its comparison with the 2024 simulations is
model- and regime-dependent; no theorem here identifies the two disorder
parameters or claims their predictions are globally equivalent.
