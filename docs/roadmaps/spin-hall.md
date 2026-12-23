# Spin Hall response roadmap

A finite spin response to an electric source does not establish inverse
response to a spin force, edge accumulation or a device spin Hall angle.
See [transport](transport.md#open-targets) for bulk limits.

## Momentum-space Rashba response

**One momentum.** [`conventionalSpinCurrentMatrix_eq`](../../LeanCondensedMatter/Models/RashbaExchange/SpinCurrent.lean)
uses physical momentum and `S(n) = ℏ_spin (n·σ)/2` for a real spin component
vector `n`. With Rashba velocity `α` the conventional current is

```text
{v_i, S(n)}/2 = (p_i/m_eff) S(n) + (ℏ_spin/2) α (ẑ × n)_i I.
```

The scalar term need not vanish for in-plane spin. It drops out of the
retarded commutator for **every** polarization
(`rashbaSpinChargePointChannel_retardedKernel_eq`). Thus `p_i = 0` gives a
zero kernel for any normalized expectation at positive `ℏ`. This fixed-observable
channel has zero explicit contact. Compare [Rashba, Eqs. (1), (3), (6)](https://arxiv.org/abs/cond-mat/0311110)
for the Pauli-matrix convention.

**Finite grid.** [`finiteRashbaMomentumSpinChargeChannel`](../../LeanCondensedMatter/Models/RashbaExchange/FiniteMomentumSpinResponse.lean)
lifts Hermitian momentum blocks and a [bare current pair](https://arxiv.org/abs/cond-mat/0512210)
(Grimaldi et al., Eqs. (5)–(6); here `q v_j`, `q ∈ ℝ`) to fermionic Fock space.
The observable variation is supplied, not derived from Peierls phases.
The grid does not prescribe a chemical potential. For one occupied spectral orbital,
[`finiteRashbaMomentum_singleOccupied_response`](../../LeanCondensedMatter/Models/RashbaExchange/MomentumGridLehmann.lean)
constructs a stationary one-electron Fock state and evaluates the mixed response at positive
switching rate by the one-body Lehmann table plus the contact expectation. The [exact matrix benchmark](../../scripts/rashba_momentum_spin_benchmark.py) takes
`p=(0,0),(0,1)`, unit mass, Rashba velocity, signed charge, volume and both ℏ scales,
zero exchange, and one electron in the lowest orbital. For y flow of z spin driven by
the x charge vertex, at `ω=η=1` and zero contact it gives `(3−i)/10` before
field normalization and `−(2+i)/10` afterwards. The [Lean certificate](../../LeanCondensedMatter/Models/RashbaExchange/TwoMomentumBenchmark.lean)
specializes [the collinear-grid response](../../LeanCondensedMatter/Models/RashbaExchange/CollinearGrid.lean):
on any finite grid of `(0,p)` at zero exchange, both vertices and the Hamiltonian
use the same spin-x frame. For populations `f₋, f₊` in fixed spin-x order, each
momentum contributes two terms with denominators `z ∓ 2αp` and the same numerator
`i(f₋−f₊)(p/m)ℏ_spin qα/2`. The labels do not swap at negative momenta. If the splitting or population difference vanishes, the block contributes zero, not a pole.
This is a signed-vertex, contact-free susceptibility; physical retarded evaluation
takes positive imaginary energy and positive mass.
At zero driving frequency and positive switching rate, the same two ordered poles
cancel the electric-field factor exactly. The finite complex conductivity then
has a right limit as the switching rate tends to zero: each nondegenerate block
contributes its signed occupation-weighted numerator divided by the squared
splitting, and every exactly degenerate block contributes zero. The two-momentum
certificate gives `−1/(4+η²)` and limit `−1/4` at the same unit scales.
This fixed finite model does not interchange a thermodynamic, disorder, or
continuum limit with removal of switching.
[The full-Fock benchmark](../../LeanCondensedMatter/Models/RashbaExchange/BenchmarkFock.lean)
embeds the occupied lower spin-x state of the positive-momentum sample into Fock space.
Its full mixed response equals the four-orbital table for every positive switching
rate, even with the degeneracy at zero momentum. The exact 16-state CAR benchmark
independently checks the resolvent order, the unit-rate result and three static rates. The identity within
one momentum block lifts to the total occupation of its two spin modes,
not a scalar on Fock space. To drop that term from the retarded kernel,
show that this occupation commutes with both the free Hamiltonian and the
block-diagonal source.

**Uniform spin torque.** For a parabolic band with zero exchange splitting
and linear Rashba coupling, [`hasDerivAt_inPlaneSpin`](../../LeanCondensedMatter/Models/RashbaExchange/SpinTorque.lean)
gives the full-Fock identity for either in-plane direction `i`:

```text
d⟨S_i⟩/dt = −(2 m_eff α/ℏ) ⟨J_i^z⟩,    J_i^z = dΓ({v_i,S_z}/2).
```

Here the left side uses total spin. The mass must be nonzero, and additional
Hamiltonian terms must commute with this spin component. For a spin-independent potential
`V ⊗ I`, even one mixing momenta anisotropically, `conventionalSpinCurrent_eq_zero_of_stationarySpin`
proves that constant `⟨S_i⟩` forces zero conventional current when `α ≠ 0`.
This finite version of [Chalaev–Loss, Eqs. (42)–(45)](https://arxiv.org/pdf/cond-mat/0407342#page=5)
does not prove relaxation to stationarity, a DC limit or cancellation of a proper current.

**Finite disorder ladder.** For a finite spin-independent ensemble, the SCBA
self-energies and the RA ladder use the same map `X ↦ E[V X V]`.
[The spin Ward insertion](../../LeanCondensedMatter/Models/RashbaExchange/SpinLadder.lean)
contains both `(z_A−z_R) S_i` and `[H₀,S_i]=2 i m_eff α J_i^z`.
It applies to anisotropic momentum mixing, conditional on an SCBA solution
on each side and an invertible ladder. In an [exact two-point test](../../scripts/rashba_spin_ladder_benchmark.py)
the two signs of a pure backscattering potential have equal weight,
the rung norm is at most 1/2, and dropping either term gives a wrong
nonzero Green jump. A second two-direction sample has equal forward and
backward transfer weights and a strictly contractive rung, yet its single-energy
ordered RA bubble is −1. Neither sample is the continuously rotation-invariant
2D Fermi surface or the DC conductivity after angular and energy integration.

**Position obstruction.** At fixed momentum `Tr v_i = 2 p_i/m_eff`, whereas
a matrix commutator is traceless.
[`no_pointwise_rashba_position_of_nonzero_parabolic_velocity`](../../LeanCondensedMatter/Models/RashbaExchange/VelocityPositionObstruction.lean)
rules out `v_i = (i/ℏ)[H,X_i]` for a 2 × 2 matrix when `p_i/m_eff ≠ 0`,
not a momentum derivative or a real-space position.

## Finite real-space position and hopping commutator

[`realSpaceRashbaHopping`](../../LeanCondensedMatter/Models/RashbaExchange/RealSpaceHopping.lean)
takes finite planar sites, real onsite and exchange energies, and directed bonds.
For target minus source displacement `d`, the forward block is
`−t I + i c (d_y σ_x − d_x σ_y)`. Adding the adjoint ensures Hermiticity;
supplying both orientations adds both contributions. Self-bonds are ignored.
The open square-lattice specialization uses spacing `a`, `t = ℏ²/(2ma²)`,
`c = ℏ α_R/(2a²)` and onsite energy `4t`, where the Rashba parameter is a velocity
([Nikolić and Zârbo, Eq. (5)](https://arxiv.org/pdf/cond-mat/0603595#page=3)).
Matching a continuum dispersion requires a separate limit, even for the square lattice.

Both spin modes share the same site coordinate. Thus the velocity is
**defined** by the position commutator, not identified with a momentum
derivative. With `τ_a = δ_H S_a` and `D_i^a = dΓ({X_i,S_a}/2)`,
the [dipole derivative](../../LeanCondensedMatter/QuantumTheory/Dynamics/ConservationLaw.lean) gives

```text
δ_{dΓ(H)} D_i^a = dΓ({δ_H X_i,S_a}/2) + dΓ({X_i,τ_a}/2).
```

Form the products **before** applying the Lie homomorphism `dΓ`.
The second term is the torque dipole, not the torque or the double-commutator
localization correction. The shift `X_i ↦ X_i + a₀ I` adds `a₀ τ_a` to the
one-body current. By `map_dipoleDerivative_origin_invariant_iff`, a fixed
linear measurement is invariant under every real shift iff it annihilates
the torque. This is a global identity, not a local source-free law.

## Source, contact and finite-volume conductivity

For a uniform [coordinate-difference Peierls source](../../LeanCondensedMatter/QuantumTheory/Dynamics/Peierls.lean),
`H(A) = exp(i q A X_j/ℏ) H exp(−i q A X_j/ℏ)`. The [geometric current](../../LeanCondensedMatter/SecondQuantization/Fermionic/Lattice/GeometricCurrent.lean)
`B_j = q dΓ(δ_H X_j)` equals the bond sum. The algebraic derivative of the
lifted Hamiltonian at zero is `−B_j`, hence the proper-current variation
is `(i/ℏ)[−B_j,D_i^a]`. This does not assert a norm derivative of the
perturbed expectation for the full nonlinear Peierls family or address
nontrivial periodic holonomy.

For a stationary expectation, bounded free dynamics and unit-source contact,
let `z = iω − η` and `K(t) = χᴿ_{D,B}(t,0)`. The lower endpoint cancels;
the [finite-time response](../../LeanCondensedMatter/QuantumTheory/LinearResponse/Frequency/FiniteTime.lean)
at `T ≥ 0` retains the upper endpoint:

```text
R_J(T) = exp(z T) K(T) − z ∫₀ᵀ exp(z t) K(t) dt.
```

At fixed `η > 0` the [long-time response](../../LeanCondensedMatter/QuantumTheory/LinearResponse/Frequency/InfiniteTime.lean)
is `−z χᴿ_{D,B}(ω,η)`. For `V > 0`, [`displacementConductivity_eq`](../../LeanCondensedMatter/Transport/FiniteConductivityTable/Eigenbasis.lean)
gives `σ = R_J/(V z) = −χᴿ_{D,B}(ω,η)/V`. In the same file,
`properCurrentConductivity_eq_transport_add_sourceMoment` splits the normalized
response with **both** source variations. The [retarded split](../../LeanCondensedMatter/QuantumTheory/LinearResponse/Response/CorrectedCurrent.lean)
alone omits them. No DC limit is taken.

## Centered open 2 × 3 benchmark

The [one-particle reduction](../../LeanCondensedMatter/SecondQuantization/Fermionic/Transport/OneParticleResponse.lean)
`displacementConductivity_oneParticleFock_eq_finiteLehmannTable` uses the
isometric degree-one embedding, a single occupied eigenvector and the same
`ℏ` under second quantization, not a full Fock eigenbasis.

[`RectangleBenchmark`](../../LeanCondensedMatter/Models/RashbaExchange/RectangleBenchmark.lean)
uses origin `(1/2,1)`, `ℏ = q = a = t = 1`, `S_z = σ_z/2`, onsite energy
`4`, exchange and Rashba bond coefficient `1/2`, `V = 6`, `ω = 7/10`, `η = 1/5`.

- `occupied_energy_min` selects **a** lowest one-electron energy, not a unique ground state.
- `conductivityYX_eq_finiteLehmannTable` identifies the Fock response with the
  one-particle sum. `conductivityYX_eq_conventional_add_torqueDipole` proves
  the contact-inclusive split for this component. Neither proves nonvanishing.

**Numerical reference.** [NumPy](../../scripts/rashba_proper_spin_benchmark.py)
checks the current and displacement formulas and the zero-Rashba case.
The last two columns omit contacts. The combined contact **expectation**
is numerically zero in the selected state, not necessarily the operator.
Swapping flow and field axes in this table is not the inverse spin Hall
experiment: the electric source is still coupled to charge.

| Component | Proper spin conductivity | Conventional retarded contribution | Torque-dipole retarded contribution |
| --- | --- | --- | --- |
| yx, z spin | 0.005769607 − 0.006146039 i | 0.006481242 − 0.006775255 i | −0.000711635 + 0.000629216 i |
| xy, z spin | −0.009324397 + 0.010512987 i | −0.009317101 + 0.010542384 i | −0.000007297 − 0.000029397 i |

**Independent matrix certificate.** [The SymPy script](../../scripts/rashba_proper_spin_certificate.py)
uses the explicit 12 × 12 Gaussian-rational matrix. Write `M = 2H`,
`f(t) = det(t I − M)`, `C(t) = adj(t I − M)` and `s = 2(ω + iη)`.
For a simple eigenvalue `λ` of `M`, the common-denominator response numerator is

```text
tr(C(λ) D C(λ+s) B) f(λ−s) + tr(C(λ) B C(λ−s) D) f(λ+s).
```

Modulo 101 with `i ↦ 10`, the derivative, shifted denominator product and
numerator are each coprime to `f`. This certifies simple spectrum and nonzero
yx response for every singly occupied eigenstate of the **reference matrix**.
`twice_hopping_amplitude_eq`, `spinDisplacementY_amplitude_eq` and
`chargeSourceX_amplitude_eq` identify the benchmark entries in its site-spin
basis. Run the script with `--exact` to check the same numerator over ℚ(i):
after centering `t = 2E − 8`, it verifies a Bézout identity for each of the
three characteristic factors. Neither computation yet proves
`conductivityYX ≠ 0` in Lean: the adjugate-to-Lehmann identity and the
characteristic polynomial/numerator certificate still need formal proofs.

## Open targets

1. **Finite response.** Complete the rectangle certificate in Lean. Extend the clean collinear evaluation to general two-dimensional grids. Fix the source, contact and volume normalization before
   comparing with the [intrinsic benchmark](https://doi.org/10.1103/PhysRevLett.92.126603);
   justify the order of continuum and broadening limits.
2. **Proper and inverse currents.** Derive a local torque-divergence law under
   explicit localization, gauge and boundary assumptions. Instantiate
   [displacement reciprocity](transport.md#tensor-symmetry-and-magnetic-reciprocity)
   for a Rashba spin force and reversed exchange field, including the connection
   to the electric source. A conventional current need not obey the
   [proper-current sign rule](https://arxiv.org/pdf/cond-mat/0503505#page=2).
3. **Disorder: test the ladder against the spin equation of motion.** Specify
   a static spin-independent covariance, justify the ladder sum and reproduce
   the [isotropic short-range cancellation](https://doi.org/10.1103/PhysRevB.70.041303).
   Then use an anisotropic kernel as a consistency check: if the total
   in-plane spin is stationary, the uniform conventional current must still
   vanish. [Inoue et al., Eq. (30)](https://arxiv.org/pdf/cond-mat/0402442#page=3)
   uses angular averages, not a stationary counterexample. A nonzero response
   at finite frequency is not a DC result. For a separate disorder-range
   comparison change the Hamiltonian: in the ballistic *cubic* model,
   [Khaetskii, Eqs. (24), (25), (30)](https://arxiv.org/pdf/cond-mat/0510815#page=5)
   distinguishes short-range from very smooth scattering, while the linear
   model retains cancellation.
4. **Extrinsic response.** In a finite spin-dependent impurity model,
   distinguish an asymmetric scattering probability from a lateral shift
   per event. Compute [skew and side-jump currents](https://arxiv.org/pdf/cond-mat/0505535#page=3)
   separately without importing material coefficients.
5. **Bulk, edge and devices.** Compare [finite momentum spacing](https://arxiv.org/pdf/cond-mat/0605687#page=7)
   with the continuum at fixed broadening before taking a DC limit. Compute
   the spin density near a [reflecting boundary](https://arxiv.org/pdf/0909.3156#page=3): accumulation
   need not imply a bulk spin current. Connecting either observable to a
   [measured conversion angle](../references.md#spin-hall-conversion-and-validation-boundaries)
   in a diffusive bilayer requires a model of diffusion and interface transfer.
