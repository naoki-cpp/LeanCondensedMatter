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
isometric degree-one embedding `j`, a single occupied eigenvector, matching
`ℏ` and `H j = j h`. The Rashba hopping Hamiltonian satisfies this relation by
`boundedOneBodyOperator_apply_oneParticle`.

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

## Evidence map: scattering and boundaries

The [four primary sources](../references.md#spin-hall-scattering-and-boundaries)
support different claims. None identifies a finite conventional current,
a boundary spin density or a device conversion coefficient with the others.

| Source | Role and scope |
| --- | --- |
| [Engel–Halperin–Rashba, Eqs. (8), (10)](https://arxiv.org/pdf/cond-mat/0505535v1#page=3) | **Finite Lean mechanism target (R5).** Asymmetric scattering weights and coordinate shifts are distinct. The paper evaluates both currents for charged scatterers in bulk n-GaAs; its side-jump formula includes both velocity and coordinate corrections. |
| [Khaetskii, Eqs. (24), (25), (30)](https://arxiv.org/pdf/cond-mat/0510815v2#page=5) | **Analytic boundary (R3).** Short-range and very smooth disorder give different ballistic cubic-model results. The linear-model cancellation is a separate case; changing the potential range is not by itself a counterexample to the stationary linear torque identity. |
| [Liu–Lei, Sec. III.B](https://arxiv.org/pdf/cond-mat/0605687v1#page=6) | **Analytic boundary (R7).** In diffusive, quasiclassical SCBA the discrete square momentum sum may give nonzero total response where the corresponding infinite-system integral cancels. The finite-size calculation models collisional broadening and does not compute spin density at a reflecting edge. |
| [Sonin, Eqs. (15)–(18)](https://arxiv.org/pdf/0909.3156v1#page=3) | **Validation reference only (R7).** In the hard-wall collisional Rashba model, an incident/reflected-wave interference calculation yields edge spin accumulation without a bulk out-of-plane spin current. Compare a local spin density or its boundary integral, not a bulk current or a voltage. |

R5's [finite impurity model](../../LeanCondensedMatter/Models/Parabolic2DEG/SpinOrbitImpurity.lean)
now separates `skewWeight`, the forward-minus-reverse difference of squared
first-plus-second-Born amplitudes, and `sideJump`, the first-Born phase-gradient
displacement and its weighted sum over two exit channels for nonzero impurity
strength in a fixed spin frame. These are finite
scattering quantities, not the transport coefficients of a driven many-impurity
medium. In particular, the weighted two-exit sum is not the complete
side-jump conductivity of Engel–Halperin–Rashba.

## Open targets

1. **Finite response.** The [2D clean evaluation](../../LeanCondensedMatter/Models/RashbaExchange/HelicityGrid.lean)
   covers nondegenerate momenta at zero exchange. The [clean two-sheet
   integral](../../LeanCondensedMatter/Models/RashbaExchange/CleanSpinHall.lean)
   gives the [intrinsic benchmark](https://doi.org/10.1103/PhysRevLett.92.126603)
   e/(8π) for q = −e with the zero-temperature Fermi annulus specified.
   The paired poles give a radial factor bounded by one, so taking the dc
   limit before or after momentum integration agrees. This does not treat
   disorder or the grid-to-continuum limit. Complete the separate
   open-rectangle nonvanishing certificate in Lean.
2. **Proper and inverse currents.** The
   [finite displacement-force theorem](../../LeanCondensedMatter/Models/RashbaExchange/ForceReciprocity.lean)
   treats direct and inverse forces at reversed exchange with induced
   contacts. Connecting that force source to the electric source or deriving
   a local torque-divergence law still requires explicit localization,
   gauge and boundary assumptions.
3. **Disorder.** The [two-sheet Fermi-shell calculation](../../LeanCondensedMatter/Models/RashbaExchange/IsotropicFermiShell.lean)
   gives the short-range isotropic ladder cancellation in the intraband
   on-shell approximation. Controlling the error of that approximation is
   distinct from the finite Ward identity or the stationary torque condition
   for anisotropic scalar scattering. A nonzero finite-frequency response is
   not a DC result.
4. **Bulk, edge and devices.** Compare momentum sums and integrals at fixed
   broadening before removing the regulator. The
   [one-particle two-row strip](../../LeanCondensedMatter/Models/RashbaExchange/EdgeSpinDensity.lean)
   has opposite row-resolved z-spin densities for a selected Bloch state,
   and the opposite-momentum state reverses both signs. Equal occupations
   cancel the density on each edge. This occupation benchmark does not
   compute a field-induced imbalance, a bulk spin current, or Sonin's
   collisional hard-wall profile. A
   [measured conversion angle](../references.md#spin-hall-conversion-and-validation-boundaries)
   in a diffusive bilayer further requires diffusion and interface transfer.
