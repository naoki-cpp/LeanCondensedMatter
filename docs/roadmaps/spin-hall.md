# Spin Hall response roadmap

A transverse spin response to an electric source and a charge response to a
conjugate spin force are distinct from edge accumulation or a device spin Hall
angle. The finite Rashba models supply response channels, not a bulk value.
The [transport roadmap](transport.md#open-targets) owns microscopic conductivity
identification, disorder vertices, diffusion and the order of physical limits.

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
lifts the conventional current and signed source `q v_j` (`q ∈ ℝ`) to
fermionic Fock space. Hermitian momentum blocks give a self-adjoint Fock
Hamiltonian. The observable variation is **supplied**, not fixed to zero.
This is a bare vertex pair ([Grimaldi et al., Eqs. (5)–(6)](https://arxiv.org/abs/cond-mat/0512210)),
not a Peierls derivation.

**Position obstruction.** Identifying this velocity with `δ_H X_i = (i/ℏ)[H,X_i]`
requires more than a finite momentum sample. At fixed momentum,
`Tr v_i = 2 p_i/m_eff`, whereas any matrix commutator has zero trace.
[`no_pointwise_rashba_position_of_nonzero_parabolic_velocity`](../../LeanCondensedMatter/Models/RashbaExchange/VelocityPositionObstruction.lean)
rules out a pointwise 2 × 2 position matrix when `p_i/m_eff ≠ 0`, not a
derivative on momentum wavefunctions or a real-space representation.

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
the [dipole derivative](../../LeanCondensedMatter/QuantumTheory/ConservationLaw.lean) gives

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

For a uniform [coordinate-difference Peierls source](../../LeanCondensedMatter/QuantumTheory/PeierlsLattice.lean),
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
uses the isometric degree-one embedding and the same `ℏ` and second-quantized
Hamiltonian. A single occupied eigenvector gives a stationary Fock state;
`displacementConductivity_oneParticleFock_eq_finiteLehmannTable` reduces
its positive-rate response to the one-particle table without a Fock eigenbasis.

[`RectangleBenchmark`](../../LeanCondensedMatter/Models/RashbaExchange/RectangleBenchmark.lean)
uses origin `(1/2,1)`, `ℏ = q = a = t = 1`, `S_z = σ_z/2`, onsite energy
`4`, exchange and Rashba bond coefficient `1/2`, `V = 6`, `ω = 7/10`, `η = 1/5`.

- `occupied_energy_min` selects **a** lowest one-electron energy, not a unique ground state.
- `conductivityYX_eq_finiteLehmannTable` identifies the Fock response with the
  one-particle sum. `conductivityYX_eq_conventional_add_torqueDipole` proves
  the contact-inclusive split for this component. Neither proves nonvanishing.

**Numerical reference.** [The NumPy script](../../scripts/rashba_proper_spin_benchmark.py)
compares the current/contact and displacement calculations and checks the
zero-Rashba case. The two retarded columns exclude contacts; the combined
contact expectation is numerically zero for this state.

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

Modulo 101 with `i ↦ 10`, each of the derivative, shifted denominator
product and numerator is coprime to the monic `f`. This certifies simplicity
and nonzero yx response for each singly occupied eigenstate of the **reference
matrix**. Its entrywise identification with the Lean operators and the
formal adjugate and coprimality argument are open.

## Open targets

1. **Finite response.** Complete the rectangle certificate in Lean. Separately
   choose a stationary state, physical source and contact for the momentum grid.
   For the [clean intrinsic benchmark](https://doi.org/10.1103/PhysRevLett.92.126603),
   fix band occupancy and the order of broadening and continuum limits.
2. **Proper and inverse currents.** Derive a local torque-divergence law under
   explicit localization, gauge and boundary assumptions. Instantiate
   [displacement reciprocity](transport.md#tensor-symmetry-and-magnetic-reciprocity)
   for a Rashba spin force and reversed exchange field, including the connection
   to the electric source. A conventional current need not obey the
   [proper-current sign rule](https://arxiv.org/pdf/cond-mat/0503505#page=2).
3. **Disorder.** Specify covariance and ladder control for the
   [short-range cancellation and forward-scattering exception](https://doi.org/10.1103/PhysRevB.70.041303).
   Distinguish vertex dressing from a change of current and from microscopic
   side-jump and skew-scattering contributions.
4. **Bulk and devices.** Control volume and DC limits before comparing with
   edge accumulation, diffusion, interfaces or measured conversion angles.
   The [Dyakonov–Perel mechanism](../references.md#current-definitions-and-berry-geometry)
   motivates the impurity model. [CuBi skew scattering, optical accumulation,
   metallic conversion and silicon inverse response](../references.md#spin-hall-conversion-and-validation-boundaries)
   are validation cases with distinct observables.
