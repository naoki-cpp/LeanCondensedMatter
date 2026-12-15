# Spin waves roadmap

The exact spin-1/2 ring result is a **one-magnon spectrum**, not a diagonalization
of the full spin Hamiltonian. The quadratic boson model has its own operator
diagonalization. Neither proves an error estimate between the two models.
See [ADR 0022](../adr/0022-spin-wave-model-boundaries.md) and the
[magnetism glossary](../glossary/magnetism/CONTEXT.md).

## Source and status

Section, equation and printed page references are to Stancil and Prabhakar,
[*Spin Waves: Theory and Applications*](https://doi.org/10.1007/978-0-387-77865-5)
(2009). SW1–SW3 give the exact finite benchmark, capped spin representation and
quadratic model. SW4–SW6 are targets; macroscopic dynamics can proceed independently.

## Existing infrastructure

- [LocalizedSpin](../../LeanCondensedMatter/QuantumTheory/LocalizedSpin.lean),
  [SpinHalf](../../LeanCondensedMatter/QuantumTheory/SpinHalf.lean) and the
  [Pauli algebra](../../LeanCondensedMatter/Math/LinearAlgebra/Matrix/Pauli.lean)
  supply the configuration space and local matrices. [SpinHalf/Finite](../../LeanCondensedMatter/QuantumTheory/SpinHalf/Finite.lean)
  uses `LinearIsometryEquiv.piLpCongrLeft` for site exchange and
  `isometryOfOrthonormal` to embed the orthonormal one-spin-flip family.
- [Ladder operators](../../LeanCondensedMatter/SecondQuantization/Bosonic/Algebra/CreationAnnihilation.lean),
  [CCR](../../LeanCondensedMatter/SecondQuantization/Bosonic/Algebra/CCR.lean) and
  [number operators](../../LeanCondensedMatter/SecondQuantization/Bosonic/Algebra/NumberOperator.lean)
  act on algebraic Fock space. [`Common.fieldInteractionOn`](../../LeanCondensedMatter/SecondQuantization/Common/Algebra/FieldLabel.lean)
  supports finite label sets with label-dependent widths; the ordered quartic vertex
  is a specialization, not a derivation of a magnon interaction.
- [Crystal lattice](../../LeanCondensedMatter/Crystal/Lattice.lean) and
  [Brillouin quotient](../../LeanCondensedMatter/Crystal/Brillouin.lean) supply conventions for
  periodic extensions. The ring itself uses cyclic characters.

## Implementation order and acceptance criteria

### SW1: Exact spin-1/2 ferromagnetic ring (`proved`)

Section 2.5, pp. 46–50, (2.71)–(2.92). The [zero-field ring](../../LeanCondensedMatter/Models/Heisenberg.lean)
counts each nearest-neighbor bond once. For \(N\ge3\), real \(J\) and \(\hbar\ne0\),
`hamiltonian_eq_spinSum` relates the spin product to site exchange \(P\):

\[
H=-\frac{2J}{\hbar^2}\sum_j\mathbf S_j\cdot\mathbf S_{j+1},\qquad
E_0=-JN/2,\qquad H-E_0 I=J\sum_j(I-P_{j,j+1}).
\]

`hamiltonian_isSelfAdjoint`, `hamiltonian_eq_excitation_add_polarizedEnergy` and
`hamiltonian_polarized` hold for either sign of \(J\). For \(J\ge0\),
`excitationHamiltonian_isPositive` gives a ground-state energy, not uniqueness.
For the isometric one-spin-flip embedding \(U\),
`Models.Heisenberg.excitationHamiltonian_comp_oneMagnonEmbedding` proves

\[
(H-E_0I)U=U L_J,\qquad (L_J\psi)_j=J(2\psi_j-\psi_{j-1}-\psi_{j+1}).
\]

[Karbach and Müller, (1), (3)–(5), (7)](https://arxiv.org/pdf/cond-mat/9809162)
use exchange coefficient \(2J\) in our notation. For \(J<0\) the polarized state
is at the top of the spectrum ([Karbach, Hu and Müller, p. 1](https://arxiv.org/pdf/cond-mat/9809163)).

### SW2: Finite Fourier spectrum and long-wavelength behavior (`proved`)

Section 2.5, pp. 48–49, (2.90)–(2.94).
[`ZMod.fourierBasis`](../../LeanCondensedMatter/Math/Analysis/Fourier/FiniteCyclic.lean)
uses primitivity of `ZMod.stdAddChar` and `basisOfOrthonormalOfCardEqFinrank`
for a complete basis of **site amplitudes**. `ZMod.cyclicLaplacian_fourierBasis`
diagonalizes \(L_J\); [`excitationHamiltonian_fourierMode`](../../LeanCondensedMatter/Models/Heisenberg/SpinWaveSpectrum.lean)
embeds these modes as exact spin eigenstates for \(N\ge3\). Their shifted energies are

\[
E_q=2J(1-\cos(2\pi q/N)).
\]

`ZMod.cyclicLaplacianEigenvalue_zero` gives zero at \(q=0\);
`ZMod.cyclicLaplacianEigenvalue_pos` gives strict positivity for \(J>0\) and
\(q\ne0\bmod N\). At physical spacing \(a>0\), `wavevector` uses the representative
\(2\pi q_{\rm val}/(Na)\); `dispersion_wavevector` needs only \(a\ne0\).
For real \(a\), `dispersion_eq_sinc_sq` factors \(E(k)=2J(1-\cos(ak))\) as
\(Ja^2 k^2\operatorname{sinc}^2(ak/2)\), including zero. Continuity of `Real.sinc`
gives `tendsto_dispersion_div_sq`: \(E(k)/k^2\to Ja^2\) through nonzero \(k\).
This is a limit of the dispersion function, not a thermodynamic limit of states.
Group velocity and effective mass are further targets with \(\omega=E/\hbar\), \(\hbar>0\).

### SW3: Holstein-Primakoff representation and quadratic magnons (`proved`)

Section 2.7.1, pp. 55–60, (2.146)–(2.166). Use the bond-once convention of SW1,
not a directed-neighbor sum.

**Exact spin algebra.** The [Holstein–Primakoff operators](../../LeanCondensedMatter/Models/HolsteinPrimakoff.lean)
`spinPlus`, `spinMinus` and `spinZ` preserve each site's cap \(n_i\le 2s\).
The ordered ladder operators and `Finsupp.diagonalOperator` square roots give
the basis actions, including endpoint annihilation. `comm_spinPlus_spinMinus` proves
\([S^+,S^-]=2\hbar S^z\) on the local `physicalSubspace`;
\([S^z,S^\pm]=\pm\hbar S^\pm\) holds on the entire algebraic space.

[`simultaneousSubspace`](../../LeanCondensedMatter/Models/HolsteinPrimakoff/MultiSite.lean)
is the intersection of all caps. For finite sites of common `twiceSpin`,
`spinStateEquiv` identifies `LocalizedSpin.State` with this sector **linearly**.
[Subalgebra restriction](../../LeanCondensedMatter/Math/Algebra/SubalgebraRestriction.lean)
transports each local `spinAlgebra` via `spinRepresentation`.
`spinRepresentation_intertwines`, `commute_of_mem_spinAlgebra` and
`commute_spinRepresentation_of_ne` give agreement and distinct-site commutation.
This does not put canonical bosonic commutators on the capped space or identify
the spin space with unrestricted Fock space.

**Quadratic ring.** On [unrestricted algebraic Fock space](../../LeanCondensedMatter/Models/Heisenberg/QuadraticMagnon.lean)
the polarized energy is \(-2JNs^2\); the excitation bond is
\(2Js(n_i+n_j-a_i^\dagger a_j-a_j^\dagger a_i)\).
[`transverseReplacedBond_eq` and `sum_transverseReplacedBond`](../../LeanCondensedMatter/Models/Heisenberg/QuadraticMagnon/TransverseReplacement.lean)
give the quadratic Hamiltonian plus \(-2J\sum_i n_i n_{i+1}\) **after**
replacing the transverse square roots by \(\sqrt{2s}\). This remainder does not
include the transverse replacement error.

On an embedded single boson, `exchangeBond_oneParticleEmbedding` instead uses
the **exact** HP bond at distinct sites. The two square roots act on the vacuum
and \(n_i n_j\) vanishes, leaving the polarized bond energy plus the quadratic
excitation. The algebraic identity allows any natural `twiceSpin`;
a nonzero one-boson state is physical only for \(2s\ge1\).
Compare [Liu, Xiong and Wang, (1), (6)](https://arxiv.org/html/2509.26607v1#S3)
with \(J_z=J_\perp=2J\), zero field and no single-ion anisotropy.

**Fourier modes.** [`Bosonic.dGamma`](../../LeanCondensedMatter/SecondQuantization/Bosonic/Algebra/FiniteModes.lean)
is the additive lift: `dGamma_one_basisState` counts particles, unlike the
tensor-power lift Γ ([Dereziński, §§5.2, 5.5](https://arxiv.org/abs/math-ph/0511030)).
Creation is linear and annihilation conjugate-linear in the mode vector.
[`comm_fourier_annihilate_create` and `excitationHamiltonian_eq_sum_fourier`](../../LeanCondensedMatter/Models/Heisenberg/QuadraticMagnonFourier.lean)
give the Fourier CCR and diagonalize \(d\Gamma(L_{2Js})\) with mode energies
\(4Js(1-\cos(2\pi q/N))\). This operator identity holds on algebraic
Fock space for \(N\ne0\); the physical ring convention requires \(N\ge3\).

[`dGamma_comp_oneParticleEmbedding`](../../LeanCondensedMatter/SecondQuantization/Bosonic/Algebra/OneParticle.lean)
intertwines any finite one-particle endomorphism with its lift on the embedded
one-boson space. `excitationHamiltonian_comp_oneParticleEmbedding` and
`excitationHamiltonian_oneParticle_fourierBasis` recover the SW1 amplitude
operator when \(2s=1\). Beyond one boson, an approximation theorem must specify
the states, occupation control, time interval and error norm or observable.

### SW4: Free-magnon equilibrium and interactions

**Equilibrium.** For \(\mu=0\), \(\beta>0\) and nonnegative energies the
[completed free heat operator](../../LeanCondensedMatter/SecondQuantization/Bosonic/Thermal/Completed/FreeGibbs.lean)
is bounded. `completedFreeHeatOperator_isTraceClass_iff` equates trace class
with summability of the occupation weights. By [`eigenbasisGibbsSummable_freeEigenvalue_iff`](../../LeanCondensedMatter/SecondQuantization/Bosonic/Thermal/BoltzmannSummability.lean),
this means strictly positive energies and summable one-particle Boltzmann weights,
even for infinitely many modes. Only the latter condition is automatic for finite
modes. The unrestricted zero-field ring fails this criterion at \(q=0\), unlike
the finite spin model.

Use a positive Zeeman gap to connect the finite quadratic ring to free Gibbs
theory (R040), then derive magnetization reduction with explicit moment sign
and volume normalization. Removing the gap, constraining the zero mode and
deriving a dimension-dependent Bloch law are separate problems.

**Interaction.** Section 2.7.2, pp. 60–63. For distinct sites, \(s>0\) and
dimensionless spins with exchange \(-2J\,\mathbf S_i\cdot\mathbf S_j\), the
target leading \(O(s^0)\) large-spin correction is

\[
H_{4,ij}=-2J n_i n_j+
\frac{J}{2}\left[
 a_i^\dagger(n_i+n_j)a_j+a_j^\dagger(n_i+n_j)a_i
\right].
\]

This specializes [Liu, Xiong and Wang, (8)](https://arxiv.org/html/2509.26607v1#S3)
to the SW3 convention. Only the longitudinal term follows from the transverse
replacement. Derive the hopping correction from the first occupation-dependent
term of \(\sqrt{2s-n}\), express both in the ordered vertex convention and prove
momentum conservation modulo reciprocal lattice vectors.

An exact two-magnon restriction must instead respect every cap: at \(s=1/2\)
double occupancy is excluded (compare the projected construction, (2), (9)).
A formal quartic correction proves neither stability nor convergence of an
interacting Gibbs expansion (R043).

### SW5: Macroscopic magnetization and Polder susceptibility

Sections 3.7–3.8, pp. 91–101, (3.104), (3.109)–(3.116), (3.127)–(3.129).
For differentiable Landau–Lifshitz or Gilbert solutions, prove conservation of
magnetization magnitude and, for a time-independent energy, dissipation with
explicit effective-field, gyromagnetic and damping signs. Existence is separate.

Linearize about a saturated uniform equilibrium and solve for the Polder tensor,
fixing time convention, field units and nonzero denominator. Derive Gilbert
damping and the parameter rescaling in the Landau–Lifshitz conversion.
Comparison to [Kubo susceptibility](../../LeanCondensedMatter/QuantumTheory/LinearResponse/Response/RetardedSusceptibility.lean)
requires matching the source, observables and approximations.

### SW6: Dipolar-exchange waves and finite samples

Sections 5.1–5.2, pp. 139–143. From SW5, under magnetostatic and homogeneous-medium
assumptions, derive Walker's equation and the exchange-inclusive dispersion (5.18).
Specify propagation angle and stability before choosing a positive square root.
Thin-film surface and volume modes require geometry, boundary conditions and a
mode-existence proof. Infinite-volume order and antiferromagnetic Bogoliubov
diagonalization are distinct extensions.
