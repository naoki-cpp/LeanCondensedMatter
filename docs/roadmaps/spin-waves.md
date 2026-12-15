# Spin waves roadmap

This roadmap develops localized-spin magnetism through an exact finite-system benchmark,
then separates quantum spin-wave approximations from macroscopic magnetization dynamics.
The design boundary is [ADR 0022](../adr/0022-spin-wave-model-boundaries.md); terminology is
defined in the [magnetism glossary](../glossary/magnetism/CONTEXT.md).

## Source and status

The organizing reference is D. D. Stancil and A. Prabhakar, *Spin Waves: Theory and
Applications* (Springer, 2009), DOI [10.1007/978-0-387-77865-5](https://doi.org/10.1007/978-0-387-77865-5).
Page numbers below refer to printed pages. The book motivates models and derivations;
it does not replace explicit hypotheses or a Lean proof of an approximation estimate.

SW1 and SW2 are `proved`: the finite spin representation and exact one-magnon restriction are
implemented in [SpinHalf/Finite](../../LeanCondensedMatter/QuantumTheory/SpinHalf/Finite.lean)
and [Models/Heisenberg](../../LeanCondensedMatter/Models/Heisenberg.lean). The spectrum and
long-wavelength dispersion are proved in
[SpinWaveSpectrum](../../LeanCondensedMatter/Models/Heisenberg/SpinWaveSpectrum.lean).
The exact local and finite many-site Holstein-Primakoff algebraic representations in
SW3 are also `proved`. The quadratic ring's operator construction and polynomial
decomposition, finite Fourier diagonalization, and Fourier CCR are implemented.
SW4 onward and exact-to-quadratic error estimates remain targets.
Infinite-volume order, antiferromagnetic Bogoliubov diagonalization, and thin-film
boundary modes are later work.

## Existing infrastructure

| Reusable source | Contribution and boundary |
| --- | --- |
| [LocalizedSpin](../../LeanCondensedMatter/QuantumTheory/LocalizedSpin.lean), [SpinHalf](../../LeanCondensedMatter/QuantumTheory/SpinHalf.lean), and [Pauli algebra](../../LeanCondensedMatter/Math/LinearAlgebra/Matrix/Pauli.lean) | The canonical finite-spin configuration space and Hilbert space, with spin-1/2 matrices and Hermitian real spin components. [SpinHalf/Finite](../../LeanCondensedMatter/QuantumTheory/SpinHalf/Finite.lean) uses the general space at 2s=1 for site action, exchange, and the isometric one-magnon embedding. |
| [Bosonic creation/annihilation](../../LeanCondensedMatter/SecondQuantization/Bosonic/Algebra/CreationAnnihilation.lean), [CCR](../../LeanCondensedMatter/SecondQuantization/Bosonic/Algebra/CCR.lean), and [number operator](../../LeanCondensedMatter/SecondQuantization/Bosonic/Algebra/NumberOperator.lean) | Algebraic oscillator actions; the [HP bridge](../../LeanCondensedMatter/Models/HolsteinPrimakoff/MultiSite.lean) identifies finite-spin states with the capped sector and transports its spin action. Unrestricted Fock space is not identified with spin space. |
| [Completed free Gibbs theory](../../LeanCondensedMatter/SecondQuantization/Bosonic/Thermal/Completed/FreeGibbs.lean) | Finite-mode trace-class Gibbs construction for strictly positive mode energies; a zero-energy mode needs separate treatment. |
| [Shared field interaction](../../LeanCondensedMatter/SecondQuantization/Common/Algebra/FieldLabel.lean) | Existing ordered four-field vertices; a magnon coefficient and its derivation remain model-specific. |
| [Retarded susceptibility](../../LeanCondensedMatter/QuantumTheory/LinearResponse/Response/RetardedSusceptibility.lean) | Bounded quantum commutator response; microscopic magnetic observables and a comparison with macroscopic susceptibility remain to be constructed. |
| [Crystal lattice](../../LeanCondensedMatter/Crystal/Lattice.lean) and [Brillouin quotient](../../LeanCondensedMatter/Crystal/Brillouin.lean) | Reciprocal-space conventions for later periodic models; the finite-ring Fourier basis uses Mathlib cyclic characters and orthonormal-basis construction. |

The finite-spin representation uses Mathlib's `EuclideanSpace`, coordinate permutations
through `LinearIsometryEquiv.piLpCongrLeft`, `LinearMap.isometryOfInner`, and the existing
symmetric/positive operator APIs. The representation therefore uses canonical finite
function Hilbert spaces rather than introducing a custom inner product or tensor API.
[FiniteCyclic](../../LeanCondensedMatter/Math/Analysis/Fourier/FiniteCyclic.lean) uses
primitivity of `ZMod.stdAddChar` to index distinct orthogonal characters and
`basisOfOrthonormalOfCardEqFinrank` for completeness. The eigenvalue is
`w |χ(q) − 1|²`, so strict positivity for `w > 0` and `q ≠ 0` follows from
injectivity of the standard character. No spin representation enters the proof.
The small-wavevector limit uses Mathlib's continuous `Real.sinc` and the double-angle
identity. No custom Fourier transform, inner product, or differentiation theory is needed.

## Implementation order and acceptance criteria

### SW1: Exact spin-1/2 ferromagnetic ring (`proved`)

Source: Section 2.5, pp. 46-50, especially (2.71)-(2.92).

Start with a finite periodic ring of N >= 3 sites, uniform J > 0, nearest-neighbor
exchange, and zero external field. Use the full space of complex amplitudes on spin
configurations, with its canonical inner product. A one-spin-flip space is derived as
a subspace, rather than postulated as the original spin system.

Use the book's bond-once convention:

\[
H=-\frac{2J}{\hbar^2}\sum_j \mathbf S_j\cdot\mathbf S_{j+1},\qquad
E_0=-JN/2,\qquad H-E_0I=J\sum_j(I-P_{j,j+1}).
\]

Here \(P\) exchanges the two site labels in a spin configuration.
`hamiltonian_eq_spinSum` identifies the spin-product and permutation forms for
\(\hbar \ne 0\); `hamiltonian_isSelfAdjoint` gives self-adjointness.
The isometric embedding \(U\) of site amplitudes into the full spin space satisfies

\[
(H-E_0I)U=U L_J,\qquad
(L_J\psi)_j=J(2\psi_j-\psi_{j-1}-\psi_{j+1}).
\]

`Models.Heisenberg.excitationHamiltonian_comp_oneMagnonEmbedding` proves the
intertwining for \(N \ge 3\). The energy shift in
`hamiltonian_eq_excitation_add_polarizedEnergy` is the eigenvalue of the fully
polarized state for either sign of \(J\) (`hamiltonian_polarized`).
For \(J \ge 0\), `excitationHamiltonian_isPositive` makes this a ground-state
energy without implying uniqueness.

[Karbach and Müller, Eq. (1), text before (3), and Eq. (7)](https://arxiv.org/pdf/cond-mat/9809162)
use exchange coefficient \(2J\) in our notation, giving the same reference
energy and one-spin-flip equation. For \(J < 0\) in our convention, the polarized
state instead has the highest energy
([Karbach, Hu and Müller, p. 1 after Eq. (1)](https://arxiv.org/pdf/cond-mat/9809163)).

### SW2: Finite Fourier spectrum and long-wavelength behavior (`proved`)

Dependency: SW1. Source: (2.90)-(2.94), pp. 48-49.

`ZMod.fourierBasis` is a complete normalized Fourier basis; the shared weighted cyclic
Laplacian and its spectrum are owned by
[CyclicLaplacian](../../LeanCondensedMatter/Math/Analysis/Fourier/FiniteCyclic.lean).
`ZMod.cyclicLaplacian_fourierBasis` proves its eigenvalue equation for LJ, with

\[
E_q=2J(1-\cos(2\pi q/N)).
\]

`wavevector` gives the representative 2 pi q.val/(N a) for positive lattice spacing a.
`dispersion_wavevector` identifies its energy with the finite-mode eigenvalue.
`excitationHamiltonian_fourierMode` transports the equation to the full spin space
for N >= 3. `ZMod.cyclicLaplacianEigenvalue_zero` gives zero shifted energy for q=0;
`ZMod.cyclicLaplacianEigenvalue_pos` proves strict positivity for J > 0 and q != 0 modulo N.

For physical spacing \(a>0\), the dispersion is \(E(k)=2J(1-\cos(ka))\).
In [Karbach and Müller, Eqs. (1), (4)–(5)](https://arxiv.org/pdf/cond-mat/9809162#page=2)
the exchange coefficient is \(2J\) in our notation and the wave number is \(ka\).
`dispersion_eq_sinc_sq` factors this expression as
\(Ja^2 k^2 \operatorname{sinc}^2(ak/2)\), including the zero mode.
By continuity of the unnormalized sinc, `tendsto_dispersion_div_sq` gives
\(E(k)/k^2 \to Ja^2\) through nonzero \(k\) for any real parameter \(a\).
This limit of an expression does not establish a thermodynamic-limit theorem for states.
Angular frequency is E/hbar with hbar > 0; group velocity and effective mass are optional
consequences after the spectrum is established.

### SW3: Holstein-Primakoff representation and quadratic magnons (exact algebraic representation `proved`)

Source: Section 2.7.1, pp. 55-60, especially (2.146)-(2.166).

[Models/HolsteinPrimakoff](../../LeanCondensedMatter/Models/HolsteinPrimakoff.lean)
implements the exact local representation on the existing algebraic bosonic Fock
space. `physicalSubspace twiceSpin i` is the supported submodule of occupation states with
n_i <= twiceSpin; other modes are spectators. `spinPlus`, `spinMinus`, and `spinZ`
preserve the occupation cap at every site; the simultaneous sector is their intersection.
Their basis actions and endpoint annihilation are proved,
as are [S+, S-] = 2 hbar Sz and [Sz, S±] = ± hbar S±. The first commutator is
restricted to the physical sector. These are algebraic-domain statements, not
Hilbert-space completion or truncated canonical bosonic commutators.

The square-root factor uses `Finsupp.diagonalOperator` and bosonic creation and
annihilation. The ordered factors implement the exact Holstein–Primakoff
relations, not a low-occupation expansion.

[HP/MultiSite](../../LeanCondensedMatter/Models/HolsteinPrimakoff/MultiSite.lean)
defines `simultaneousSubspace` with every site's occupation at most 2s, and proves
that it equals the intersection of the local physical sectors. Preservation of this
intersection follows from local cap preservation, without a second basis calculation.
For finitely many
sites, `spinStateEquiv` identifies the full `LocalizedSpin.State` with this sector,
preserving configuration basis vectors. The common spin length is represented by
the natural parameter `twiceSpin`; site-dependent spin lengths are not part of this interface.

`spinAlgebra` is the unital complex algebra generated by S+, S-, and Sz at one site.
It preserves the simultaneous sector. `spinRepresentation` is its algebra action on
the full finite-spin state space; `spinRepresentation_intertwines` proves agreement
with the original bosonic operator. `commute_of_mem_spinAlgebra` and
`commute_spinRepresentation_of_ne` prove commutation of distinct sites' local
algebras on both domains, including their linear combinations and products.
The state correspondence is complex-linear; no completed Fock-space isometry or
adjoint-compatibility theorem is claimed.

[SubalgebraRestriction](../../LeanCondensedMatter/Math/Algebra/SubalgebraRestriction.lean)
restricts endomorphism subalgebras preserving the physical sector. Configuration
and occupation coordinates use canonical equivalences, not a separate oscillator representation.

Keep this exact representation separate from the quadratic Hamiltonian obtained by
expanding about the polarized state and retaining terms through degree two.
[QuadraticMagnon](../../LeanCondensedMatter/Models/Heisenberg/QuadraticMagnon.lean)
defines the zero-field ring model on unrestricted algebraic bosonic Fock space.
With each bond counted once, its excitation bond is
J(2s)(n_i + n_j - a_i† a_j - a_j† a_i), and its reference energy is -2JN s².
[TransverseReplacement](../../LeanCondensedMatter/Models/Heisenberg/QuadraticMagnon/TransverseReplacement.lean)
owns the comparison with the HP representation; the quadratic operators depend directly on
bosonic algebra. Its `transverseReplacedBond_eq` and `sum_transverseReplacedBond` separate the quadratic
terms from the longitudinal remainder -2J sum n_i n_(i+1), after replacing the
transverse square-root factors by sqrt(2s). These identities do not estimate the
error of that replacement. On the embedded one-boson sector,
`exchangeBond_oneParticleEmbedding` proves that the exact HP exchange bond on
distinct sites equals the polarized bond energy plus the quadratic excitation.
Both transverse square roots act on the vacuum and the longitudinal product
vanishes. This gives the one-boson case of [Liu–Xiong–Wang, Eqs. (1) and (6)](https://arxiv.org/html/2509.26607v1#S3)
for isotropic exchange Jz = J⊥ = 2J and no field or single-ion anisotropy.
The physical interpretation requires 2s ≥ 1, and this is not an estimate for
states with two or more bosons. The vacuum eigenvalue equals the reference energy.
The physical ring requires N >= 3, although the algebraic formulas make sense for
any nonzero N. The directed-neighbor sum of Section 2.7 must be converted to this
bond-once convention before transferring its coefficients.

[QuadraticMagnonFourier](../../LeanCondensedMatter/Models/Heisenberg/QuadraticMagnonFourier.lean)
identifies the site excitation Hamiltonian with the algebraic second quantization
of `ZMod.cyclicLaplacian (J * twiceSpin)`. Its complete Fourier diagonalization is
`excitationHamiltonian_eq_sum_fourier`: the excitation operator equals the sum of
Fourier-mode number operators with energies
2J(2s)(1 - cos(2πq/N)). This is an operator identity on unrestricted algebraic Fock
space, including every finite-occupation sector, not an exact spin-Hamiltonian identity.

[FiniteModes](../../LeanCondensedMatter/SecondQuantization/Bosonic/Algebra/FiniteModes.lean)
defines creation linear in a finite one-particle vector and annihilation conjugate-linear
in that vector. Their mixed commutator is the one-particle inner product times identity;
the same-type commutators vanish. Thus the normalized Fourier fields preserve CCR.
Creation and additive second quantization (`Bosonic.dGamma`) are bundled complex-linear maps;
annihilation remains conjugate-linear in its one-particle vector.
The distinction from the tensor-power lift Γ is visible on the identity:
`dGamma_one_basisState` gives the total particle count, not the identity action
([Dereziński, §§5.2 and 5.5](https://arxiv.org/abs/math-ph/0511030)).
The canonical rank-one computation lifts the one-particle operator |v><w| to creation
in v composed with annihilation in w. Its complete-orthonormal-basis expansion is shared by the
one-boson restriction and the cyclic ring identification; those consumers do not
unfold the defining double matrix sum. The construction reuses the canonical rank-one operator and Fourier eigenbasis;
no separate matrix-unit representation or completed Fock-space unitary is needed.
[OneParticle](../../LeanCondensedMatter/SecondQuantization/Bosonic/Algebra/OneParticle.lean)
defines the injective linear map from finite one-particle amplitudes to algebraic Fock
vectors supported on configurations with total particle number one. It agrees with
creation of the amplitude from the vacuum. The theorem
`dGamma_comp_oneParticleEmbedding` proves dΓ(T) U = U T for every finite
one-particle endomorphism T. The Mathlib survey reuses the canonical Euclidean basis,
linear-map extensionality, and `Finsupp.supported`; the oscillator action uses existing CCR.
`excitationHamiltonian_comp_oneParticleEmbedding` specializes this identity to the
quadratic ring, and `excitationHamiltonian_oneParticle_fourierBasis` gives its actual
one-boson Fourier eigenstates. At 2s=1 this amplitude operator is the same cyclic
Laplacian as the exact spin-1/2 one-magnon restriction. This identifies the two
restrictions through their common amplitudes, not their full many-body Hamiltonians.
No completed Fock-space isometry or surjectivity onto a completed sector is claimed.

An error estimate between exact and quadratic dynamics is a separate target with
specified states, occupation control, time interval, and norm or observable error.
Low mean occupation alone is not a substitute for such a theorem.

### SW4: Free-magnon equilibrium and interactions

Dependency: SW3 for the microscopic branch. Reuse the completed free-boson
Gibbs results (R040) when their hypotheses hold; an interacting bosonic Gibbs
construction (R043) is needed only for the interacting equilibrium extension,
not for the gapped quadratic benchmark. Source: Section 2.7.2, pp. 60-63, for
the interaction expansion.

First use a strictly positive Zeeman gap, positive inverse temperature, and finitely
many modes to connect the diagonal quadratic model to existing free-boson Gibbs
theory. Derive the magnetization reduction from occupation expectations, with the
magnetic-moment sign and volume normalization stated explicitly.

Treat the zero-field zero mode separately: unrestricted bosonic occupation at zero
energy makes the one-mode partition series divergent, although a finite spin system
has a finite partition function. Any zero-mode constraint or gap-removal limit changes
the hypotheses and must be named. Bloch's low-temperature law and thermodynamic limits
require further dimension-dependent analysis.

For interactions, distinguish the longitudinal remainder of the transverse-replaced
bond from the full leading large-spin correction. With distinct sites, spin length
s > 0, dimensionless spins and the bond-once exchange -2J S_i · S_j, expanding
sqrt(2s - n) to its first occupation-dependent term gives the formal O(s^0)
quartic bond

\[
H_{4,ij}=-2J n_i n_j+
\frac{J}{2}\left[
 a_i^\dagger(n_i+n_j)a_j+a_j^\dagger(n_i+n_j)a_i
\right].
\]

This is the convention-adjusted isotropic, zero-field exchange part of Eq. (8)
of K. Liu, F. Xiong and F. Wang, *Projected Holstein-Primakoff boson
representation of quantum spins for spin wave theory*,
[arXiv:2509.26607v1, Sec. III](https://arxiv.org/html/2509.26607v1#S3)
(set J_z = J_perp = 2J and D_z = 0). The existing
`transverseReplacedBond_eq` proves only the longitudinal term in this formula,
not the full large-spin expansion. The transverse term and its ordered
operator derivation remain targets, not proved equalities for the exact HP model.

Derive both terms in the existing vertex convention and prove momentum
conservation modulo reciprocal lattice vectors after Fourier transformation.
Keep a formal leading large-spin interaction separate from an exact finite-spin
two-magnon restriction: the latter must preserve the occupation cap and agree
with the original spin action. In particular, at s = 1/2 a doubly occupied site
is outside the physical sector. The projected HP treatment in the same reference,
Eqs. (2) and (9), illustrates why this distinction matters; no projected
normal-ordered expansion or exact two-magnon theorem is currently claimed.
A quartic formula alone establishes neither stability nor convergence of a
Gibbs/Dyson expansion.

### SW5: Macroscopic magnetization and Polder susceptibility

Independent entry point; SW3 is not a prerequisite. Source: Sections 3.7-3.8,
pp. 91-101, especially (3.104), (3.109)-(3.116), and (3.127)-(3.129).

Take the Landau-Lifshitz or Gilbert equation as an explicit macroscopic model. Prove
conservation of magnetization magnitude for differentiable solutions. For a specified
time-independent energy and effective-field convention, prove dissipation with the
correct gyromagnetic and damping signs. Existence of solutions is a separate obligation.

Linearize around a saturated uniform equilibrium and derive the Polder tensor by
solving the transverse system. State the time convention, field units, and nonzero
denominator. Derive the Gilbert modification from the linearized equation rather than
silently assigning a complex frequency. An exact LL/Gilbert conversion must account
for parameter rescaling; equality with unchanged coefficients is not assumed.

Matching this response to microscopic Kubo susceptibility requires a separate model
comparison theorem with matching source coupling, observables, and approximations.

### SW6: Dipolar-exchange waves and finite samples

Dependency: SW5. Source: Sections 5.1-5.2, pp. 139-143.

Under explicit magnetostatic and homogeneous-medium assumptions, derive Walker's
equation and the plane-wave dispersion (5.18), including exchange. State the propagation
angle and stable-equilibrium conditions before selecting a positive square root.

Thin-film surface and volume modes need their own geometry, boundary conditions, and
mode-existence argument. Leave electromagnetic retardation, optical coupling, nonlinear
solitons, spin-torque devices, and material calibration to subsequent model-specific work.
