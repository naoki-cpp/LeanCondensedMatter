# Spin waves roadmap

The one-flip spectrum and the separate quadratic Fock diagonalization are
exact; neither bounds the many-magnon error. Macroscopic dynamics is an
independent target. See [ADR 0022](../adr/0022-spin-wave-model-boundaries.md)
and the [magnetism glossary](../glossary/magnetism/CONTEXT.md).

Unless stated otherwise, numbering follows Stancil and Prabhakar,
[*Spin Waves: Theory and Applications*](https://doi.org/10.1007/978-0-387-77865-5) (2009).

## Existing infrastructure

- [Single-spin observables](../../LeanCondensedMatter/QuantumMechanics/AngularMomentum/SpinHalf.lean)
  are obtained by differentiating the fundamental SU(2) action at zero.
  Mathlib supplies `Matrix.specialUnitaryGroup` and unitarity of the exponential
  of a skew-adjoint matrix. The [two-dimensional determinant proof](../../LeanCondensedMatter/Math/LinearAlgebra/Matrix/SpecialUnitary.lean)
  uses preservation of the alternating form for traceless generators.
  The linearity of the infinitesimal action gives real linearity of `spinMatrix`.
  Its Pauli formula follows from the derivative of the exponential.
  The map from infinitesimal rotations to `−i (n · σ) / 2` preserves Lie
  brackets. Pauli trace coordinates recover a unique real axis for each
  traceless skew-Hermitian matrix. This identifies the Lie algebras of SO(3)
  and SU(2). Finite spinor rotations still act through SU(2).
  Spin and orbital components use the same [arbitrary-axis commutator](../../LeanCondensedMatter/QuantumMechanics/AngularMomentum/LieRepresentation.lean).
  In the [configuration representation](../../LeanCondensedMatter/QuantumMechanics/AngularMomentum/SpinHalfManyBody.lean),
  `atSite i` is a complex algebra homomorphism. Mathlib's `Matrix.mulVec_mulVec`
  gives its product law with all other site labels fixed. The contraction
  `spinDot` therefore inherits the single-spin Casimir \(3\hbar^2 I/4\) at
  coincident sites (`spinDot_self`). At distinct sites `spinDot_eq_exchange`
  uses the [Pauli completeness relation](../../LeanCondensedMatter/Math/LinearAlgebra/Matrix/Pauli.lean)
  to obtain \(\hbar^2(2P_{ij}-I)/4\), where \(P_{ij}\) swaps the two labels.
  Reconstructing a matrix unit in the Pauli basis gives this relation via
  Mathlib's `Matrix.trace_single_mul` and `Matrix.trace_mul_single`.
- Site exchange uses `LinearIsometryEquiv.piLpCongrLeft`. The one-flip embedding
  uses `isometryOfOrthonormal` for the configurations with one down spin.
- [Ladders](../../LeanCondensedMatter/SecondQuantization/Bosonic/Algebra/CreationAnnihilation.lean),
  [CCR and mode number operators](../../LeanCondensedMatter/SecondQuantization/Bosonic/Algebra/CCR.lean)
  are algebraic. [`Common.ladderInteractionOn`](../../LeanCondensedMatter/SecondQuantization/Common/Algebra/LadderLabel.lean)
  can encode quartic vertices, not derive their couplings.
- For periodic extensions see [lattices](../../LeanCondensedMatter/Crystal/Lattice.lean)
  and the [Brillouin quotient](../../LeanCondensedMatter/Crystal/Brillouin.lean).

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
`excitationHamiltonian_isPositive` gives a ground-state energy.
For \(J\ne0\), `eigenspace_hamiltonian_polarizedEnergy` identifies the full
eigenspace at \(E_0\) with `symmetricSubspace`: the amplitude depends only on
the number of down spins. The bond penalties vanish separately, and Mathlib's
`Equiv.Perm.mclosure_swap_castSucc_succ` turns adjacent swaps into all permutations.
Thus `finrank_eigenspace_hamiltonian_polarizedEnergy` gives multiplicity \(N+1\)
([Pratt, (3) and Appendix](https://arxiv.org/pdf/quant-ph/0411125)).
This is the ground multiplet for \(J>0\); at \(J=0\) the entire space is degenerate.

The indexed sum and the simple ring must be distinguished at short lengths.
At two sites the sum contains the same unordered bond twice; its excitation
operator is twice the single-bond penalty. At one site the exchange is the
identity, so the excitation vanishes, but the spin-product identity does not
extend to a self-bond.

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
embeds these modes as exact spin eigenstates of the indexed exchange sum for every \(N\ge1\). Their shifted energies are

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
the basis actions, including endpoint annihilation. On the ambient Fock space the
deviation weight is \(\sqrt{\max(2s-n_i,0)}\). It agrees with the spin weight
up to the cap and vanishes above it. `comm_spinPlus_spinMinus` proves
\([S^+,S^-]=2\hbar S^z\) on the local `physicalSubspace`;
\([S^z,S^\pm]=\pm\hbar S^\pm\) holds on the entire algebraic space.

[`simultaneousSubspace`](../../LeanCondensedMatter/Models/HolsteinPrimakoff/MultiSite.lean)
is the intersection of all caps. For finite sites of common `twiceSpin`,
`spinStateEquiv` identifies the configuration-amplitude space `EuclideanSpace ℂ (Mode → Fin (twiceSpin + 1))` with this sector **linearly**.
[Subalgebra restriction](../../LeanCondensedMatter/Math/Algebra/SubalgebraRestriction.lean)
transports each local `spinAlgebra` via `spinRepresentation`.
`spinRepresentation_intertwines`, `commute_of_mem_spinAlgebra` and
`commute_spinRepresentation_of_ne` give agreement and distinct-site commutation.
This does not put canonical bosonic commutators on the capped space or identify
the spin space with unrestricted Fock space.

[`spinTensorEquiv`](../../LeanCondensedMatter/Models/HolsteinPrimakoff/Tensor.lean)
composes Mathlib's `Module.Basis.piTensorProduct` basis identification with
`spinStateEquiv`. The tensor of local coordinate vectors maps to the corresponding
occupation vector. For each element of a site's spin algebra,
`exists_spinTensor_factor` gives a one-site endomorphism whose tensor extension
by identities intertwines with the Fock action. This holds on arbitrary tensor
states, including entangled states. The equivalence is algebraic and carries no
isometry claim.

**Quadratic ring.** On [unrestricted algebraic Fock space](../../LeanCondensedMatter/Models/Heisenberg/QuadraticMagnon.lean)
the polarized energy is \(-2JNs^2\); the excitation bond is
\(2Js(n_i+n_j-a_i^\dagger a_j-a_j^\dagger a_i)\).
[`transverseReplacedBond_eq` and `sum_transverseReplacedBond`](../../LeanCondensedMatter/Models/Heisenberg/QuadraticMagnon/TransverseReplacement.lean)
give the quadratic Hamiltonian plus \(-2J\sum_i n_i n_{i+1}\) **after**
replacing the transverse square roots by \(\sqrt{2s}\). This remainder does not
include the transverse replacement error.

For finitely many sites and distinct endpoints, `exchangeBond_oneParticleEmbedding`
uses the **exact** HP bond. On one boson the square roots act on the vacuum
and \(n_i n_j\) vanishes, leaving the polarized bond energy plus the quadratic
excitation for any natural `twiceSpin`. A nonzero one-boson state is physical
only for \(2s\ge1\).
Compare [Liu, Xiong and Wang, (1), (6)](https://arxiv.org/html/2509.26607v1#S3)
with \(J_z=J_\perp=2J\), zero field and no single-ion anisotropy.

**Fourier modes.** [`Bosonic.dGamma`](../../LeanCondensedMatter/SecondQuantization/Bosonic/Algebra/FiniteModes.lean)
is the additive lift: `dGamma_one_basisState` counts particles, unlike the
tensor-power lift Γ ([Dereziński, §§5.2, 5.5](https://arxiv.org/abs/math-ph/0511030)).
Conjugate-linearity gives annihilation the opposite Fourier sign (−) to creation (+).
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

**Equilibrium.** Derive the thermal magnetization change for gapped magnons.
Check the zero-mode divergence separately from the many-magnon approximation.

At \(\mu=0\), \(\beta>0\), nonnegative energies give a bounded
[free heat operator](../../LeanCondensedMatter/SecondQuantization/Bosonic/Thermal/Completed/FreeGibbs.lean).
By `completedFreeHeatOperator_isTraceClass_iff` and
[`eigenbasisGibbsSummable_freeEigenvalue_iff`](../../LeanCondensedMatter/SecondQuantization/Bosonic/Thermal/PartitionFunction.lean),
it is trace class iff all energies are strictly positive and the one-particle
Boltzmann weights are summable. Only the latter is automatic for finite modes.

For the finite ring let \(E_q=\Delta+4Js(1-\cos(2\pi q/N))\). For \(J\ge0\)
a positive gap \(\Delta\) makes every mode positive. Extend the Fourier map to
completed Fock space and derive the mean magnon number per site
\(N^{-1}\sum_q(\exp(\beta E_q)-1)^{-1}\), with a specified magnetic moment
and volume for the magnetization change. At fixed \(N\), the zero-mode term
diverges as \(1/(N\beta\Delta)\) when \(\Delta\to0^+\). This obstructs
unrestricted Bose normalization at zero field, not finite-spin equilibrium.
Removing that mode is a different constraint. A three-dimensional Bloch law
needs its own density of states and infrared estimate, not the ring alone.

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
For \(\alpha\ge0\), \(\gamma>0\), and \(|\mathbf M(0)|=M_s>0\), assume a
differentiable solution of the Gilbert equation

\[
\dot{\mathbf M}=-\gamma\mathbf M\times\mathbf B_{\rm eff}
 + (\alpha/M_s)\mathbf M\times\dot{\mathbf M}.
\]

Prove constant magnitude and the Landau–Lifshitz factor \(\gamma/(1+\alpha^2)\).
For a differentiable, time-independent energy density with
\(\mathbf B_{\rm eff}=-\nabla_{\mathbf M}E\), derive
\(dE/dt=-\alpha|\dot{\mathbf M}|^2/(\gamma M_s)\).
This assumes scalar damping and does not establish existence.

Linearize about uniform saturation, fixing time convention and field units.
The [Polder tensor](../references.md#magnetism-and-spin-waves) maps the total
effective rf field to transverse magnetization: \(m=\chi_P(h+D m)\), with
applied field \(h\) and induced field \(D m\). When \(I-\chi_P D\) is invertible,
the applied-field tensor \((I-\chi_P D)^{-1}\chi_P\) need not have Polder form.
A [Kubo comparison](../../LeanCondensedMatter/QuantumTheory/LinearResponse/Response/RetardedSusceptibility.lean)
also requires matching the source, observables and approximations.

### SW6: Dipolar-exchange waves and finite samples

Sections 5.1–5.2, pp. 139–143. From SW5, under magnetostatic and homogeneous-medium
assumptions, derive Walker's equation and the exchange-inclusive dispersion (5.18).
Specify propagation angle and stability before choosing a positive square root.
Thin-film surface and volume modes require geometry, boundary conditions and a
mode-existence proof. Infinite-volume order and antiferromagnetic Bogoliubov
diagonalization are distinct extensions.
