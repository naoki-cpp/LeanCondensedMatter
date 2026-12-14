# Model-independent scattering theory

## Current construction

The bounded Dyson development supplies the operator first variation
K_V(t) = -(i/ℏ) ∫₀ᵗ V_I(s) ds.
The transition-amplitude theorem differentiates its matrix element at zero real coupling.
For orthogonal initial and final vectors, at each fixed finite t,

    lim_(λ→0, λ≠0) |⟨f,U_I,λ(t)i⟩|² / λ² = |⟨f,K_V(t)i⟩|².

This is a statement about exact Dyson amplitudes, not a first-order amplitude substituted into
a probability without error control. Its squared-amplitude interpretation as a probability
requires normalized states and unitary evolution. The existing Hermitian-continuous bounded
perturbation construction supplies unitarity; the algebraic limit itself needs only the stated
bounds and orthogonality.

The model-independent scalar pole convention is rate = 2Γ/ℏ with reciprocal lifetime.
For the damped-pole ansatz, the squared modulus equals exp(-(2Γ/ℏ)t); this does not show that a
general self-adjoint Hamiltonian has exponential survival at all times. Functions remain total,
so inverse zero is zero, not an encoding of infinite lifetime. Physical finite-lifetime use
requires positive Γ and ℏ.

Massive Dirac retains the actual Born self-energy, Fermi projector, metallic/cutoff hypotheses,
and angular overlap calculations. It supplies its damping to the common rate/lifetime laws.
The model-named reciprocal lifetime and generic width-conversion declarations are removed.
Transport lifetime and single-particle lifetime remain distinct quantities.

## Static eigenstate reduction

The free phase law in `Dynamics.Eigenstate` requires neither a complete basis nor
an equilibrium probability distribution. For a static bounded perturbation and
ΔE = E_f − E_i, the first Dyson matrix element in the interaction picture is
−(i/ℏ) V_fi times the integral of exp(i ΔE s/ℏ) from 0 to t.
`OscillatoryIntegral.norm_timeIntegral_sq` uses Mathlib’s unnormalized `Real.sinc`,
so `norm_staticTransitionFirstVariation_sq` gives a single finite-time kernel:

    |V_fi|² t²/ℏ² · sinc²(ΔE t/(2ℏ)).

This is the continuous extension of one summand in [Zhang and Liu, §2, Eqs. (7)–(8)](https://arxiv.org/pdf/1604.06916#page=3).
For ΔE ≠ 0 it equals 4 |V_fi|² sin²(ΔE t/(2ℏ)) / ΔE². At resonance it equals
|V_fi|² t²/ℏ² because sinc(0) = 1, not because a zero denominator can be canceled.
For orthogonal initial and final states, the kernel is the coefficient of λ² in the exact
finite-time transition weight. Its probability interpretation requires normalized states and
unitary dynamics, not merely the existence of this coefficient.
No long-time transition rate is asserted, especially not for a finite discrete spectrum.

## Next mathematical and physical steps

1. Prove the unit-mass identity needed by `tendsto_scaled_spectralProfile_of_mass`
   and connect its approximate-identity limit to a final-energy density. Discrete levels alone do not
   yield a universal delta-function transition rate. Keep weak-coupling, long-time, and
   continuum limits distinct; state any order of limits and uniform estimates.
2. Connect the resulting integrated golden-rule rate to the on-shell imaginary part of a
   second-order self-energy under matching spectral-measure and integrability hypotheses.
   Existing Lorentzian finite-window mass results are reusable ingredients, not the complete
   spectral/dynamical bridge. Avoid introducing a Dirac delta as an ordinary real-valued function.
3. Instantiate that shared result with the Massive Dirac density, scalar-impurity covariance,
   physical-momentum normalization, and projector overlap. Remove duplicated generic proof
   routes from the model as each bridge becomes available.
4. Separately relate current relaxation to a collision operator or conserving vertex problem.
   An angularly weighted rate does not by itself prove full Kubo equivalence, and none of the
   preceding steps alone proves a thermodynamic, DC, or zero-broadening conductivity limit.

## Ownership

- Analysis owns oscillatory kernels, approximate identities, measures, and limit arguments.
- QuantumTheory owns transition amplitudes, state interpretation, pole-width conventions, and
  the spectral/dynamical scattering bridge.
- Transport owns current relaxation and conductivity constructions.
- Models own concrete Hamiltonians, spectral data, impurity laws, and normalization choices.

No compatibility forwarders should preserve the old ownership. Each phase migrates its concrete
consumers together with the general theorem that replaces their common argument.