# Model-independent scattering theory

## Finite-time transitions

For fixed `t ≥ 0` and a bounded interaction-picture perturbation on `[0,t]`, the
[exact Dyson amplitude](../../LeanCondensedMatter/QuantumTheory/LinearResponse/Perturbation/TransitionProbability.lean)
has derivative `⟨f,K_V(t)i⟩` at zero real coupling, where `K_V(t) = −(i/ℏ) ∫₀ᵗ V_I(s) ds`.
For orthogonal vectors,

    lim_(λ→0, λ≠0) |⟨f,U_I,λ(t)i⟩|² / λ² = |⟨f,K_V(t)i⟩|².

The probability interpretation requires normalized states and
[unitary evolution](../../LeanCondensedMatter/QuantumTheory/LinearResponse/Perturbation/Unitary.lean).

For two [free eigenvectors](../../LeanCondensedMatter/QuantumTheory/LinearResponse/Perturbation/StaticTransition.lean)
with `ΔE = E_f − E_i` and interval-integrable `V_I(s)`, the derivative is
`−(i/ℏ) ∫₀ᵗ exp(i ΔE s/ℏ) V_fi(s) ds`
([Kruczenski, Eq. (9.28)](https://web.ics.purdue.edu/~markru/courses/QMII/qmii_lecv0c.pdf#page=65)).
For static `V`, `norm_staticTransitionFirstVariation_sq` gives the squared modulus

    |V_fi|² t²/ℏ² · sinc²(ΔE t/(2ℏ)).

This identity needs no orthogonality. It includes resonance via `sinc(0) = 1`
([Zhang and Liu, Eqs. (7)–(8)](https://arxiv.org/pdf/1604.06916#page=3)).

## Two routes to an on-shell rate

- **Finite-time kernel.** For `φ(x) = sinc²(x/2)/(2π)`,
  [`tendsto_scaled_spectralProfile_of_mass`](../../LeanCondensedMatter/Math/Analysis/Fourier/OscillatoryIntegral.lean)
  gives `∫ a φ(a x) ρ(x) dx → ρ(0)` as `a → ∞` for integrable `ρ` continuous at zero,
  **assuming** `∫ φ = 1`. Prove this normalization and apply it to the squared variation
  per unit time: the energy kernel is `(2π/ℏ) a φ(a ΔE)` with `a = t/ℏ` for `t > 0`.
  The fixed-time limit does not justify exchanging weak coupling, long time and continuum limits.
- **Lorentzian regulator.** [`tendsto_integral_regularizedBornRate`](../../LeanCondensedMatter/Transport/Disorder/Dynamics.lean)
  already gives `(2π/ℏ) w(0)` as `η → 0⁺` for a supplied continuous weight on a fixed
  energy window `[−R,R]` with `R, ℏ > 0`. The energy half-width is `ℏη`.
  `tendsto_radial_integral_regularizedBornRate` uses a regular increasing branch with
  positive continuous slope and a continuous inverse over that window. Neither theorem
  derives a continuum density from discrete levels.

## Single-particle versus transport lifetime

For the [damped-pole ansatz](../../LeanCondensedMatter/QuantumTheory/ScatteringRate.lean)
with half-width `Γ > 0` and `ℏ > 0`, the probability decays at `1/τ_q = 2Γ/ℏ`
([Das Sarma and Hwang, Fig. 11 discussion](https://arxiv.org/pdf/1403.4256#page=13)).
This is not a general survival law. Lean's reciprocal at zero is not an infinite lifetime.

**Open:** match the integrated rate to `−2 Im ⟨i,Σᴿ(Eᵢ)i⟩/ℏ` for a normalized initial
state and second-order self-energy with the same spectral measure. Specialize to the
[Massive Dirac Born width](../../LeanCondensedMatter/Models/MassiveDirac/Disorder/SingleParticleRate.lean).
The [isotropic Fermi-circle model](transport.md#collision-and-relaxation-time-boundary)
weights transport by `1 − cos θ`. Its microscopic derivation (R052) and the
[DC limits](transport.md#open-targets) (R032) do not follow from the pole convention.
