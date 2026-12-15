# Model-independent scattering theory

## Finite-time transitions

For unitary free evolution and `V_I(s)` uniformly bounded on `[0,t]`, `t ≥ 0`,
the [Dyson amplitude](../../LeanCondensedMatter/QuantumTheory/LinearResponse/Perturbation/TransitionProbability.lean)
has derivative `a₁ = −(i/ℏ) ⟨f,(∫₀ᵗ V_I(s) ds)i⟩` at zero real coupling. Orthogonality gives
`lim_(λ→0, λ≠0) |⟨f,U_I(λ,t)i⟩|² / λ² = |a₁|²` at fixed time. Probabilities require normalized states
and [unitarity](../../LeanCondensedMatter/QuantumTheory/LinearResponse/Perturbation/Unitary.lean),
proved for continuous `V_I(s)` and `V(s)` self-adjoint on `[0,t]`.

For [eigenvectors of a bounded free Hamiltonian](../../LeanCondensedMatter/QuantumTheory/LinearResponse/Perturbation/StaticTransition.lean)
with `ΔE = E_f − E_i`, `ℏ > 0` and interval-integrable `V_I(s)`,
`a₁ = −(i/ℏ) ∫₀ᵗ exp(i ΔE s/ℏ) V_fi(s) ds`
([Kruczenski, Eq. (9.28)](https://web.ics.purdue.edu/~markru/courses/QMII/qmii_lecv0c.pdf#page=65)).
For static `V`, `norm_staticTransitionFirstVariation_sq` gives
`|a₁|² = |V_fi|² t²/ℏ² · sinc²(ΔE t/(2ℏ))` even at resonance and without orthogonality
([Zhang and Liu, Eqs. (7)–(8)](https://arxiv.org/pdf/1604.06916#page=3)).

## Regulated and on-shell rates

- **Finite time.** For `φ(x) = sinc²(x/2)/(2π)`,
  [`tendsto_scaled_spectralProfile_of_mass`](../../LeanCondensedMatter/Math/Analysis/Fourier/OscillatoryIntegral.lean)
  gives `∫ a φ(a x) ρ(x) dx → ρ(0)` as `a → ∞` for integrable `ρ` continuous at zero,
  **assuming** `∫ φ = 1`. Prove this normalization and apply it to the energy kernel
  `(2π/ℏ) a φ(a ΔE)` of `|a₁|²/t` with `a = t/ℏ > 0`. Exchanging `t → ∞` and `λ → 0`
  remains unjustified.
- **Exponential switching.** For `η, ℏ > 0`, the [finite-ensemble Born collision integral](../../LeanCondensedMatter/Transport/Disorder/QuantumKinetics.lean)
  converges in operator norm as `t → ∞` at fixed `η`. In a finite energy basis the
  Lorentzian half-width is `ℏη`. A rate is positive iff the impurity matrix element is
  nonzero on some configuration of positive probability (`regularizedBornTransitionRate_pos_iff`).
  For a diagonal observable `A` the diagonal term is loss minus gain, the negative of
  [`finiteCollision`](../../LeanCondensedMatter/Math/LinearAlgebra/FiniteCollision.lean)
  (compare [Culcer et al., Eq. (27)](https://arxiv.org/pdf/1612.06865#page=6) with an on-shell delta).
  For `‖Vω‖ ≤ M`, replacing `X` by `A` costs at most `4 M² ‖X − A‖/(ℏ²η)` per diagonal
  entry. The bound is not uniform as `η → 0⁺`.
- **Removing the regulator.** [`tendsto_integral_regularizedBornRate`](../../LeanCondensedMatter/Transport/Analysis/BornTransitionRate.lean) gives `(2π/ℏ) w(0)`
  as `η → 0⁺` for a supplied continuous weight on `[−R,R]`, `R, ℏ > 0`.
  `tendsto_radial_integral_regularizedBornRate` uses an increasing branch with positive
  continuous slope and continuous inverse. Neither derives the continuum density.

## Single-particle versus transport lifetime

A [damped pole](../../LeanCondensedMatter/QuantumTheory/ScatteringRate.lean) with `Γ, ℏ > 0` has
probability decay rate `1/τ_q = 2Γ/ℏ` ([Das Sarma and Hwang, discussion of Fig. 11](https://arxiv.org/pdf/1403.4256#page=13)).
For Massive Dirac with short-range scalar disorder, `v ≠ 0`, `ℏ > 0`, `|m| < ε_F` and
fixed cutoff `v²p_max² > ε_F² − m²`, the
[upper-band projection](../../LeanCondensedMatter/Models/MassiveDirac/Disorder/Born/Damping.lean)
gives `Im Tr(P₊ Σᴿ_Born) → −Γ_Born` as broadening vanishes from above.
For positive disorder strength the [single-particle rate](../../LeanCondensedMatter/Models/MassiveDirac/Disorder/SingleParticleRate.lean)
is positive and uses the [unweighted overlap mean](../../LeanCondensedMatter/Models/MassiveDirac/Disorder/TransportRate.lean);
transport inserts `1 − cos θ` under the average ([Ado et al., Eqs. (18)–(20)](https://arxiv.org/pdf/1710.09354#page=4)).

**Open:** match the integrated transition rate to `−2 Im ⟨i,Σᴿ(Eᵢ)i⟩/ℏ` for a normalized
initial state and second-order self-energy with the same spectral measure. The
[kinetic and DC limits](transport.md#open-targets) require separate arguments.
