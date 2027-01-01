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

## Finite-time kinetic error

For a centered [finite impurity ensemble](../../LeanCondensedMatter/QuantumTheory/Disorder/Dynamics.lean)
with `‖Vω‖ ≤ M`, let `X(t)` be the mean of the von Neumann evolutions
under `H₀ + Vω` from a common initial operator `X₀`. For `ℏ > 0` and
`t ≥ 0`, integrate the [Born kernel](../../LeanCondensedMatter/Transport/Disorder/CollisionIntegral/Approximation.lean) only up to `t` (compare
[Culcer et al., Eqs. (23)–(24)](https://arxiv.org/pdf/1612.06865#page=5)):
`Jₜ(A) = ℏ⁻² ∫₀ᵗ E([Vω, [Vω(−s), A]]) ds`, where
`Vω(−s) = exp(−iH₀s/ℏ) Vω exp(iH₀s/ℏ)`.
Then `norm_deriv_average_add_collisionIntegral_le` gives

```text
‖X′(t) + (i/ℏ)[H₀,X(t)] + Jₜ(X(t))‖
  ≤ 32 ‖X₀‖ [(M/ℏ)³ t² + (M/ℏ)⁴ t³].
```

The common free orbit gives `‖Xω(t) − X(t)‖ ≤ 4 M ‖X₀‖ |t| / ℏ` even for nonzero
mean potential. The kinetic estimate above uses centering to cancel the linear term.
The cubic term bounds the Born remainder and the quartic term bounds the cost
of replacing the history by clean backward evolution. With `M = λ M₀` and
`t = T/λ²` for fixed positive `M₀,T`, the two powers scale as `λ⁻¹` and
`λ⁻²`. This gives no small-error guarantee on kinetic time scales.

## Regulated and on-shell rates

- **Finite time and continuum sampling.** For `φ(x) = sinc²(x/2)/(2π)`,
  [`tendsto_scaled_spectralProfile`](../../LeanCondensedMatter/Math/Analysis/Fourier/OscillatoryIntegral.lean)
  gives `∫ a φ(a x) w(x) dx → w(0)` as `a → ∞` for integrable `w` continuous at zero.
  `integral_spectralProfile` proves `∫ φ = 1` by Plancherel for the unit interval. In the single-channel continuum comparison the weight is
  `w(x) = ρ_DOS(Eᵢ+x)|g(Eᵢ+x)|²`, not the bare density of states. The kernel acting on
  this weight is `(2π/ℏ) a φ(a x)`, with `a = t/ℏ > 0`; the resulting limit concerns the
  coefficient of `λ²` in the probability divided by time, not a fixed-coupling limit.
  [Zhang–Liu, Eqs. (8)–(13)](https://arxiv.org/pdf/1604.06916v2#page=4) separate
  replacing the discrete sum by this integral from concentrating the continuum kernel.
  Their Eq. (22) at Fourier frequency zero gives `∫ sinc²(u) du = π`, hence `∫ φ = 1`
  after `x = 2u`.
- **Two checks on the order of limits.** For one nonresonant discrete level of gap
  `ΔE ≠ 0`, the proved static kernel gives `|a₁|²/t ≤ 4 |V_fi|²/(t ΔE²)`.
  For a resonant two-level system with `H₀ = 0` and `V = g σₓ` (`g ≠ 0` real),
  the exact transition probability is `sin²(λgt/ℏ)`. At fixed `λ ≠ 0`,
  `P/(λ²t) → 0` as `t → ∞`; taking `λ → 0` first at fixed `t > 0` instead gives
  `g²t/ℏ²`, which diverges as `t → ∞`.
  The equal-spacing example in [Eqs. (14) and (23)–(26)](https://arxiv.org/pdf/1604.06916v2#page=7)
  has a first-order linear window before `2πℏ/Δ` and offset-dependent behavior later;
  this is not a general sampling-error bound. Its literal constant coupling to all levels
  sends the initial state to a non-square-summable sequence, so it is not an instance of
  the repository’s bounded Dyson hypothesis.
- **Exponential switching.** For `η, ℏ > 0`, insert `exp(−ηs)` in `Jₜ`.
  For fixed input the [switched integral](../../LeanCondensedMatter/Transport/Disorder/CollisionIntegral/Kernel.lean)
  converges in operator norm as `t → ∞` at fixed `η`. The finite-time kernel is expressed
  directly through the raw second moment `C₂(X) = E[V X V]`: for `P = U₀(s)`, `Q = U₀(−s)`,
  it is `exp(−ηs) [C₂(P) Q A − C₂(A P) Q − P C₂(Q A) + A P C₂(Q)]`.
  The positive-rate half-line integral uses the same kernel. In a finite energy basis the
  Lorentzian half-width is `ℏη`. A rate is positive iff the impurity matrix element is
  nonzero on some configuration of positive probability (`regularizedBornTransitionRate_pos_iff`).
  For a diagonal observable `A` the diagonal term is loss minus gain, the negative of
  [`finiteCollision`](../../LeanCondensedMatter/Math/LinearAlgebra/FiniteCollision.lean)
  (compare [Culcer et al., Eq. (27)](https://arxiv.org/pdf/1612.06865#page=6) with an on-shell delta).
  For `‖Vω‖ ≤ M`, replacing `X` by `A` costs at most `4 M² ‖X − A‖/(ℏ²η)` per diagonal
  entry. The bound is not uniform as `η → 0⁺`.
- **Population–coherence decoupling.** Fix the clean energy basis. For each
  `m ≠ l`, set `c(n) = ⟨m|C₂(|n⟩⟨n|)|l⟩ = E[Vₘₙ Vₙₗ]`.
  The real diagonal and zero-diagonal subspaces
  are both invariant under the switched Born collision integral **iff**
  `c(n) = 0` for `n ∉ {m,l}` and `c(m) = c(l)` for every such pair
  ([`regularizedBornCollisionIntegral_decouples_iff`](../../LeanCondensedMatter/Transport/Disorder/CollisionIntegral.lean)).
  This test is independent of the positive switching rate, even at degeneracy.
  Mathlib’s rank-one projections and orthonormal basis expansion suffice to test
  individual occupations and reconstruct the output. The criterion concerns the
  regulated collision term, not the exact disorder-averaged evolution.
  Centering alone fails: for `ℏ = η = 1`, `H₀ = diag(0,1)`, `A = diag(1,0)`
  and equiprobable `V = ±[[1,1],[1,−1]]`, the endpoint moments are `1` and
  `−1`, and the upper-right output is `−1 − i`.
- **Momentum blocks from statistical translation symmetry.**
  [`inner_regularizedBornCollisionIntegral_eq_zero_of_onsiteTranslation`](../../LeanCondensedMatter/Transport/Disorder/CollisionIntegral.lean)
  uses an actual probability-preserving reindexing of the configurations for
  each finite lattice translation and the normalized on-site Fourier matrix
  elements. If the input has no entries between distinct momentum characters,
  neither does the regulated Born collision. One configuration need not be
  translation invariant, and entries between distinct internal bands at the
  same momentum may remain. This establishes finite momentum-block closure
  of the collision, not a scalar occupation equation or a kinetic scaling limit.
- **Removing the regulator.** [`tendsto_integral_regularizedBornRate`](../../LeanCondensedMatter/Transport/Analysis/BornTransitionRate.lean) gives `(2π/ℏ) w(0)`
  as `η → 0⁺` for a supplied continuous weight on `[−R,R]`, `R, ℏ > 0`.
  `tendsto_radial_integral_regularizedBornRate` derives the radial Jacobian
  for a continuous weight on an increasing branch spanning that window, with
  positive continuous slope, evaluated at the specified on-shell momentum.
  The branch inverse follows from these hypotheses. Neither limit replaces
  a discrete level sum by a continuum integral.

## Single-particle versus transport lifetime

A [damped pole](../../LeanCondensedMatter/Transport/Core/ScatteringRate.lean) with `Γ, ℏ > 0` has
probability decay rate `1/τ_q = 2Γ/ℏ` ([Das Sarma and Hwang, discussion of Fig. 11](https://arxiv.org/pdf/1403.4256#page=13)).
For Massive Dirac with short-range scalar disorder, `v ≠ 0`, `ℏ > 0`, `|m| < ε_F` and
fixed cutoff `v²p_max² > ε_F² − m²`, the
[upper-band projection](../../LeanCondensedMatter/Models/MassiveDirac/Disorder/Born/Damping.lean)
gives `Im Tr(P₊ Σᴿ_Born) → −Γ_Born` as broadening vanishes from above.
For positive disorder strength the [single-particle rate](../../LeanCondensedMatter/Models/MassiveDirac/Disorder/SingleParticleRate.lean)
is positive and uses the [unweighted overlap mean](../../LeanCondensedMatter/Models/MassiveDirac/Disorder/TransportRate.lean);
transport inserts `1 − cos θ` under the average ([Ado et al., Eqs. (18)–(20)](https://arxiv.org/pdf/1710.09354#page=4)).

**Finite spectral measure.** Fix a finite orthonormal energy basis, `ℏ, η > 0`,
`Wₘₙ = regularizedBornTransitionRate m n` and `A|m⟩ = fₘ|m⟩`. Evaluate the
clean resolvents `G₀ᴿ,ᴬ` at `Eₙ ± iℏη`. The [same raw second moment](../../LeanCondensedMatter/QuantumTheory/Disorder/Finite.lean)
`C₂(X) = E[V X V]` enters both [identities](../../LeanCondensedMatter/Transport/Disorder/CollisionIntegral/Eigenbasis.lean):

```text
∑ₘ Wₘₙ    = −(2/ℏ) Im ⟨n|C₂(G₀ᴿ)|n⟩,
∑ₘ Wₘₙ fₘ = 2η ⟨n|C₂(G₀ᴿ A G₀ᴬ)|n⟩.
```

The first identity uses the [Born self-energy](../../LeanCondensedMatter/Transport/Disorder/Born.lean);
the second uses one [clean rung](../../LeanCondensedMatter/Transport/Disorder/Ladder.lean).
Compare [Piraud et al., Eq. (11)](https://arxiv.org/pdf/1211.5872#page=8),
[Eqs. (38)–(41)](https://arxiv.org/pdf/1211.5872#page=14) and
[Eqs. (48)–(49)](https://arxiv.org/pdf/1211.5872#page=18), not the continuum diffusion pole.
The total includes `m = n`, which cancels in loss minus gain. For `f ≡ 1`
the two sums coincide, even for a single level with a nonzero total.
Neither diagonal identity tests population–coherence decoupling or gives a transport rate.

**Open:** match the continuum on-shell rate to the self-energy using the
same limiting spectral measure. The [kinetic and DC limits](transport.md#open-targets)
require separate arguments.
