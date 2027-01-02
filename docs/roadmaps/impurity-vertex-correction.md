# Conserving impurity vertex corrections

The [finite ensemble](transport.md#proved-disorder-chain) supplies the [raw second moment](../../LeanCondensedMatter/QuantumTheory/Disorder/Finite.lean)
`C₂(X) = E[Vω X Vω]`, a covariance for centered disorder, in any Hilbert dimension.

## SCBA boundary

In the self-consistent Born approximation (SCBA),
[`FiniteSCBASolution`](../../LeanCondensedMatter/Transport/Disorder/SCBA.lean) stores only
`Gᴿ` with `(Gᴿ)⁻¹ = (E + iη)I − H₀ − C₂(Gᴿ)` at energy width `η > 0`.
Set `Gᴬ = (Gᴿ)†` and `Σˢ = C₂(Gˢ)`. Compare [Ajanki, Erdős and Krüger,
Eqs. (1.2)–(1.3)](https://arxiv.org/pdf/1604.08188#page=2) with `M = −Gᴿ` for centered disorder.

Dissipativity is additional: `Im Gᴿ ≤ 0` iff `Im Σᴿ ≤ 0`. For `‖C₂‖ < η²`,
`existsUnique_dissipative_scbaSolution_of_contracting` gives a unique **dissipative**
solution by contraction. This sufficient condition is not a physical threshold.

For centered disorder and `Im Gᴿ ≤ 0` or `Im Gᴬ ≥ 0` on the chosen side,
`norm_averagedGreen_sub_green_le_of_centered` needs no contraction:

    ‖E[Gω] − G_SCBA‖ ≤ η⁻⁴ E[‖Vω‖³] + 2η⁻⁵ ‖C₂‖².

The estimate is not uniform as `η → 0⁺`.

## Ladder boundary

The [ladder](../../LeanCondensedMatter/Transport/Disorder/Ladder.lean)
`L(Γ) = C₂(Gᴿ Γ Gᴬ)` shares the insertion order, not the continuum kernel, of
[Sinitsyn et al., Eq. (11)](https://arxiv.org/pdf/cond-mat/0602598#page=2).

- **Resummation:** `IsUnit (1 - L)` gives the unique solution `Γ = (I − L)⁻¹ J` of
  `Γ = J + L(Γ)`, not convergence of its iterates. For example, for the
  abstract map `L = −I` and `J ≠ 0` the solution is `J/2`, but iteration from zero
  alternates between zero and `J`.
- **Convergence:** with that inverse and `‖L‖ ≤ q < 1`, the
  [n-rung error](../../LeanCondensedMatter/Transport/Disorder/Ladder.lean)
  is at most `q^(n+1) ‖J‖/(1−q)` (`n = 0`: bare vertex).
  Here `‖L‖ ≤ ‖C₂‖ ‖Gᴿ‖ ‖Gᴬ‖` and `‖C₂‖ ≤ E[‖Vω‖²]`.
- **Clean propagators:** for `‖Vω‖ ≤ M` and independent nonzero signed regulators,
  `q = M²/(|γL| |γR|) < 1` supplies the inverse. The [centered covariance bound](../../LeanCondensedMatter/Transport/Disorder/Born.lean)
  compares the connected insertion to `G₀,L (Γ − J) G₀,R`, not an SCBA ladder.

### First rung from fermionic Matsubara coefficients

For finitely many modes let `L, R` be clean propagators at two independent
fermionic Matsubara frequencies, with the same chemical potential and `β > 0`.
The [connected two-point expansion](../../LeanCondensedMatter/SecondQuantization/Fermionic/Diagrammatics/ImpurityGreen.lean)
gives `Aω = L Vω L` and `Bω = R Vω R` at first order. For a fixed one-body
source `J`, the [mixed term](../../LeanCondensedMatter/SecondQuantization/Fermionic/Transport/ImpurityVertex.lean)
uses the same sample on both lines.

```text
E[Aω J Bω]                  = L C₂(L J R) R
E[Aω J Bω] − E[Aω] J E[Bω] = L (C₂(L J R) − E[Vω] (L J R) E[Vω]) R
```

`average_impurityGreen_pair_eq_firstBornRung` applies the [first Born identity](../../LeanCondensedMatter/Transport/Disorder/Born.lean)
after thermal normalization in each sample. The second line gives the disorder
covariance in `connected_impurityGreen_pair_eq_firstBornRung`. It keeps the
original clean propagators. For zero mean disorder the two lines coincide.

`average_impurityGreen_pair_trace` allows an independent measured vertex `X`,
including a spin current with an electric current source. It uses the same
[`trace_averagedOperatorInsertion`](../../LeanCondensedMatter/Transport/Disorder/TwoGreenTrace.lean)
as the finite Středa calculation. Mathlib's linear maps and the finite
ensemble average suffice to move the trace through the sum. This identifies
the mixed order `(1, 1)` at fixed frequencies. The two single-line corrections,
the frequency sum and continuation to real frequencies are separate steps.

## Conservation bridge

A homogeneous Ward identity fixes the charge insertion at zero momentum,
not the diffusion coefficient.

Use the same finite-ensemble moment
`C₂(X) = E[Vω X Vω]` in both the self-consistent Born equation and the
ladder `L(X) = C₂(Gᴿ X Gᴬ)`.

[`ChargeSymmetry`](../../LeanCondensedMatter/QuantumTheory/Disorder/Finite.lean)
takes `H₀`, `C₂` and `Q` directly and requires `H₀ Q = Q H₀`, `C₂(X) Q = C₂(X Q)` and `Q C₂(X) = C₂(Q X)`. Pointwise
commutation of every `Vω` with `Q` suffices for the last two conditions, by
specializing one two-sided second-moment identity with the identity on either side.

Take SCBA solutions for one ensemble at independent `zᴿ = Eᴿ + iηᴿ`, `zᴬ = Eᴬ − iηᴬ`
with positive widths. For invertible `I − L`, [`resummedLadderVertex_charge_ward_consistency`](../../LeanCondensedMatter/Transport/Disorder/SCBA.lean) gives

    Γ_Q = (I − L)⁻¹ Q,
    (zᴬ − zᴿ) Gᴿ Γ_Q Gᴬ = Gᴿ Q − Q Gᴬ.

For `Q = I` the sign matches [Janiš, Eq. (26a)](https://arxiv.org/pdf/cond-mat/0010044#page=10),
but the insertion uses SCBA, not the exact average. As `zᴬ − zᴿ → 0`, an eventual positive lower bound on
`‖Gᴿ Q − Q Gᴬ‖` forces the insertion norm to diverge
(`tendsto_norm_charge_insertion_atTop_of_green_jump`). This does not fix the divergence rate:
on a clean level with `H₀ = Vω = 0`, `Eᴿ = Eᴬ = 0`, `Q = I` and equal widths `η > 0`, substitution
gives `L = 0`, `Gᴿ = −i/η`, `Gᴬ = i/η` and insertion `1/η²` even without scattering.
A [diffusion pole](https://arxiv.org/pdf/0901.3057#page=3) requires
[finite-momentum control](#open-work).

## Open work

- **R047:** Extend dissipative SCBA beyond contraction. For ladder iteration,
  test `‖Lⁿ‖ < 1` for some positive `n`. Bound dressed vertices separately
  from the one-particle approximation. Specify impurity density, strength
  and spatial correlations before matching a continuum kernel; bound the
  resulting [trace residuals](transport.md#dressed-traces-and-conductivity).
- **R048:** Construct a finite-momentum density and current family satisfying
  continuity. In an isotropic diffusive metal isolate the charge mode,
  derive its nonzero residue in the two-particle propagator and control
  the remainder relative to `1/(D|q|² − iω)` with `D > 0`. State the order
  of regulator removal and the small-`q`, low-frequency scaling. A density
  response need not have the same numerator as that propagator.
- **Beyond ladders:** match the [regulated integrals](transport.md#proved-model-specific-checkpoints) of
  the [X and Ψ kernels](../../LeanCondensedMatter/Transport/Disorder/GaussianCrossed.lean) to their
  weak-disorder limits. Weak localization is separate.

See [transport](transport.md#open-targets) for conductivity, kinetic matching and DC limits.
