# Conserving impurity vertex corrections

## Shared disorder data

For a [finite ensemble](../../LeanCondensedMatter/Transport/Disorder/Finite.lean) of bounded
self-adjoint potentials, the [raw second moment](../../LeanCondensedMatter/Transport/Disorder/Moments.lean)
`C₂(X) = E[Vω X Vω]` is exact. It is a covariance for centered disorder. Finiteness refers
to the configuration set, not the Hilbert dimension.
The [Born term](../../LeanCondensedMatter/Transport/Disorder/Born.lean) is `C₂(G₀)`.
Its reduction to `E[u²] G₀` assumes `Vω = uω I` on the **whole** space, not just an internal band index.

## SCBA boundary

[`FiniteSCBASolution`](../../LeanCondensedMatter/Transport/Disorder/SCBA.lean) supplies
`Σᴿ = C₂(Gᴿ)` and the two-sided inverse `Gᴿ = (E + iη − H₀ − Σᴿ)⁻¹` at `η > 0`.
The advanced branch is its adjoint at the same energy and width. Dissipativity is not
automatic: `Im Gᴿ ≤ 0` is equivalent to `Im Σᴿ ≤ 0`.
For `‖C₂‖ < η²`, `existsUnique_dissipative_scbaSolution_of_contracting` gives exactly
one **dissipative** solution, not uniqueness of all algebraic solutions. Compare
`m = −Gᴿ`, `a = H₀`, `S = C₂` in [Alt, Erdős and Krüger, Eq. (1.1)](https://arxiv.org/pdf/1804.07752#page=2).

For centered disorder and a supplied dissipative solution on either side,
`norm_averagedGreen_sub_green_le_of_centered` needs no contraction assumption:

    ‖E[Gω] − G_SCBA‖ ≤ η⁻⁴ E[‖Vω‖³] + 2η⁻⁵ ‖C₂‖².

This fixed-width estimate is not uniform as `η → 0⁺`.

## Ladder boundary

For supplied propagators the [ladder](../../LeanCondensedMatter/Transport/Disorder/Ladder.lean)
acts by `L(Γ) = C₂(Gᴿ Γ Gᴬ)`. The insertion order matches
[Sinitsyn et al., Eq. (11)](https://arxiv.org/pdf/cond-mat/0602598#page=2); the continuum kernel is model-specific.

- **Resummation:** `IsUnit (1 - L)` gives the unique solution `Γ = (I − L)⁻¹ J` of
  `Γ = J + L(Γ)`. Invertibility alone does not imply convergence of the iteration.
- **Convergence:** with that inverse and `‖L‖ ≤ q < 1`, the
  [error after n rungs](../../LeanCondensedMatter/Transport/Disorder/LadderNormBound.lean)
  is at most `q^(n+1) ‖J‖/(1−q)`, starting at the bare vertex for `n = 0`.
  Here `‖L‖ ≤ ‖C₂‖ ‖Gᴿ‖ ‖Gᴬ‖` and `‖C₂‖ ≤ E[‖Vω‖²]`.
- **Clean propagators:** for `‖Vω‖ ≤ M` and independent nonzero signed regulators,
  `q = M²/(|γL| |γR|) < 1` supplies the inverse. For centered disorder, the
  [combined cubic error and geometric tail](../../LeanCondensedMatter/Transport/Disorder/ConnectedLadderNormBound.lean)
  bound the difference between the exact connected insertion and `G₀,L (Γ − J) G₀,R`,
  not the full insertion `G₀,L Γ G₀,R` or an SCBA ladder.

## Conservation bridge

Sharing `C₂` is not enough. [`ChargeSymmetry`](../../LeanCondensedMatter/Transport/Disorder/Ward.lean)
requires `H₀ Q = Q H₀`, `C₂(X) Q = C₂(X Q)` and `Q C₂(X) = C₂(Q X)`. Pointwise
commutation of every `Vω` with `Q` suffices for the last two conditions.

Take two SCBA solutions for the same ensemble at independent
`zᴿ = Eᴿ + iηᴿ`, `zᴬ = Eᴬ − iηᴬ`, with both widths positive. For the corresponding
invertible ladder shift, `resummedLadderVertex_charge_ward_consistency` gives

    Γ_Q = (I − L)⁻¹ Q,
    (zᴬ − zᴿ) Gᴿ Γ_Q Gᴬ = Gᴿ Q − Q Gᴬ.

For `Q = I` this has the sign of [Janiš, Eq. (26a)](https://arxiv.org/pdf/cond-mat/0010044#page=10)
but uses the SCBA ladder, not the exact two-particle average.
Along such a family with `zᴬ − zᴿ → 0`, an eventual positive lower bound on
`‖Gᴿ Q − Q Gᴬ‖` forces the insertion norm to diverge
(`tendsto_norm_charge_insertion_atTop_of_green_jump`). This homogeneous statement
does not determine a diffusion coefficient; see [Janiš, Eqs. (6)–(8)](https://arxiv.org/pdf/0901.3057#page=3).

## Open work

- **R047:** extend dissipative SCBA and dressed-ladder control beyond the norm criteria.
  Control the [finite-dimensional trace residuals](../../LeanCondensedMatter/Transport/Disorder/DressedTraceNormBound.lean)
  (both one-particle errors and the connected-vertex mismatch) for a microscopic model
  and justify continuum matching.
- **R048:** construct a family satisfying the jump bound and derive the finite-momentum,
  frequency-dependent vertex and diffusion pole with an explicit order of limits.
- **Beyond ladders:** the [finite-matrix X and Ψ traces](../../LeanCondensedMatter/Transport/Disorder/GaussianCrossed.lean)
  enter the [Massive Dirac radial reductions](../../LeanCondensedMatter/Models/MassiveDirac/Conductivity/Hall/GaussianCrossed.lean)
  at finite momentum and real-space cutoffs, assuming nonzero broadening, nonnegative
  disorder strength and nonnegative momentum cutoff. Derive the limits of these integrals;
  the [skew and side-jump benchmark identities](../../LeanCondensedMatter/Models/MassiveDirac/Conductivity/Hall/GaussianCrossedBenchmark.lean)
  do not evaluate them or establish general Ψ cancellation. Weak localization is a separate target.

See [transport](transport.md#open-targets) for conductivity (R031), kinetic matching (R052)
and thermodynamic/DC limits (R032).
