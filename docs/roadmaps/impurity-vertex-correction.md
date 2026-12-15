# Conserving impurity vertex-correction boundary

In the current SCBA/non-crossing ladder scheme, a conserving impurity construction uses the same
disorder second moment in the one-particle self-energy approximation and the two-particle ladder
vertex. This note records the current bounded boundary and the finite conservation bridge.

## Shared disorder data

`Transport.Disorder.Moments` owns the exact finite-ensemble second-moment action

```text
C₂(X) = E[Vω X Vω].
```

For self-adjoint impurity potentials and real ensemble weights, its adjoint compatibility is proved.
When every impurity potential commutes with a bounded operator `Q`, the second moment is also
equivariant on both sides, so `C₂(X) Q = C₂(X Q)` and `Q C₂(X) = C₂(Q X)`.
`C₂` is exact ensemble data; Born, SCBA, and ladder constructions that consume it are approximation
layers unless separately identified with exact averages.

## SCBA boundary

`Transport.Disorder.SCBA` records supplied retarded SCBA fixed-point and inverse data and derives the
advanced side by adjoint. Algebraic consequences such as the matching second-moment difference
relation are exact once those data are supplied.

At fixed broadening `η > 0` with `‖C₂‖ η⁻² < 1`,
`existsUnique_dissipative_scbaSolution_of_contracting` selects a unique solution with
`Im Gᴿ ≤ 0`. The SCBA update contracts on the closed set of dissipative self-energies;
Mathlib’s `ContractingWith.fixedPoint_unique'` identifies the self-energy, and uniqueness of
the inverse identifies the Green operator. This does not require finite-dimensional state space.
The sign convention corresponds to `m = -Gᴿ`, `a = H₀`, `S = C₂` in
[Alt, Erdős and Krüger, Eq. (1.1)](https://doi.org/10.4171/dm/780). The local contraction
argument does not establish the full upper-half-plane result of that setting, nor equality
with the exact disorder average.

For centered disorder and a supplied solution with the appropriate Green-operator dissipativity
sign, `norm_averagedGreen_sub_green_le_of_centered` gives the fixed-regulator bound

```text
‖G_exact − G_SCBA‖ ≤ |γ|⁻⁴ M₃ + 2 |γ|⁻⁵ ‖C₂‖²,
```

where `M₃` is `ensemble.impurityThirdNormMoment` and `γ` is the signed regulator.
This bound does not require the contraction hypothesis once the solution and sign condition are
supplied. It is not uniform as `γ` tends to zero.

## Ladder boundary

`Transport.Disorder.Ladder` owns the retarded-advanced action

```text
L_RA(Γ) = C₂(Gᴿ Γ Gᴬ).
```

It keeps the reusable algebra at the level actually needed downstream: the supplied-Green RA kernel,
finite fixed-point iteration, and a corrected vertex represented by `(I - L_RA)⁻¹ J` under the
canonical `IsUnit (1 - L_RA)` hypothesis. The corresponding fixed-point equation, uniqueness, and
complex linearity in the bare vertex are proved under that hypothesis. Separate inverse-data,
one-rung, and residual-routing declarations are not public APIs. No geometric-series convergence or
Ward identity is inferred from the ladder algebra alone.

The iterative ladder equation has the affine form `Γ = J + L(Γ)`; compare the linear-medium
ladder in [Cherroret, §3.1, Eq. (7)](https://arxiv.org/pdf/1607.08519#page=4).
This is a correspondence of iteration structure, not an identification of microscopic kernels.
For `‖L‖ ≤ q < 1`, `Disorder.LadderNormBound` uses Mathlib's
`ContractingWith.dist_le_of_fixedPoint` and `LipschitzWith.dist_iterate_succ_le_geometric`
to bound the error after `n` rungs by `q^(n+1) ‖J‖/(1-q)` and prove convergence to
the inverse-defined vertex. The bare vertex (`n = 0`) is the first update starting at zero.

For arbitrary supplied propagators, `‖L‖ ≤ ‖C₂‖ ‖Gᴿ‖ ‖Gᴬ‖` and `‖C₂‖ ≤ E[‖Vω‖²]`.
Mathlib’s `ContinuousLinearMap.opNorm_mulLeftRight_apply_apply_le` bounds each sandwich;
the finite averaging estimate keeps the probability weights. The insertion order matches [Sinitsyn et al., Eq. (11)](https://arxiv.org/pdf/cond-mat/0602598#page=2),
without identifying their continuum ladder with a finite ensemble.
For clean finite-ensemble propagators at independent nonzero signed regulators,
`‖Vω‖ ≤ M` gives `‖L‖ ≤ q = M²/(|γL||γR|)`. When `q < 1`,
`isUnit_one_sub_freeGreenLadder_of_smallPotential` supplies the inverse.
For centered disorder, `Disorder.ConnectedLadderNormBound.norm_connectedTwoGreen_sub_resummedFreeLadder_le`
combines the `n = 1` tail with the cubic first-rung comparison. The supplied-Green bound also gives a sufficient contraction criterion whenever its product is strictly below one; the generic norm-tail theorem then applies after invertibility is established. None of these estimates alone identifies the continuum/SCBA ladder with an exact disorder covariance or controls zero broadening.

## Conservation bridge

`Transport.Disorder.Ward` packages the minimal bounded charge-symmetry data used by the proof:

```text
H₀ Q = Q H₀,
C₂(X) Q = C₂(X Q),
Q C₂(X) = C₂(Q X).
```

For a finite ensemble, pointwise impurity commutation `Vω Q = Q Vω` is proved sufficient to
construct this interface; it is not required as part of the public Ward assumption.

Take SCBA solutions for the same ensemble at independent retarded and advanced points
`zᴿ = Eᴿ + iηᴿ` and `zᴬ = Eᴬ − iηᴬ`, with both widths positive. The canonical second
moment gives `Σᴿ − Σᴬ = C₂(Ḡᴿ − Ḡᴬ)`. Under `IsUnit (1 - L_RA)`, fixed-point uniqueness
for the generic ladder then gives

```text
Γ_Q = (I - L_RA)⁻¹ Q,
(zᴬ - zᴿ) • (Ḡᴿ Γ_Q Ḡᴬ) = Ḡᴿ Q - Q Ḡᴬ.
```

For `Q = I`, the factor `zᴬ − zᴿ` matches `−Δz` in
[Janiš, Eq. (26a)](https://arxiv.org/pdf/cond-mat/0010044#page=10), with `z₁ = zᴿ`
and `z₂ = zᴬ`. The insertion here uses the SCBA ladder, not the exact averaged
two-particle function. This is not a full electromagnetic Ward–Takahashi identity.

`FiniteSCBASolution.tendsto_norm_charge_insertion_atTop_of_green_jump` applies when
`zᴬ − zᴿ → 0` along a supplied family with invertible ladder shifts. If
`‖Ḡᴿ Q − Q Ḡᴬ‖` eventually has a strictly positive lower bound, the insertion norm
diverges. The jump need not have a finite limit. At equal energy and width with
`Q = I`, the norm is `‖Ḡᴿ − Ḡᴬ‖ / (2η)`.

The homogeneous result does not establish a solution family with this lower bound,
a density of states, a finite-momentum diffusion pole, or a conductivity limit; compare
[Janiš, Eqs. (6)–(8)](https://arxiv.org/pdf/0901.3057#page=3).

## Open work

- R047: dissipative SCBA beyond contraction and physical dressed-ladder convergence beyond
  the proved norm criteria; microscopic continuum-disorder matching and exact-vs-dressed
  covariance control.
- R048: derive a limiting family and momentum/frequency-dependent conserving vertex, with a
  diffusion pole and diffusion coefficient under explicit hypotheses.
- Crossed diagrams, weak localization, skew scattering, and side-jump decompositions.

The conductivity identification (R031), kinetic shell comparison (R052), and thermodynamic/DC/
zero-broadening limits (R032) are tracked in the [transport roadmap](transport.md#open-targets),
not duplicated as independent impurity targets.
