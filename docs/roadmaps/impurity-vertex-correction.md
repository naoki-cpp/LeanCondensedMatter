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

For clean finite-ensemble propagators at independent nonzero signed regulators,
`‖Vω‖ ≤ M` gives `‖L‖ ≤ q = M²/(|γL||γR|)`. When `q < 1`,
`isUnit_one_sub_freeGreenLadder_of_smallPotential` supplies the inverse.
For centered disorder, `Disorder.ConnectedLadderNormBound.norm_connectedTwoGreen_sub_resummedFreeLadder_le`
combines the `n = 1` tail with the cubic first-rung comparison. These results do not justify a
supplied continuum/SCBA ladder or a zero-broadening limit.

## Conservation bridge

`Transport.Disorder.Ward` packages the minimal bounded charge-symmetry data used by the proof:

```text
H₀ Q = Q H₀,
C₂(X) Q = C₂(X Q),
Q C₂(X) = C₂(Q X).
```

For a finite ensemble, pointwise impurity commutation `Vω Q = Q Vω` is proved sufficient to
construct this interface; it is not required as part of the public Ward assumption.

Combining that equivariance with the supplied SCBA inverse relations and the generic
retarded-advanced ladder gives, under `IsUnit (1 - L_RA)`,

```text
Γ_Q = (I - L_RA)⁻¹ Q,
(zᴬ - zᴿ) • (Ḡᴿ Γ_Q Ḡᴬ) = Ḡᴿ Q - Q Ḡᴬ.
```

Thus the Ward theorem uses the generic corrected charge vertex with bare vertex `Q` directly.
The proof reuses generic ladder fixed-point uniqueness; there is no SCBA-specific ladder
resummation API. This bounded identity is weaker than a full electromagnetic
Ward--Takahashi identity; the finite ensemble does not require a finite-dimensional Hilbert space.

`FiniteSCBASolution.tendsto_norm_charge_insertion_atTop_of_green_jump` specializes the identity to
`Q = I`. At a fixed real energy and each positive width `η`, the Ward identity implies

```text
‖Ḡᴿ Γ_I Ḡᴬ‖ = ‖Ḡᴿ − Ḡᴬ‖ / (2η).
```

For a supplied family of SCBA solutions with `η → 0`, ladder invertibility at every width, and
`‖Ḡᴿ − Ḡᴬ‖ → j > 0`, the insertion norm tends to infinity. The positive jump and solution family
are hypotheses, not derived facts. The result is homogeneous and uses imaginary energy separation;
it is not a momentum- or real-frequency-dependent diffusion pole, a density-of-states formula,
a diffusion constant, or a conductivity limit.

## Open work
- connect a corrected vertex to Kubo--Bastin/Středa conductivity with source, contact, and tensor
  normalization assumptions stated explicitly;
- extend dissipative SCBA well-posedness beyond the contraction regime and justify
  dressed-ladder convergence beyond the finite clean-ladder bound;
- crossed diagrams, weak localization, skew scattering, and side-jump decompositions;
- trace-per-unit-volume, thermodynamic, and conductivity DC/zero-broadening limits; derive the
  microscopic hypotheses and momentum/frequency dependence needed for a diffuson.
