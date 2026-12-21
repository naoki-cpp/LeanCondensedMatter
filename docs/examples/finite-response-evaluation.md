# Finite response and conductivity evaluation

The finite-table API is the calculation-facing boundary between proved operator-level linear
response and concrete small-model algebra.

## Generic response workflow

For a finite spectral index `ι`, provide

```text
Eₙ, pₙ, Aₘₙ, Bₘₙ
```

as a `QuantumTheory.LinearResponse.FiniteLehmannTable ι`, provided independently by
`LeanCondensedMatter.QuantumTheory.LinearResponse.Lehmann.FiniteTable`. Evaluate it directly with

```text
finiteLehmannTableResponse ℏ ω η table
```

where `ℏ` is the reduced Planck constant, `ω` is the driving frequency, and `η` is the retained
switching/broadening rate.

This path is appropriate for arbitrary measured/source observables. In particular, a later spin
response can use a spin-current matrix table for `A` and a charge-current matrix table for `B`
without changing the Kubo derivation.

If an operator-level finite pure-point model is already available, import
[`Lehmann.Eigenbasis.Table`](../../LeanCondensedMatter/QuantumTheory/LinearResponse/Lehmann/Eigenbasis/Table.lean)
and construct the scalar table with `finiteLehmannTableOfEigenbasis system data A B`. The theorem `finiteLehmannTableResponse_ofEigenbasis` states that
the scalar evaluation is exactly the existing `eigenbasisLehmannSeries`.

## Electrical conductivity workflow

Electrical conductivity additionally needs an explicit contact/observable-variation expectation and
physical volume. That extra physical adapter is owned by
`LeanCondensedMatter.Transport.FiniteConductivityTable`, not by `Transport.Core`. Provide the
measured/source spectral data plus contact value as a `QuantumTheory.Transport.FiniteConductivityTable
ι` and evaluate it directly with

```text
finiteConductivityTableValue volume ℏ ω η table
```

The scalar table and evaluator are representation-independent. Given an energy eigenbasis and
a response channel, import
[`Transport.FiniteConductivityTable.Eigenbasis`](../../LeanCondensedMatter/Transport/FiniteConductivityTable/Eigenbasis.lean).
`QuantumTheory.Transport.finiteConductivityTableOfEigenbasis system data channel` constructs
the measured/source Lehmann data and observable-variation expectation. At positive switching rate,
`infiniteTimeAdiabaticResponse_conductivity_eq_finiteTable` equates the evaluation with the
normalized channel response, including the supplied contact. This construction uses no
particle-statistics assumption. A fermionic Peierls charge-current channel can use the same
scalar construction and evaluator.

The intended vertical path is therefore

```text
model operators H, A, B (or H, J, C)
  -> proved finite spectral data
  -> FiniteLehmannTable / FiniteConductivityTable
  -> finiteLehmannTableResponse / finiteConductivityTableValue
  -> exact scalar value
```

The two-site dimer validation is the first electrical example: its operator-derived energies,
current matrix elements, and contact expectation feed the finite conductivity table, which evaluates
exactly to `1/5` at `ℏ = 1`, `ω = 0`, `η = 1`, and unit volume, as proved by
[`twoSiteDimerGroundState_conductivity_zero_one`](../../LeanCondensedMatter/SecondQuantization/Fermionic/Validation/TwoSiteDimerLehmann.lean).
The separate gapped benchmark has value `16/145` at the same response parameters,
proved by [`twoSiteGappedBenchmark_conductivity_zero_one`](../../LeanCondensedMatter/SecondQuantization/Fermionic/Validation/GappedTwoSiteDimer.lean).
These values use different Hamiltonians and spectral tables.

## Exact versus numerical layers

The public boundary above remains in theorem-level `ℝ` and `ℂ`. It contains no `Float`, numerical
diagonalizer, tolerance, or uncontrolled approximation. A future numerical/export layer should
consume finite tables downstream and state explicitly how machine values approximate the exact
inputs or outputs. Numerical convenience must not replace the theorem equating the table evaluator
with the operator-level Kubo/Lehmann result.

Likewise, fixed positive `η` and finite physical volume are explicit inputs. This workflow does not
silently take a zero-broadening/DC or thermodynamic limit.

## Affine Gibbs response through a degenerate center

The [finite Liouville representation](../../LeanCondensedMatter/QuantumTheory/LinearResponse/Lehmann/Eigenbasis/Liouville.lean)
evaluates the ordered response with the shifted commutator operator. At `ℏ = η = 1`,
`ω = 0` its complex energy is `z = i`; this is the causal finite response at
positive switching, not continuation from discrete Matsubara values or a DC limit.
For the Lehmann orientation, compare
[Rostami et al., Eqs. (39)–(41)](https://arxiv.org/pdf/2102.04425#page=12)
with the repository's source convention `−F B`.

In the [optional three-level benchmark](../../scripts/gibbs_liouville_affine_benchmark.py),
`K(s) = diag(0,0,1) + s W` with self-adjoint `W` both mixing the equal-energy
doublet and coupling it to the third level; `[K(0),W] ≠ 0`. Use `β = log 2`,
`P(s) = exp(−β K(s))`, `X(s) = (z − ad K(s))⁻¹ B` and
`R_AB(s) = tr(P(s)([X(s),A] + C)) / tr(P(s))`, with the same fixed contact
operator `C` in both ordered channels.

The exact center derivative differentiates `P`, the normalization, and `X`.
The derivative of the exponential uses the divided difference of
`E ↦ exp(−β E)`, with true derivative `−β exp(−β E)` in equal-energy blocks.
Differentiating the inverse equation gives `X' = (z − ad K)⁻¹ [W,X]`.
For the two orders, the exact values and slopes are:

| Order | `R(0)` | `R'(0)` |
| --- | ---: | ---: |
| `A,B` | `1/5` | `2 log(2)/25` |
| `B,A` | `3/5` | `−34 log(2)/25` |

The fixed contact has a coupling-*dependent* normalized expectation with slope
`−2/5 − 6 log(2)/25`. It cancels only in the ordered difference. The
resolvent-derivative contribution happens to be `1/5` in both channels too,
so checking only the difference would also miss a missing resolvent derivative.
Adding a scalar multiple of the identity to `W` leaves the value and slope
unchanged. Dropping the normalizer derivative or zeroing the repeated-energy
divided differences changes the slope.

With optional `sympy` and `mpmath` installed, run
`python scripts/gibbs_liouville_affine_benchmark.py` for exact symbolic arithmetic
and independent high-precision finite differences along the real and imaginary
coupling axes. These use the full matrix exponential and gap solve, not a
differentiable eigenbasis. Only real couplings give Hermitian Hamiltonians here;
the imaginary direction only checks the analytic extension. This checks the
explicit matrices, not the Lean implementation, and does not assert a physical
Peierls realization of the supplied contact.
