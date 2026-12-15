# Fredholm determinant roadmap

## Proved diagonal boundary

[`Fredholm.diagonalDet`](../../LeanCondensedMatter/Math/OperatorAlgebra/Fredholm.lean)
is the total product `∏' i, (1 + coeff i)` for `coeff : ι → ℂ`. Reindexing
by an equivalence needs no summability. If the coefficients vanish off a finite
set, the product reduces to that set. On a finite Hilbert basis it agrees with `ContinuousLinearMap.det` of
`I + diagonalOp b coeff`.

With `Summable (fun i => ‖coeff i‖)`, Mathlib's
`multipliable_one_add_of_summable` gives convergence. Only the nonzero support
must be countable. The [diagonal operator](../../LeanCondensedMatter/Math/OperatorTheory/Diagonal.lean)
acts on each basis vector by its coefficient, and

```text
Fredholm.diagonalDet coeff = 0 ↔ ∃ i, coeff i = -1.
```

Such an index gives a nonzero kernel vector of `I + diagonalOp b coeff`.
Each basis vector contributes a factor, including repeated eigenvalues.
This is the ordinary determinant at `z = 1` in
[Bornemann, Eq. (3.1)](https://arxiv.org/pdf/0804.2543#page=10), not the
regularized `det₂`, which includes `exp(−coeff i)` in each factor (p. 11).

## Operator-analysis boundary

The [trace-class ideal](operator-algebra.md#trace-class) supplies a basis-independent
trace, trace-norm estimates and cyclicity (R026). Compactness or Hilbert–Schmidt
membership alone does not suffice for the ordinary determinant. Reindexing a
coefficient family does not establish equality for different diagonalizations
of the same operator.

## Requirements for a general Fredholm determinant

For arbitrary trace-class `A` (R027), choose a construction and prove its
convergence: an eigenvalue product with algebraic multiplicities, an exterior-power
series, or a trace-norm limit of finite-rank determinants. The last route needs
finite-rank density and estimates ensuring independence of the approximating
sequence. Completeness of the trace-class space is a separate target, not a
prerequisite common to all three routes.

Prove basis independence, finite-rank compatibility, trace-norm continuity,
`det(I + A + B + AB) = det(I + A) det(I + B)` for trace-class `A,B`, and
nonvanishing exactly when `I + A` is invertible. For trace-log formulas,
specify the convergence region and logarithm branch. See
[Bornemann, Eqs. (3.1)–(3.5)](https://arxiv.org/pdf/0804.2543#page=10).

## Open work

- For absolutely summable coefficients, prove that absence of a zero factor
  gives a bounded inverse: outside a finite set `|1 + coeff i| ≥ 1/2`.
  Nonzero entries alone do not suffice for a general bounded diagonal
  operator, as the entries `1/(n+1)` on ℓ² illustrate.
- Compare different diagonalizing bases via eigenvalue multiplicities and
  connect the product to the spectral trace under explicit convergence hypotheses.
- Extend the determinant beyond diagonal data using the selected construction.
