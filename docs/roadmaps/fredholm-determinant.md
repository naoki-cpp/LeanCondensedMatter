# Fredholm determinant roadmap

## Proved diagonal boundary

[`Fredholm.diagonalDet`](../../LeanCondensedMatter/Math/OperatorAlgebra/Fredholm.lean)
requires a proof `hcoeff` of `∑ᵢ |coeff i| < ∞` and returns `∏' i, (1 + coeff i)`.
Reindexing by an equivalence preserves absolute summability. Finite support
gives a finite product. On a finite Hilbert basis it equals
`ContinuousLinearMap.det` of `I + diagonalOp b coeff Summable.of_finite`.

The coefficient support is at most countable,
`multipliable_one_add_of_summable` gives convergence, and the product
vanishes exactly when some `coeff i = −1`. The corresponding basis vector
then lies in the kernel of `I + diagonalOp b coeff (b.summable_diagonalTerm coeff hcoeff)` by the
[diagonal action](../../LeanCondensedMatter/Math/OperatorTheory/Diagonal.lean).
The product counts multiplicities. It is the ordinary determinant at `z = 1`,
not `det₂` with its extra factors `exp(−coeff i)`
([Bornemann, Eq. (3.1) and p. 11](https://arxiv.org/pdf/0804.2543#page=10)).

## Operator-analysis boundary

The [trace-class ideal](operator-algebra.md#trace-class) supplies a basis-independent
trace, trace-norm estimates and cyclicity (R026). Hilbert–Schmidt membership
does not suffice for the ordinary product: `coeff n = 1/n`, `n ≥ 1`, gives
partial products `N + 1`.

## Requirements for a general Fredholm determinant

For trace-class `A`, construct `D(z) = det(I + zA)` by an eigenvalue product
with algebraic multiplicities, an exterior-power series or a trace-norm limit
of finite-rank determinants. For the last route, take each ordinary determinant
on a finite-dimensional subspace containing the range of the finite-rank
approximation to `A`.
Prove independence of both subspace and approximating sequence. This route
needs finite-rank density; trace-class completeness is a separate target.

Prove basis independence, finite-rank compatibility, trace-norm continuity,
`det(I + A + B + AB) = det(I + A) det(I + B)` for trace-class `A,B`, and
nonvanishing of `D(1)` exactly when `I + A` is invertible. For `|z| ‖A‖ < 1`,
prove the local trace-log identity
`log D(z) = ∑ₙ≥₁ (−1)ⁿ⁺¹ zⁿ Tr(Aⁿ)/n` on the analytic branch with
`log D(0) = 0`. Only the determinant, not this logarithm, should extend
through zeros. See [Bornemann, Eqs. (3.1)–(3.5)](https://arxiv.org/pdf/0804.2543#page=10).

For the [analytic source functional](linked-cluster-theorem.md#analytic-source-functional),
a finite source polynomial needs no infinite determinant. To identify an actual
source response with `det(I+A)`, construct its kernel, prove trace-ideal membership
and prove that the determinant coefficients equal the response coefficients.
Trace-norm convergence of the finite kernels is additionally needed **if** the
finite-rank approximation route is used. See the [source audit](../references.md#analytic-foundations-and-roadmap-boundaries).

## Open work

- For summable `|aᵢ|` with `1 + aᵢ ≠ 0`, prove that `I + diagonalOp b a`
  has inverse `I + diagonalOp b c` with `cᵢ = −aᵢ/(1 + aᵢ)`. Outside a finite set,
  `|1 + aᵢ| ≥ 1/2`, so `|cᵢ| ≤ 2|aᵢ|`. Apply the diagonal action to this
  summable **correction**, not the reciprocals, which approach one on an
  infinite basis. For a general diagonal operator, nonzero entries alone
  do not ensure a bounded inverse (e.g. `1/n`, `n ≥ 1`, on ℓ²).
- Compare diagonalizing bases via eigenvalue multiplicities, not just
  reindexing, and relate the product to the spectral trace.
