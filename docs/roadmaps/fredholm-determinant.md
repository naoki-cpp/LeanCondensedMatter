# Fredholm determinant roadmap

The repository currently has a genuine infinite-dimensional determinant for absolutely summable
diagonal data, but not a general Fredholm determinant on arbitrary trace-class operators.

## Proved diagonal boundary

For

```text
coeff : ι → ℂ
Summable (fun i => ‖coeff i‖),
```

`Math/OperatorAlgebra/Fredholm.lean` defines

```text
Fredholm.diagonalDet coeff = ∏' i, (1 + coeff i).
```

This is the ordinary Fredholm determinant `det(I + A)` for `A = diagonalOp b coeff`, with
one factor per basis vector, including repetitions. See [Bornemann, §3, (3.1)](https://arxiv.org/pdf/0804.2543#page=10)
at `z = 1`. The regularized `det₂(I + A)` instead includes a factor `exp(-coeff i)` per term (p. 11).

The definition uses total `tprod`. Absolute summability gives convergence by Mathlib's
`multipliable_one_add_of_summable`. The module proves reindexing invariance, finite-support and
finite-index reductions, and

```text
Fredholm.diagonalDet coeff = 0 ↔ ∃ i, coeff i = -1.
```

For a diagonal operator, determinant zero therefore produces a nonzero basis vector in the kernel of
`1 + diagonalOp b coeff`.

`Math/OperatorAlgebra/Fredholm.lean` also proves agreement with Mathlib's ordinary
determinant on finite diagonal specializations. `ContinuousLinearMap.det` is not used as an
infinite-dimensional definition.

## Operator-analysis boundary

The existing Hilbert--Schmidt layer provides basis independence, adjoint invariance, bounded
composition, a basis-independent norm-square series on Hilbert--Schmidt operators, and the pairing
`innerHS`. General non-self-adjoint trace-class membership is defined by Hilbert--Schmidt membership
of `sqrt(|T|)`; its canonical real trace norm and basis-independent complex trace are available.
Membership is closed under adjoint and bounded multiplication, and the general operator-norm-weighted
left/right trace-norm bounds and cyclicity of the canonical complex trace are available.
Trace-class completeness/approximation required by Fredholm theory remains open.

The compact self-adjoint spectral formulas use the general trace-class ideal and explicit self-adjointness.

Reindexing invariance of `diagonalDet` does not imply independence from arbitrary unrelated
diagonalizing Hilbert bases. Such a statement needs spectral uniqueness on the relevant operator
class.

## Requirements for a general Fredholm determinant

A determinant on arbitrary trace-class operators requires, at minimum:

1. a general non-self-adjoint trace-class ideal closed under adjoint and bounded multiplication;
2. a trace-class norm with the completeness/approximation results needed by the chosen construction;
3. a convergent determinant construction, such as an exterior-power series, eigenvalue product with
   multiplicity control, or trace-norm completion of finite-rank determinants;
4. structural results such as finite-rank compatibility, continuity, and multiplicativity under
   explicit hypotheses.

Trace-log identities additionally require explicit convergence and complex-logarithm branch
conditions.

## Open work

- characterize invertibility of `1 + diagonalOp b coeff` under exact diagonal hypotheses;
- relate the diagonal determinant to the existing spectral trace on a proved overlap;
- complete trace-class approximation/completeness;
- extend the determinant beyond diagonal or otherwise explicitly controlled spectral data.

The current API must not be broadened by finite-dimensional fallback behavior or by silently treating
compactness, Hilbert--Schmidt membership, or spectral trace class as general trace class.
