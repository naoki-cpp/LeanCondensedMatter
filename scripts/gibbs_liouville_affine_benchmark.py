#!/usr/bin/env python3
"""Optional SymPy/mpmath benchmark of a three-level affine Gibbs response.

Exact center derivatives use scalar divided differences in a known basis.
The independent finite differences evaluate the matrix exponential and solve
the full shifted commutator at nonzero coupling; they do not use the derivative
formula or a varying energy eigenbasis. This script does not check Lean code.
"""

from itertools import product

import mpmath as mp
from sympy import I, Matrix, Rational, diag, eye, im, log, re, simplify, trace

LEVELS = (0, 0, 1)
PAIRS = tuple(product(range(3), repeat=2))
BETA = log(2)
COMPLEX_ENERGY = I


def comm(a, b):
    return a * b - b * a


def fixture():
    k = diag(*LEVELS)
    w = Matrix([[1, 1, 1], [1, 0, 0], [1, 0, 0]])
    a = Matrix([[0, I, 0], [-I, 0, 1], [0, 1, 0]])
    b = Matrix([[0, 1, 1], [1, 0, -I], [1, I, 0]])
    contact = Matrix([[1, 0, 1], [0, 0, 0], [1, 0, 0]])
    assert all(m.H == m for m in (k, w, a, b, contact))
    assert not comm(k, w).is_zero_matrix and w[0, 1] != 0
    return k, w, a, b, contact


def center_inverse(y):
    return Matrix(3, 3, lambda i, j: simplify(y[i, j] / (COMPLEX_ENERGY - LEVELS[i] + LEVELS[j])))


def exact(w, a, b, contact):
    p = diag(1, 1, Rational(1, 2))
    total = trace(p)
    dp = Matrix(3, 3, lambda i, j: w[i, j] * (
        -BETA * p[i, i] if LEVELS[i] == LEVELS[j]
        else (p[i, i] - p[j, j]) / (LEVELS[i] - LEVELS[j])))
    x = center_inverse(b)
    dx = center_inverse(comm(w, x))
    dynamic = comm(x, a)
    d = trace(p * dynamic) / total
    c = trace(p * contact) / total
    # Compare against the independently ordered Lehmann sum, including equal gaps.
    lehmann = sum((p[j, j] - p[i, i]) / total * a[i, j] * b[j, i] /
                  (LEVELS[i] - LEVELS[j] + COMPLEX_ENERGY) for i, j in PAIRS)
    assert simplify(d - lehmann) == 0
    pieces = (
        trace(dp * dynamic) / total,       # Gibbs numerator, commutator
        -d * trace(dp) / total,            # Gibbs denominator, commutator
        trace(p * comm(dx, a)) / total,    # gap-resolvent derivative
        trace(dp * contact) / total,       # Gibbs numerator, same fixed contact
        -c * trace(dp) / total,            # Gibbs denominator, same fixed contact
    )
    slope = simplify(sum(pieces))
    no_equal_gap = Matrix(3, 3, lambda i, j: 0 if LEVELS[i] == LEVELS[j] else dp[i, j])
    for wrong in (-BETA * w * p, no_equal_gap):
        # A commuting-exponential shortcut or a totalized zero equal-gap
        # divided difference both change the response derivative in this fixture.
        wrong_state = wrong / total - p * trace(wrong) / total**2
        assert simplify(trace(wrong_state * (dynamic + contact)) + pieces[2] - slope) != 0
    assert simplify(pieces[1] + pieces[4]) != 0  # cannot drop normalizer derivative
    assert simplify(pieces[3] + pieces[4]) != 0  # fixed operator ≠ fixed expectation
    return simplify(d + c), slope, tuple(map(simplify, pieces))


def numeric_matrix(m):
    return mp.matrix([[mp.mpc(mp.mpf(str(re(x).evalf(mp.mp.dps))),
                              mp.mpf(str(im(x).evalf(mp.mp.dps))))
                       for x in row] for row in m.tolist()])


def full_response(k, a, b, contact):
    # Build the gap shift in matrix units, not via a diagonalization of k.
    shift = mp.matrix(9)
    for j, (r, s) in enumerate(PAIRS):
        unit = mp.matrix(3)
        unit[r, s] = 1
        image = mp.j * unit - comm(k, unit)
        for i, (u, v) in enumerate(PAIRS):
            shift[i, j] = image[u, v]
    coeff = mp.lu_solve(shift, mp.matrix([b[i, j] for i, j in PAIRS]))
    x = mp.matrix([[coeff[3*i + j] for j in range(3)] for i in range(3)])
    weight = mp.expm(-mp.log(2) * k)
    numerator = weight * (comm(x, a) + contact)
    return sum(numerator[i, i] for i in range(3)) / sum(weight[i, i] for i in range(3))


def check():
    k, w, a, b, c = fixture()
    ab, ba = exact(w, a, b, c), exact(w, b, a, c)
    assert ab[:2] == (Rational(1, 5), 2 * BETA / 25)
    assert ba[:2] == (Rational(3, 5), -34 * BETA / 25)
    assert ab[2][2] == ba[2][2] == Rational(1, 5)
    assert simplify(sum(ab[2][3:])) == simplify(sum(ba[2][3:])) == -Rational(2, 5) - 6 * BETA / 25
    for ordered, inputs in ((ab, (a, b)), (ba, (b, a))):
        for shift in (-2, 1, 3):
            assert exact(w + shift * eye(3), *inputs, c)[:2] == ordered[:2]
    worst = 0
    with mp.workdps(65):
        kn, wn, an, bn, cn = map(numeric_matrix, (k, w, a, b, c))
        for (x, y), (value, slope, _) in (((an, bn), ab), ((bn, an), ba)):
            def f(s):
                return full_response(kn + s * wn, x, y, cn)

            assert abs(f(0) - mp.mpf(str(value.evalf(65)))) < mp.mpf("1e-58")
            for direction in (1, mp.j):
                step = mp.mpf("1e-16") * direction
                actual = (f(step) - f(-step)) / (2 * step)
                error = abs(actual - mp.mpf(str(slope.evalf(65))))
                assert error < mp.mpf("1e-28")
                worst = max(worst, error)
    print("Ordered response values and slopes (AB, BA):", ab[:2], ba[:2])
    print("Five derivative pieces per ordered response (AB, BA):", ab[2], ba[2])
    print("Worst independent real/imaginary-direction finite-difference error:", mp.nstr(worst, 5))


if __name__ == "__main__":
    check()
