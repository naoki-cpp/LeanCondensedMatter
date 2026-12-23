#!/usr/bin/env python3
"""Exact certificates for the centered 2 x 3 Rashba reference (SymPy).

Run with --exact for the Gaussian-rational certificate in the centered
energy coordinate t = 2E - 8. The default still uses i -> 10 in F_101,
in the original coordinate t = 2E. Neither mode uses a numerical eigenbasis.
"""
import argparse
from itertools import product

from sympy import GF, I, QQ_I, Matrix, Poly, Rational, Symbol, eye, zeros
from sympy.polys.matrices import DomainMatrix


def benchmark_matrices(unit, half):
    """M = 2H, D = Y sigma_z/2, B = i[H,X], in the chosen coefficient field."""
    sites = list(product(range(2), range(3)))
    n = 2*len(sites)
    m, x, d = zeros(n), zeros(n), zeros(n)
    for u, (ux, uy) in enumerate(sites):
        for a in range(2):
            spin = 1 if a == 0 else -1
            m[2*u+a, 2*u+a] = 8 + spin
            x[2*u+a, 2*u+a] = ux - half
            d[2*u+a, 2*u+a] = (uy - 1) * spin * half
        for v, (vx, vy) in enumerate(sites):
            dx, dy = ux-vx, uy-vy
            if (dx, dy) in ((1, 0), (0, 1)):
                block = Matrix([[-2, unit*dy-dx], [unit*dy+dx, -2]])
                # Conjugate before reducing i to an element of F_101.
                reverse = Matrix([[-2, -unit*dy+dx], [-unit*dy-dx, -2]])
                m[2*u:2*u+2, 2*v:2*v+2] = block
                m[2*v:2*v+2, 2*u:2*u+2] = reverse
    return m, d, unit*half*(m*x-x*m)


def polynomials(domain, m, d, b, shift):
    """Compute f and the common-denominator response numerator modulo f.

    At a simple eigenvalue lambda, C(lambda)/f'(lambda) is the projector and
    C(lambda +/- s)/f(lambda +/- s) the two shifted resolvents, C(t)=adj(t-M).
    The scalar response equals 2/(V f'(lambda)) times the two contractions
    tr(C(lambda) D C(lambda+s) B)/f(lambda+s) and
    tr(C(lambda) B C(lambda-s) D)/f(lambda-s), added in that order.
    """
    n = m.rows
    m, d, b, one = (DomainMatrix.from_Matrix(a).convert_to(domain)
                    for a in (m, d, b, eye(n)))
    t = Symbol("t")
    f = Poly.from_list(m.charpoly(), t, domain=domain)
    coeff = [one]
    for c in f.rep.to_list()[1:-1]:
        coeff.append(m*coeff[-1] + one*c)
    # W[k,j] = tr(C_k D C_j B); cyclicity gives tr(C_k B C_j D) = W[j,k].
    left = [(c*d).to_list() for c in coeff]
    right = [(c*b).to_list() for c in coeff]
    w = [[sum((a[i][j]*b_[j][i] for i, j in product(range(n), repeat=2)), domain.zero)
          for b_ in right] for a in left]
    x = Poly(t, t, domain=domain)
    plus, minus = x + shift, x - shift
    xp, pp, mp = ([p**i for i in reversed(range(n))] for p in (x, plus, minus))
    rp = rm = f.zero
    for k, j in product(range(n), repeat=2):
        rp += (xp[k]*pp[j] % f).mul_ground(w[k][j])
        rm += (xp[k]*mp[j] % f).mul_ground(w[j][k])
    fp, fm = f.compose(plus), f.compose(minus)
    return f, fp*fm, (rp*fm + rm*fp) % f


def certificate(exact=False):
    if exact:
        m, d, b = benchmark_matrices(I, Rational(1, 2))
        assert all(a == a.adjoint() for a in (m, d, b))
        f, den, num = polynomials(QQ_I, m-8*eye(m.rows), d, b, (7+2*I)/5)
        t = f.gens[0]
        factors = [Poly(p, t, domain=QQ_I) for p in (
            t**2-2, t**4-32*t**2+208, t**6-42*t**4+144*t**2-32)]
        assert f == factors[0]*factors[1]*factors[2]
        for h in factors:
            # Actual Bezout equalities over Q(i), not just a numerical gcd.
            a, b_, g = h.gcdex(num % h)
            assert g.is_one and a*h + b_*(num % h) == g
        print("centered charpoly factors (t = 2E - 8):", *(h.as_expr() for h in factors))
    else:
        p = 101
        unit = 10
        assert unit**2 % p == p-1
        m, d, b = benchmark_matrices(unit, pow(2, -1, p))
        f, den, num = polynomials(GF(p), m, d, b, (7+2*unit)*pow(5, -1, p) % p)
        print("f mod 101:", f.as_expr())
        print("response numerator mod 101:", num.as_expr())
    assert f.gcd(f.diff()).is_one and f.gcd(den).is_one and f.gcd(num).is_one
    print("All three gcds equal 1; exact matrix spectrum simple and response nonzero.")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--exact", action="store_true", help="use Q(i) instead of F_101")
    certificate(parser.parse_args().exact)
