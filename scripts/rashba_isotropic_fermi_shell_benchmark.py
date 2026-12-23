"""Exact four-angle Rashba ladder checks, separate from any continuum limit."""

from sympy import I, Rational, diag, eye, simplify, solve, symbols, trace, zeros


def check():
    ident = eye(2)
    sx = I * zeros(2)
    sx[0, 1] = sx[1, 0] = 1
    sy = -I * sx
    sy[1, 0] = I
    sz = diag(1, -1)
    angles = ((1, 0), (0, 1), (-1, 0), (0, -1))
    c, v = symbols("c v", real=True)
    a = 1

    def angular(sign, velocity):
        terms = []
        for cosine, sine in angles:
            projector = (ident + sign * (sine * sx - cosine * sy)) / 2
            trial_vertex = velocity * cosine * ident - c * sy
            terms.append(projector * trial_vertex * projector)
        return sum(terms, zeros(2)) / 4

    for sign in (-1, 1):
        assert simplify(angular(sign, v) + (sign * v + c) * sy / 4) == zeros(2)

    r_plus, r_minus = 1, 3  # m=a=1, μ=3/2; common radial velocity is 2.
    upper, lower = angular(1, r_plus), angular(-1, r_minus)
    assert simplify((upper + 3 * lower) / 2 - (2 * a - c) * sy / 2) == zeros(2)
    # Replacing the actual radial weights by equal ones fails: the bare coefficient remains.
    assert simplify((upper + lower).subs(c, a)) == zeros(2)

    # Keep every interband product and finite width instead of using the on-shell rung.
    # The same weighted Green products set the imaginary part of the Born self-energy and
    # the rung coefficient. Any real shift is absorbed into the given effective shell energy.
    # This is a finite quadrature countercheck, not the continuous finite-width Rashba model.
    gamma, mu = Rational(1, 4), Rational(3, 2)
    pole_weight, response = 0, 0
    ladder = zeros(2)
    for r in (r_plus, r_minus):
        weight = Rational(r, 8)  # radial weight r/2 times angular weight 1/4.
        for cosine, sine in angles:
            retarded = ((mu - Rational(r * r, 2) + I * gamma) * ident -
                        r * (sine * sx - cosine * sy)).inv()
            advanced = retarded.H
            trial = r * cosine * ident - c * sy
            spin_current = Rational(r * sine, 2) * sz
            pole_weight += weight * trace(retarded * advanced)
            insert = retarded * trial * advanced
            ladder += weight * insert
            response += weight * trace(spin_current * insert)
    ladder = simplify(2 * ladder / pole_weight)
    fixed = solve(-c + a - ladder[1, 0] / I, c)
    assert fixed == [Rational(97, 9328)]
    assert simplify(response.subs(c, a)) == -Rational(74624, 37505)
    assert simplify(response.subs(c, 0)) == 0
    assert simplify(response.subs(c, fixed[0])) == -Rational(776, 37505)


if __name__ == "__main__":
    check()
    print("Both helicity averages, wrong-weight control and finite-width countercheck passed.")
