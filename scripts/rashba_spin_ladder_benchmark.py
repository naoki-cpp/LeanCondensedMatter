"""Exact finite SCBA spin Ward test; no energy integral or dc limit.

On p_y=+1,-1 let m=1, alpha=1/2, Delta=0. Equiprobable impurity
potentials ±P exchange the two momentum points without acting on spin.
The forward-scattering weight is zero, and the backscattering weight is one.
"""
from sympy import I, Matrix, Rational, diag, eye, kronecker_product, zeros

half = Rational(1, 2)
sx = Matrix([[0, 1], [1, 0]])
sy = Matrix([[0, -I], [I, 0]])
sz = diag(1, -1)
ident = eye(4)


def test_spin_ward():
    h = half * ident + half * diag(sx, -sx)
    impurity = kronecker_product(sx, eye(2))
    spin = kronecker_product(eye(2), half * sy)
    current = diag(half * sz, -half * sz)
    assert impurity * spin == spin * impurity
    assert h*spin - spin*h == I*current
    zr, za = half + I*half, half - I*half
    gr = -I*half*ident - half*diag(sx, -sx)
    ga = gr.H
    def second(x):
        return impurity * x * impurity

    assert (zr*ident - h - second(gr))*gr == ident
    assert ga*(za*ident - h - second(ga)) == ident
    assert gr.H * gr == half * ident  # RA rung contraction <= 1/2

    bare = (za-zr)*spin + I*current
    dressed = spin*ga.inv() - gr.inv()*spin
    jump = gr*spin - spin*ga
    assert gr*dressed*ga == jump and jump != zeros(4)
    assert dressed - second(gr*dressed*ga) == bare
    assert dressed - second(gr*dressed*ga) != (za-zr)*spin  # dropping torque fails
    assert dressed - second(gr*dressed*ga) != I*current  # dropping the regulator fails
    # Swapping which Green function is retarded changes the ordered jump.
    assert jump != ga*spin - spin*gr


if __name__ == '__main__':
    test_spin_ward()
    print("Exact spin Ward, finite inverse pairs and sign/order controls passed.")
