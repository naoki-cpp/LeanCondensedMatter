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


def test_equal_transfer_weights():
    """A flat two-direction kernel does not zero the single-energy RA bubble.

    The symmetric signs of I and P each have probability 1/4, giving equal
    forward and backward transfer weights and exactly zero mean potential.
    This is not an isotropic continuum Fermi-surface/energy integral.
    """
    x = diag(sx, -sx)
    p = kronecker_product(sx, eye(2))
    h = half*ident + x  # m=alpha=1, p_y=±1
    def second(m):
        return (m + p*m*p)/2
    gr, ga = -I*half*ident - half*x, I*half*ident - half*x
    zr, za = half + I*half, half - I*half
    assert (zr*ident - h - second(gr))*gr == ident
    assert ga*(za*ident - h - second(ga)) == ident
    assert gr.H*gr == half*ident  # norm of the rung <= 1/2
    jy = diag(half*sz, -half*sz)
    bx = -kronecker_product(eye(2), sy)
    # The uniquely dressed x-charge vertex is bare in this finite example.
    assert second(gr*bx*ga) == zeros(4)
    assert (jy*gr*bx*ga).trace() == -1
    spin = kronecker_product(eye(2), half*sy)
    bare_spin = (za-zr)*spin + 2*I*jy
    dressed_spin = spin*ga.inv() - gr.inv()*spin
    assert bare_spin + second(gr*dressed_spin*ga) == dressed_spin


if __name__ == '__main__':
    test_equal_transfer_weights()
    test_spin_ward()
    print("Exact spin Ward, finite inverse pairs and sign/order controls passed.")
