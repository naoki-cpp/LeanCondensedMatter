"""Exact bare transverse spin/charge response of two sampled Rashba momenta.

The model is the block Hamiltonian and conventional current in
Models/RashbaExchange/FiniteMomentumSpinResponse.lean. The exact scalar-table
certificate in TwoMomentumBenchmark.lean is checked here by independent
unitary-matrix and Laplace-transform calculations.
No position, disorder, or DC/volume limit is used.
"""

from sympy import I, Matrix, Rational, diag, eye, simplify, sqrt, zeros

HALF = Rational(1, 2)
SX = Matrix([[0, 1], [1, 0]])
SY = Matrix([[0, -I], [I, 0]])
SZ = diag(1, -1)


def transverse_response(charge=1, occupied=2):
    """ℏ = ℏ_spin = m = α = 1, Δ = 0, transverse (y,z;x), contact = 0."""
    h_blocks, measured, source = [], [], []
    for px, py in [(0, 0), (0, 1)]:
        h_blocks.append(HALF * (px**2 + py**2) * eye(2) + py * SX - px * SY)
        vy = py * eye(2) + SX
        measured.append(HALF * (vy * (HALF * SZ) + (HALF * SZ) * vy))
        source.append(charge * (px * eye(2) - SY))
    h, j, b = map(lambda blocks: diag(*blocks), (h_blocks, measured, source))

    # Resolve the zero-momentum doublet and the two σ_x bands. Occupied
    # column 2 is the unique ground orbital, not a uniform Fock occupation.
    u = diag(eye(2), Matrix([[1, 1], [-1, 1]]) / sqrt(2))
    energies = (0, 0, -HALF, 3 * HALF)
    assert u.H * u == eye(4) and h * u == u * diag(*energies)
    rho = u[:, occupied] * u[:, occupied].H
    assert rho.trace() == 1 and h * rho - rho * h == zeros(4)
    j, b = u.H * j * u, u.H * b * u

    # Ordered numerator (w_n - w_m) J_mn B_nm, z = ℏ(ω + iη).
    # Physical volume is specified as 1; it is not the count of momenta.
    omega, eta, volume = 1, 1, 1
    response = simplify(sum(
        (int(n == occupied) - int(m == occupied)) * j[m, n] * b[n, m]
        / (energies[m] - energies[n] + omega + I * eta)
        for m in range(4) for n in range(4)))
    return response, simplify(response / (volume * (-eta + I * omega)))


def test_transverse_response():
    response, conductivity = transverse_response()
    # Independent time-domain check: i⟨[J_y^z(t),q v_x]⟩ = cos(2t)
    # in the lower σ_x orbital, so the Laplace transform is s/(s² + 4).
    s = 1 - I
    assert simplify(response - s / (s*s + 4)) == 0
    assert response == (3 - I) / 10 and conductivity == -(2 + I) / 10
    assert transverse_response(charge=-1)[0] == -response
    assert transverse_response(occupied=3)[0] == -response
    assert transverse_response(occupied=0)[0] == 0


def test_collinear_grid():
    """Use spectral projectors in the laboratory basis rather than spin-frame columns."""
    m, h, z = 2, 3, 1 + 2 * I
    # Mixed populations, opposite momenta, repeated and zero samples.
    grid = [(-1, 3, 1), (2, 2, 4), (2, 0, 1), (0, 1, 0)]
    for alpha in (-2, 0, 1):
        for q in (-1, 0, 2):
            direct = 0
            poles = 0
            for p, w0, w1 in grid:
                f = [Rational(w0, 12), Rational(w1, 12)]
                vy = Rational(p, m) * eye(2) + alpha * SX
                j = h * (vy * SZ + SZ * vy) / 4
                b = -q * alpha * SY
                for a, sa in enumerate((-1, 1)):
                    for c, sc in enumerate((-1, 1)):
                        pa, pc = (eye(2) + sa * SX) / 2, (eye(2) + sc * SX) / 2
                        direct += ((f[c] - f[a]) * (pa * j * pc * b).trace()
                                   / (z + (sa - sc) * alpha * p))
                r = I * (f[0] - f[1]) * Rational(p, m) * h * q * alpha / 2
                poles += r / (z - 2 * alpha * p) + r / (z + 2 * alpha * p)
            assert simplify(direct - poles) == 0


def test_full_fock_response():
    """Use CAR on all 16 occupations; do not use the fitted two-pole formula."""
    n = 4
    a = [zeros(2**n) for _ in range(n)]
    for mode in range(n):
        for occ in range(2**n):
            if (occ >> mode) & 1:
                a[mode][occ ^ (1 << mode), occ] = (-1)**((occ % (1 << mode)).bit_count())
    for i in range(n):
        for j in range(n):
            assert a[i]*a[j].H + a[j].H*a[i] == int(i == j)*eye(2**n)
    def lift(matrix):
        return sum((matrix[i,j] * a[i].H * a[j] for i in range(n)
                    for j in range(n) if matrix[i,j]), zeros(2**n))
    h = lift(diag(zeros(2), HALF*eye(2) + SX))
    j = lift(diag(zeros(2), HALF*SZ))
    b = lift(diag(-SY, -SY))
    # The physical state in the canonical occupation basis, not a single
    # arbitrary vector selected by a numerical eigensolver at a degeneracy.
    ket = zeros(2**n, 1)
    ket[1 << 2], ket[1 << 3] = (1+I)/2, -(1+I)/2
    rho = (ket * ket.H).applyfunc(simplify)
    assert rho.trace() == 1 and rho*rho == rho
    assert (h*ket + HALF*ket).applyfunc(simplify) == zeros(2**n, 1) and h*rho == rho*h
    # Resolvent of the finite Liouville operator on that pure-state support.
    # The spectral sums are evaluated without diagonalizing the 16-state matrix.
    e = -HALF
    def susceptibility(w, eta):
        z = w + I*eta
        plus = ((z+e)*eye(2**n) - h).inv()
        minus = ((z-e)*eye(2**n) + h).inv()
        return simplify((rho*(b*minus*j - j*plus*b)).trace())
    assert susceptibility(1, 1) == (3-I)/10
    for eta in range(1, 4):
        assert simplify(susceptibility(0, eta)/(-eta) + Rational(1, 4+eta**2)) == 0


if __name__ == "__main__":
    test_full_fock_response()
    test_collinear_grid()
    test_transverse_response()
    print("response and unit-volume conductivity:", transverse_response())
