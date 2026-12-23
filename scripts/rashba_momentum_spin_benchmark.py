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


if __name__ == "__main__":
    test_transverse_response()
    print("response and unit-volume conductivity:", transverse_response())
