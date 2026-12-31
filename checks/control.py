"""Independent checks for the two controlled results of Paper II (NumPy).
Test the actual 4 by 4 density-matrix derivative in a nonunitary frame.
These are falsification attempts. The arguments in the paper are analytic.
"""
import numpy as np
from itertools import product
from math import cosh, sinh, pi

rng = np.random.default_rng(2026122902)
I = np.eye(2)
P = np.array([I, [[0, 1], [1, 0]], [[0, -1j], [1j, 0]], np.diag([1, -1])])
PP = np.array([[np.kron(a, b) for b in P] for a in P])
Z = P[3]
ZA, ZB, ZZ = PP[3, 0], PP[0, 3], PP[3, 3]


def unit():
    v = rng.normal(size=3)
    return v / np.linalg.norm(v)


def axis():
    return np.einsum('i,ijk->jk', unit(), P[1:])


def frame(g):
    r, t = rng.uniform(-.85, .85), rng.uniform(-pi, pi)
    boost = cosh(r) * I + sinh(r) * axis()
    F = (np.cos(t) * I + 1j * np.sin(t) * axis()) @ boost
    z = np.sqrt(g) * F @ Z @ np.linalg.inv(F)
    q = np.einsum('ijk,kj->i', P[1:], z) / 2
    return F, q.real, q.imag


def comm(A, B):
    return A @ B - B @ A


def dissipator(rho, a, b, d, omega):
    return (-1j * omega * comm(ZZ, rho) -
            (a * comm(ZA, comm(ZA, rho)) + b * comm(ZB, comm(ZB, rho))
             + 2 * d * comm(ZA, comm(ZB, rho))) / 8)


def error(a, b, tol=4e-10):
    res = np.max(np.abs(a - b))
    if res > tol:
        raise ArithmeticError((a, b, res))
    return res


def derivative():
    worst, minimum = 0., 0.
    bell = np.array([[1, -1, 1], [-1, 1, 1], [1, 1, -1], [-1, -1, -1]])
    for idx in range(1800):
        a, b = 10 ** rng.uniform(-1, .6, size=2)
        h, w = (list(product([-1, 1], repeat=2))[idx % 4] if idx % 6 < 4
                else rng.uniform(-1, 1, size=2))
        d, omega = np.sqrt(a*b) * h, np.sqrt(a*b) * w / 4
        F, x, u = frame(a)
        G, y, v = frame(b)
        K = np.kron(F, G)
        J = np.linalg.inv(K)
        t = rng.dirichlet([.38] * 4) @ bell
        if idx % 5 == 0:
            t = bell[idx % 4] / np.sqrt(3)
        S = t@t
        nf = (np.eye(4) + np.einsum('i,iijk->jk', t, PP[1:, 1:])) / 4
        rho = J @ nf @ J.conj().T
        deriv = K @ dissipator(rho, a, b, d, omega) @ K.conj().T
        r = np.einsum('abij,ji->ab', PP, deriv)
        lhs = t @ np.diag(r[1:, 1:]) - r[0, 0]
        c = np.roll(t, 1)*np.roll(t, -1)
        D = S - t*t
        penalty = D @ (x*x + u*u + y*y + v*v) / 2 - c @ (
            2*h*x*y - w*(x*v + u*y))
        rhs = (S-1)*(u@u+v@v)/2 - penalty
        worst = max(worst, error(lhs, rhs), error(x@u, 0), error(y@v, 0))
        if penalty < -1e-10:
            raise ArithmeticError(('negative penalty', penalty))
        lam = np.median(t*t)
        for di, ci in zip(D, abs(c)):
            for sign in (-1, 1):
                off = lam + sign*ci
                block = [[di + 2*sign*ci, off], [off, di]]
                minimum = min(minimum, np.linalg.eigvalsh(block)[0])
    if minimum < -1e-12:
        raise ArithmeticError(('nonpositive block', minimum))
    print(f'1800 frozen-filter derivatives, max error {worst:.2e}, min block eigenvalue {minimum:.2e}')


def compensation():
    maxerr = 0.
    count = 0
    for _ in range(1000):
        a, b = 10 ** rng.uniform(-2, .8, size=2)
        w, gamma = np.sqrt(a*b)*rng.uniform(-1, 1, size=2)
        eps = max(0, gamma**2 + w*w - a*b)
        ell, vec = np.linalg.eigh([[b, abs(w)], [abs(w), a]])
        ell, (u, v) = ell[1], abs(vec[:, 1])
        q = eps/ell
        M = np.array([[a, -gamma-1j*w], [-gamma+1j*w, b]])
        extra = np.sqrt(q) * np.array([u, -1j*np.sign(w)*v])
        if np.linalg.eigvalsh(M + np.outer(extra, extra.conj()))[0] < -1e-12:
            raise ArithmeticError('failed compensation')
        if 2*q > abs(w)+1e-12:
            raise ArithmeticError('failed action bound')
        # Construct the transformed generator directly by partial transposition.
        z = gamma/ell
        psi = np.sqrt((1 + z*np.diag(ZZ).real)/4)
        rho = np.outer(psi, psi)
        Q = np.eye(4) - rho
        def pt(state):
            return state.reshape(2, 2, 2, 2).transpose(0, 3, 2, 1).reshape(4, 4)
        deriv = pt(dissipator(pt(rho), 4*a, 4*b, 4*gamma, w))
        maxerr = max(maxerr, error(np.linalg.eigvalsh(Q @ deriv @ Q)[0], -q))
        count += eps > 0
    ideal = (1 + 1/np.sqrt(2))/2
    cap = np.exp(pi/8)/2
    if not cap < ideal:
        raise ArithmeticError('action comparison failed')
    print(f'1000 compensations ({count} positive costs), max sharpness error {maxerr:.2e}')
    print(f'Action pi/8, unconditional fidelity ceiling {cap:.9f}, coherent target {ideal:.9f}')


if __name__ == "__main__":
    derivative()
    compensation()
