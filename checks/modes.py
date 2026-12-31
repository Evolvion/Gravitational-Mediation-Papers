"""Numerical cross-check of the multimode theorem in Part I. Requires NumPy.

Independent branches of the test construct the dilation, integrate a pair
of complex Gaussian Kraus operators, and directly implement the derivative
on two local Bell pairs, including noncommuting Pauli directions.
"""
import numpy as np
from itertools import product

rng = np.random.default_rng(2026122901)
I = np.eye(2)
P = [np.array([[0, 1], [1, 0]]), np.array([[0, -1j], [1j, 0]]), np.diag([1, -1])]


def close(x, y, tol=4e-10):
    deviation = np.max(abs(np.asarray(x)-np.asarray(y)))
    if deviation > tol:
        raise ArithmeticError(deviation)
    return deviation


def psqrt(matrix):
    e, v = np.linalg.eigh(matrix)
    if e[0] < -1e-12:
        raise ArithmeticError(e)
    return (v * np.sqrt(np.maximum(e, 0))) @ v.conj().T


def dilation():
    err = 0.
    sample = 0
    for m, n, scale in product(range(1, 5), range(1, 5), [0., .2, .99, 1.]):
        for _ in range(3):
            Z = rng.normal(size=(m, n)) + 1j*rng.normal(size=(m, n))
            Z *= scale / np.linalg.norm(Z, 2)
            # Use a common SVD evaluation of both roots at the unit boundary.
            L, s, R = np.linalg.svd(Z, full_matrices=False)
            d = 1 - np.sqrt(np.maximum(0, 1-s**2))
            U = np.block([[Z, np.eye(m)-(L*d)@L.conj().T],
                          [np.eye(n)-(R.conj().T*d)@R, -Z.conj().T]])
            err = max(err, close(U.conj().T @ U, np.eye(m+n)),
                      close(U[:m, n:], psqrt(np.eye(m)-Z@Z.conj().T), 6e-8))
            V = U.T @ U
            _, O2 = np.linalg.eigh(V.real + .469*V.imag)
            phases = np.sqrt(np.diag(O2.T @ V @ O2))
            O1 = (U @ O2) * phases.conj()
            err = max(err, close(O1.imag, 0), close(O1.real.T@O1.real, np.eye(m+n)),
                      close((O1.real[:m]*phases)@O2[:n].T, Z))
            sample += 1
    print(f'{sample} real-frame unitary dilations, max error incl. boundary square roots {err:.2e}')


def scalar_kraus():
    nodes, weights = np.polynomial.hermite.hermgauss(24)
    g, k = np.meshgrid(nodes*np.sqrt(2), nodes*np.sqrt(2))
    weights = np.outer(weights, weights) / np.pi
    maximum = 0.
    for phi in [0., np.pi, np.pi/2, -np.pi/2, *rng.uniform(-np.pi, np.pi, size=48)]:
        u = np.exp(1j*phi)
        mom = -u.real*u
        a = np.exp(.5j*np.angle(mom)) * (
            np.sqrt((1+abs(mom))/2)*g + 1j*np.sqrt((1-abs(mom))/2)*k)
        b = u * a.conj()
        def mean(v):
            return np.sum(weights*v)
        close([mean(a*a), mean(a*b), mean(a*b.conj()), mean(a.real*b.real)],
              [mom, u, -u.real, 0])
        t = rng.uniform(.002, .3)
        def kraus(x, v):
            return np.exp(np.sqrt(t)*v*x - .5*t*(1+mean(v*v))*x*x)
        for _ in range(6):
            x, y, xp, yp = rng.uniform(-1.5, 1.5, size=4)
            ket = kraus(x, a)*kraus(y, b)
            bra = kraus(xp, a)*kraus(yp, b)
            theory = np.exp(t*(-.5*((x-xp)**2+(y-yp)**2) +
                                u.real*(x-xp)*(y-yp) + 1j*u.imag*(x*y-xp*yp)))
            maximum = max(maximum, close(mean(abs(ket)**2), 1.), close(mean(ket*bra.conj()), theory))
    print(f'312 integrated Gaussian Kraus multipliers, max error {maximum:.2e}')


def channel():
    pair = np.array([1., 0, 0, 1])/np.sqrt(2)
    product_pair = np.kron(pair, pair)
    rho = np.outer(product_pair, product_pair)
    zero = np.eye(16)-rho
    def transpose_b(mat):
        return mat.reshape(4, 4, 4, 4).transpose(0, 3, 2, 1).reshape(16, 16)
    systems = [np.kron(np.kron(a, I), np.eye(4)) for a in P]
    systems.extend(np.kron(np.eye(4), np.kron(b, I)) for b in P)
    V = np.array([(J if j<3 else J.T) @ product_pair for j, J in enumerate(systems)]).T
    close(V.conj().T@V, np.eye(6))
    error = 0.
    neg, pos = 0, 0
    for idx in range(64):
        if idx % 2:
            # Positive partial-transpose generator, with a singular local block among the examples.
            Z = rng.normal(size=(3, 3)) + 1j*rng.normal(size=(3, 3))
            Z /= 1.1*np.linalg.norm(Z, 2)
            A = rng.normal(size=(3, 3))
            if idx % 4 == 1:
                A[1] = A[0]
            B = rng.normal(size=(3, 3))
            C = -A @ Z.real @ B.T
            H = A @ Z.imag @ B.T
            G = np.block([[A@A.T, C], [C.T, B@B.T]])
        else:
            L = rng.normal(size=(6, 6))
            G, H = L@L.T, rng.normal(size=(3, 3))*4
            C = G[:3, 3:]
        M = np.block([[G[:3, :3], -C+1j*H], [-C.T-1j*H.T, G[3:, 3:]]])
        def comm(x, r):
            return x@r - r@x
        deriv = -sum(.5*G[i, j]*comm(x, comm(y, rho)) for i, x in enumerate(systems)
                     for j, y in enumerate(systems))
        deriv += 1j*sum(H[i, j]*comm(x@y, rho) for i, x in enumerate(systems[:3])
                        for j, y in enumerate(systems[3:]))
        compressed = zero @ transpose_b(deriv) @ zero
        error = max(error, close(compressed, V @ M @ V.conj().T))
        if np.linalg.eigvalsh(compressed)[0] < -1e-10:
            neg += 1
        else:
            pos += 1
    if not (neg and pos >= 32):
        raise ArithmeticError((neg, pos))
    print(f'64 Choi derivatives ({pos} PSD, {neg} NPT directions), max error {error:.2e}')


if __name__ == '__main__':
    dilation()
    scalar_kraus()
    channel()
