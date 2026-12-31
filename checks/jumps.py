"""GPSL sanity checks for Paper I in units G = nu = m_A = m_B = sigma = 1.
Gauss-Hermite integration with shifted likelihoods against the central
Gaussian. Numerical only. Requires NumPy and no external files or data.
"""
from math import erf, pi, sqrt, exp
import numpy as np


def grids(n):
    t, w = np.polynomial.hermite.hermgauss(n)
    t = sqrt(2)*t
    w = w/sqrt(pi)
    x, y, z = np.meshgrid(t, t, t, indexing='ij')
    weights = w[:, None, None] * w[None, :, None] * w[None, None, :]
    return x, y, z, weights


def potential(r):
    # The chosen even orders exclude r = 0 for all centers below.
    return np.fromiter((erf(v/sqrt(2)) for v in r.flat), dtype=float).reshape(r.shape)/r


def coeff(grid):
    x, y, z, w = grid
    r2 = x*x+y*y+z*z
    psi = x*(potential(np.sqrt(r2))-sqrt(2/pi)*np.exp(-.5*r2))/r2
    J = np.sum(w*x*psi)
    d = .125+2*np.sum(w*psi*psi)
    return J, d, d-np.hypot(d, J)


def pt(X):
    return X.reshape(2, 2, 2, 2).transpose(0, 3, 2, 1).reshape(4, 4)


def run(grid, h, ratio):
    x, y, z, w = grid
    gap = ratio * h
    def branch(a, b):
        likelihood = np.exp(x*a+y*b - .5*(a*a+b*b))
        phase = potential(np.sqrt((x-a)**2+(y-b)**2+z*z))
        return likelihood, phase
    branches = [branch(a*h, b*gap/2) for b in (-1, 1) for a in (1, -1)]
    k = np.array([np.sqrt(f+g)*np.exp(1j*(a+b))
                  for f, a in branches[:2] for g, b in branches[2:]]).reshape(4, -1)
    w = w.ravel()
    D = (k*w) @ k.conj().T - 2
    if np.max(abs(np.diag(D))) > 2e-12:
        raise ArithmeticError('normalization error')
    np.fill_diagonal(D, 0)
    proj = np.eye(4) - np.ones((4, 4))/4
    slope = np.linalg.eigvalsh(proj@pt(D)@proj/4)[0]
    P, Q = abs(k[0]*k[3]), abs(k[1]*k[2])
    p, q, H = np.dot(P, w), np.dot(Q, w), np.dot(abs(P-Q), w)
    if H > 2*exp(-gap**2/8)+1e-11 or max(p, q) > 2+1e-11:
        raise ArithmeticError('overlap inequality')
    ratios = []
    for T in [.01, .1, 1., 5., 100.]:
        rho = np.exp(T*D)/4
        if np.linalg.eigvalsh(rho)[0] < -1e-11:
            raise ArithmeticError('density matrix positivity')
        N = -np.minimum(np.linalg.eigvalsh(pt(rho)), 0).sum()
        a = T*abs(p-q)
        mean = exp(-T*(2-max(p, q))) * (-np.expm1(-a)/a if a else 1.)
        cap = T*H*mean/4
        if N > cap+1e-10:
            raise ArithmeticError(('negativity bound', N, cap))
        if cap > 1e-10:
            ratios.append(N/cap)
    return slope/h**2, max(ratios, default=0.)


def jump_chsh():
    """Independent matrix implementation of the limiting two-cell Bell protocol."""
    arms = np.array([[1., 50.], [0., 51.]])
    density = np.array([a+b for a in arms for b in arms])
    amplitudes = np.sqrt(density)
    D = -(np.linalg.norm(amplitudes[:, None, :]-amplitudes[None, :, :], axis=2)**2)/12
    rho = np.exp(D)/4
    Y = np.array([[0, -1j], [1j, 0]])
    U = np.array([[-1., 3.], [3., 1.]])/sqrt(10)
    F = np.array([[12., -9.], [0., 4.]])/16
    A, B = (3*U+2*Y)/sqrt(13), (3*U-2*Y)/sqrt(13)
    O = np.kron(U, A)+np.kron(U, B)+np.kron(Y, A)-np.kron(Y, B)
    K = np.kron(F, F)
    accepted = K @ rho @ K.T
    prob = accepted.trace()
    score = np.trace(accepted @ O).real/prob
    if abs(score-2.10121858553)>1e-10 or abs(prob-.00488902072)>1e-11:
        raise ArithmeticError(('Poissonian gate sequence', prob, score))
    print(f'Limiting two-cell simulation, P={prob:.10f}, CHSH={score:.11f}, '
          f'with failures mapped to +1: {2+prob*(score-2):.10f}')


def main():
    jump_chsh()
    grid = grids(32)
    J, d, rate = coeff(grid)
    if abs(J - 1/(6*sqrt(pi))) > 1e-11 or not (d >= J > 0):
        raise ArithmeticError((J, d))
    if abs(rate - coeff(grids(40))[2]) > 1e-10:
        raise ArithmeticError('quadrature order sensitivity')
    print(f'GPSL small-displacement limit J={J:.11f}, d_0={d:.11f}, slope/h^2={rate:.11f}')
    worst_ratio = 0.
    for s in [2.03, 3.5, 6.]:
        for h in [.35, .1, .01, .001]:
            v, r = run(grid, h, s)
            worst_ratio = max(worst_ratio, r)
        if abs(v-rate)>4e-6 or v>=0:
            raise ArithmeticError((s, v, rate))
        print(f'  bare D/R={s:4g}, h=0.001, slope/h^2={v:.9f}')
    print(f'60 finite-time tail bounds, largest negativity/bound {worst_ratio:.6f}')


if __name__ == '__main__':
    main()
