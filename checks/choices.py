"""Numerical checks of the local vacuum-response lemma in III.

These sample finite layouts. They are diagnostics, not the proof of the
uniform asymptotic bound. A Fock expansion avoids subtracting two
near-identical density matrices in the small leakage regime.
"""
from math import comb, factorial, sqrt
import numpy as np


def columns(alpha, weights, k, height=42):
    """Control amplitudes by final field number for input |k>."""
    a = np.asarray(alpha)
    v = np.sqrt(weights) * np.exp(-abs(a)**2 / 2)
    result = np.zeros((len(a), height), dtype=complex)
    for h in range(height):
        for j in range(min(k, h) + 1):
            c = comb(k, j) * sqrt(factorial(h) / factorial(k)) / factorial(h - j)
            result[:, h] += c * (-a.conj())**(k-j) * a**(h-j) * v
    assert abs(np.linalg.norm(result)**2 - 1) < 3e-13
    return result


def responses(alpha, weights):
    """One block orthogonal to the first r-1 vacuum moments."""
    n = len(alpha)
    base = columns(alpha, weights, 0)
    # Reciprocal differences are Lagrange weights. For powers below
    # n-1 the scalar product vanishes algebraically, even for near twins.
    diff = alpha[:, None] - alpha[None, :]
    np.fill_diagonal(diff, 1)
    row = 1 / (diff.prod(axis=1) * base[:, 0])
    row /= np.linalg.norm(row)
    assert np.linalg.norm(row @ base[:, :n-1]) < 2e-12
    e = np.linalg.norm(row @ base[:, n-1:])**2
    t = np.linalg.norm(row @ columns(alpha, weights, 1))**2
    return e, t


def arnoldi(alpha, weights):
    """Verify normality across every cut and the monic polynomial identity."""
    n = len(alpha)
    base = columns(alpha, weights, 0)
    Q, _ = np.linalg.qr(base[:, :n])
    T = Q.conj().T @ (alpha[:, None] * Q)
    assert np.linalg.norm(np.tril(T, -2)) < 3e-12
    beta = np.abs(np.diag(T, -1))
    v = base[:, 0]
    for i in range(1, n):
        assert abs(np.linalg.norm(T[:i, i:]) - beta[i-1]) < 4e-12
        val = np.polyval(np.poly(T[:i, :i]), alpha) * v
        assert abs(np.linalg.norm(val) - np.linalg.norm(v)*np.prod(beta[:i])) < 2e-10
        assert np.linalg.norm(Q[:, :i].conj().T @ val) < 2e-10


def growing_register(n, r, angles, outer, epsilon=.01):
    """Smaller rings exercise the same identities as the limiting design."""
    nodes, weights = np.polynomial.laguerre.laggauss(n)
    H = 2*n - 2
    x = r*nodes
    Y = 2*x[-1]
    weights = (1-epsilon)*(1-r)*weights*np.exp(x)
    assert sum(weights) <= 1-epsilon+1e-14
    assert weights @ x <= (1-epsilon)*r/(1-r)+1e-13

    def orbit(j):
        return np.exp(2j*np.pi*np.arange(j)/j)

    a = (np.sqrt(x[:, None]) * orbit(angles)).ravel()
    alpha = np.r_[a, sqrt(Y)*orbit(outer), 0j]
    probs = np.r_[np.repeat(weights/angles, angles), np.full(outer, epsilon/outer),
                  max(0., 1-epsilon-sum(weights))]
    v, u = (columns(alpha, probs, i, 130) for i in [0, 1])
    q = (1-epsilon)*(1-r)*r**np.arange(H+1)
    A = np.zeros((len(alpha), H+1), complex)
    A[:len(a)] = v[:len(a), :H+1] / np.sqrt(q)
    B = np.zeros_like(A)
    B[:len(a)] = u[:len(a), :H+1]
    B[:len(a), 1:] -= (1-r)*np.sqrt(np.arange(1, H+1))*v[:len(a), :H]
    B /= np.sqrt(r*q)
    part = slice(len(a), -1)
    for h in range(H+1):
        for k in range(h-1+angles, outer, angles):
            vk = v[part, k]
            B[part, h] -= vk * (np.vdot(v[:len(a), k], B[:len(a), h]) / np.vdot(vk, vk))
    zmax = np.max(np.sum(abs(B[part])**2, axis=0))
    assert zmax < np.exp(Y)*2.**(2-angles)/epsilon
    B /= np.linalg.norm(B, axis=0)
    W = np.column_stack((A, B))
    assert np.linalg.norm(W.conj().T @ W - np.eye(2*(H+1))) < 5e-11
    leakage = np.linalg.norm(B.conj().T @ v[:, :outer])
    assert leakage < 2e-12
    t = np.linalg.norm(B.conj().T @ u)**2
    c = np.vdot(A.conj().T @ v, B.conj().T @ u)
    return leakage, max(abs(t-r*sum(q)), abs(c-sqrt(r)*sum(q))), sqrt(zmax)


def main():
    rng = np.random.default_rng(20261230)
    high = 0.
    tight = []
    count = 0
    for n in range(3, 10):
        roots = np.exp(2j*np.pi*np.arange(n)/n)
        w = np.full(n, 1/n)
        e, t = responses(1e-3*roots, w)
        ratio = t / (factorial(n-1)*e)**(1/(n-1))
        assert abs(ratio - 1) < 2e-6
        tight.append(ratio)
        for _ in range(24):
            p = rng.dirichlet(np.ones(n))
            points = (.25 + .6*rng.random(n)) * np.exp(2j*np.pi*rng.random(n))
            arnoldi(points, p)
            for layout in (1e-3*points,
                           1e-3*points + .7*(np.arange(n) >= n//2)):
                e, t = responses(layout, p)
                ratio = t / (factorial(n-1)*e)**(1/(n-1))
                high = max(high, ratio)
                count += 1
    assert high < 1.0001
    print(f'{count} asymmetric and grouped layouts. Largest sampled response ratio {high:.8f}.')
    print(f'N=3,...,9 polygons at radius .001, ratios {min(tight):.9f} to {max(tight):.9f}.')
    cases = [(3, .3, 20, 45), (4, .5, 34, 72), (5, .65, 44, 92), (6, .75, 52, 111)]
    for args in cases:
        leakage, error, correction = growing_register(*args)
        assert error < 2e-6 and 0 < correction < .004
        n, r, angles, outer = args
        print(f'{n*angles+outer+1} choices, r={r:g}, low-number overlap {leakage:.2e}, '
              f'response discrepancy {error:.2e}, correction norm {correction:.2e}')


if __name__ == '__main__':
    main()
