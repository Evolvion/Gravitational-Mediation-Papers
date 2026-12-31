#!/usr/bin/env python3
"""Second certificate for Paper II, C=1. Requires NumPy only for proposals.

This calculation keeps both halves of the integral. It uses a different
integration rule, Gaussian and phase recurrences, and a dual inequality
instead of eigenvalue counts. It imports no data from moment_grid.py.
"""
from fractions import Fraction as F
import numpy as np
from threshold import Q, eneg, root, PI0, PI1, down, up, ceildiv, phase

H = F(989, 100)
U = F(739943, 5000000)
U2 = F(2959773, 20000000)
RHO = F(3, 1250)
N = 32768
S = 10**13


def kernels(u):
    # Real Gaussian on the nonnegative Simpson nodes j/(2N).
    # All endpoints are integers in units 1/Q.
    p, q = down(root(H/PI1)[0]), up(root(H/PI0)[1])
    v, w = eneg(H*u)
    step = H/(4*N*N)
    l, r = eneg(step)
    a, b = eneg(2*step)
    c, s = phase(H/N)
    x, y = Q, 0
    values = []
    for _ in range(4*N+1):
        assert 0 <= p <= q <= 2*Q and q-p < 10**10
        assert abs(x) <= 2*Q and abs(y) <= 2*Q
        values.append((p, (p*v*x)//(Q*Q), -(p*v*y)//(Q*Q)))
        p, q = p*l//Q, ceildiv(q*r, Q)
        l, r = l*a//Q, ceildiv(r*b, Q)
        x, y = (x*c-y*s)//Q, (x*s+y*c)//Q
    # Complex power error <= 2*(4+2)*(4N+1)/Q by Horner error.
    # Including V and Gaussian widths gives < 10^-13 per component.
    assert 12*(4*N+1) < 10**8 and w-v < 10**6
    return [tuple(x+4*y+z for x, y, z in zip(values[i], values[i+1], values[i+2]))
            for i in range(0, 4*N, 2)]


def positive(A):
    # Lower triangle of a Hermitian integer matrix. Bareiss elimination.
    prev = 1
    for k in range(5):
        t, u = A[k][k]
        assert t > 0 and u == 0
        for i in range(k+1, 5):
            x, y = A[i][k]
            for j in range(k+1, i+1):
                z, w = A[j][k]
                r, s = A[i][j]
                l, m = t*r-x*z-y*w, t*s-y*z+x*w
                assert l % prev == m % prev == 0
                A[i][j] = l//prev, m//prev
        prev = t


def propose(u):
    # None of these floating point operations is a proof step.
    j = np.arange(4)
    t = ((np.arange(N)+.5)/N)[:, None]+j-2
    g = np.eye(5)+float(RHO)*(np.eye(5, k=2)+np.eye(5, k=-2))
    L = np.linalg.cholesky(g)
    f = np.exp(-float(H)*t**2)
    A = np.zeros((N, 5, 5), complex)
    A[:, j, j] += f
    A[:, j+1, j+1] -= f
    A[:, j, j+1] = f*np.exp(-float(H*u)-2j*float(H)*t)
    A[:, j+1, j] = A[:, j, j+1].conj()
    e, W = np.linalg.eigh(L.T@A@L)
    return L@(W*np.sign(e[:, None, :]))@W.conj().transpose(0, 2, 1)@L.T


def check(u):
    gram = int(S*RHO)
    assert gram == S*RHO
    g = kernels(u)
    prop = propose(u)
    total = 0
    for i, B in enumerate(prop):
        x = np.rint(B.real*(S-1000)).astype(np.int64).tolist()
        y = np.rint(B.imag*(S-1000)).astype(np.int64).tolist()
        for sign in (-1, 1):
            positive([[(sign*x[l][k]+(S if k == l else gram if l-k == 2 else 0),
                        sign*y[l][k]) for k in range(l+1)] for l in range(5)])
        for k in range(4):
            j = i+(k-2)*N
            f, r, s = g[max(j, -j-1)]
            if j < 0:
                s = -s
            total += f*(x[k][k]-x[k+1][k+1])+2*(r*x[k+1][k]-s*y[k+1][k])
    # |B_ij|<=1 from -G <= B <= G with diagonal G=1.
    # Each edge tests two diagonals and one complex entry twice.
    # |g^(4)|<=2*(45^4+120*45^2+1200)<9e6 on [-2,2].
    quadrature = F(24*9000000, 2880*N**4)
    roundoff = F(24, 10**13)
    assert 3*eneg(4*H)[1]*10**16 < Q
    assert (F(22, 7)**2*3*(30+9*27+27**2)/(32*10**12)) < F(1, 10**9)
    loss = quadrature+roundoff+F(1, 10**16)+F(1, 10**9)
    margin = F(total, 6*S*Q*N)-2-loss
    print(f'Dual test at u = {u},', 2*N, 'positive definite pencils, composite Simpson rule')
    print('Lower bound on 10^12 times the finite score excess:', margin*10**12//1)
    return margin


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Run without -O')
    assert check(U) > F(58, 10**9)
    assert check(U2) > F(7, 10**9)
