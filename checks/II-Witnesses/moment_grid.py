#!/usr/bin/env python3
"""Paper II. Lower certificate at C=1 with a nonzero second moment.

Standard library only. Integer characteristic polynomials and real-root
counts. The separate test in moment_dual.py uses compressed observables.
Run with Python 3.10+ and assertions enabled.
"""
from fractions import Fraction as F
from math import factorial, isqrt

H = F('9.89')
U = F('.1479886')
U2 = F('.14798865')
RHO = F('.0024')
BINS = 32768
TAGS = 10**6
Q = 10**26
SCALE = 10**15
DEN = RHO.denominator


def arctan(z):
    lo = sum((-1)**j*F(1, (2*j+1)*z**(2*j+1)) for j in range(24))
    return lo, lo + F(1, 49*z**49)


l, r = arctan(5)
s, t = arctan(239)
PI0, PI1 = 16*l - 4*t, 16*r - 4*s


def elementary(x, phase=False):
    """exp(-x) or exp(i x). Absolute complex error < 200000/Q."""
    assert 0 <= x < 40
    y = x.numerator*Q // (64*x.denominator)
    term = Q
    v = [Q, 0, 0, 0]
    for j in range(1, 29):
        term = term*y // (j*Q)
        v[j % 4] += term
    # In integer units, term errors <= (5/8)*previous + 2, hence < 6.
    # The Taylor remainder after degree 28 is < 1 unit.
    a, b, c, d = v
    a, b = (a-c, b-d) if phase else (a-b+c-d, 0)
    for _ in range(6):
        a, b = (a*a-b*b)//Q, 2*a*b//Q
    return a, b


def masses(h, u, n):
    """Bin-mean terms, positive half only. Negative arguments conjugate."""
    V = elementary(h*u)[0]
    pref = isqrt(Q*Q*h.numerator*PI1.denominator//(h.denominator*PI1.numerator))
    assert Q < pref < 2*Q and 0 < V < Q
    assert (pref+2)**2*PI0 > Q*Q*h
    for j in range(2*n):
        t = F(2*j+1, 2*n)
        f = pref*elementary(h*t*t)[0]//Q
        X, Y = 2*h*t, 2*h
        a, b = elementary(X, True)
        # f V exp(-i*Y*t) [1+((X+iY)^2-Y)/(24*n^2)].
        d = 1+(X*X-Y)/(24*n*n)
        r, s = d-Y*Y/(24*n*n), 2*X*Y/(24*n*n)
        assert 0 < d < 2 and 0 < r < 2 and 0 < s < 1
        yield (int(f*d*SCALE/Q), int(f*V*(a*r+b*s)*SCALE/Q**3),
               int(f*V*(a*s-b*r)*SCALE/Q**3))


def product(A, B):
    """Complex integer matrix product."""
    out = []
    cols = list(zip(*B))
    for row in A:
        dst = []
        for col in cols:
            x = y = 0
            for (p, q), (r, s) in zip(row, col):
                x += p*r-q*s
                y += p*s+q*r
            dst.append((x, y))
        out.append(dst)
    return out


def trace(A, B):
    x = y = 0
    for row, col in zip(A, zip(*B)):
        for (p, q), (r, s) in zip(row, col):
            x += p*r-q*s
            y += p*s+q*r
    assert y == 0
    return x


def polynomial(edges):
    # DG is similar to sqrt(G) D sqrt(G). Units: 1/(DEN*SCALE).
    D = [[(0, 0)]*5 for _ in range(5)]
    for j, (f, x, y) in enumerate(edges):
        D[j][j] = (D[j][j][0]+f, 0)
        D[j+1][j+1] = (-f, 0)
        D[j][j+1], D[j+1][j] = (x, y), (x, -y)
    A = []
    for row in D:
        z = [(0, 0)]*2+row+[(0, 0)]*2
        A.append([(p*DEN+(z[k][0]+z[k+4][0])*RHO.numerator,
                   q*DEN+(z[k][1]+z[k+4][1])*RHO.numerator)
                  for k, (p, q) in enumerate(row)])
    B = product(A, A)
    C = product(A, B)
    power = [sum(A[k][k][0] for k in range(5)), trace(A, A),
             trace(A, B), trace(B, B), trace(B, C)]
    # Newton identities for det(xI-A).
    coeff = [1]
    for j in range(1, 6):
        z = -sum(a*b for a, b in zip(reversed(coeff), power))
        assert z % j == 0
        coeff.append(z//j)
    return coeff[1:]


def nuclear_lower(coeff):
    a, b, c, d, e = coeff
    def above(x):
        # Sign changes of P(x+t) count strictly positive roots, since
        # every root is real (Descartes, applied also at negative t).
        sign, count = 1, 0
        for y in (5*x+a, (10*x+4*a)*x+b, ((10*x+6*a)*x+3*b)*x+c,
                  (((5*x+4*a)*x+3*b)*x+2*c)*x+d,
                  ((((x+a)*x+b)*x+c)*x+d)*x+e):
            if y*sign < 0:
                sign = -sign
                count += 1
        return count
    z = a   # 2 sum(positive roots) - trace
    top = 32*DEN*SCALE
    assert above(top) == 0
    for j in range(above(0)):
        lo, hi = 0, top
        while hi-lo > DEN:
            m = (lo+hi)//2
            if above(m) > j:
                lo = m
            else:
                hi = m
        z += 2*lo
    return z


def check(h=H, u=U, n=BINS):
    assert 9 < h < 10 and 0 < u < F(3, 20) and n % 2 == 0
    assert 0 < RHO < F(1, 10)
    assert F(5, 8)**29*Q < factorial(29)
    assert (175+1)*3**6 < 200000
    assert 3 < PI0 < PI1 < F(22, 7)
    g = list(masses(h, u, n))
    def val(j):
        if j >= 0:
            return g[j]
        f, x, y = g[-1-j]
        return f, x, -y
    # xi -> 1-xi reverses the chain, negates it, and flips alternate
    # signs. Both conjugations preserve G. Reflect BEFORE truncation.
    score = 0
    for i in range(n//2):
        score += nuclear_lower(polynomial([val(i+k*n) for k in (-2, -1, 0, 1)]))
    raw = F(2*score, SCALE*DEN*n)
    # Each entry component before scaling has error < 10^-17.
    # 4 edges per bin, each with two diagonals and two complex entries.
    rounding = 24*(F(1, 10**17)+F(1, SCALE))
    kernel = F(2*(2000+29**4), 48*n**4)
    tail = 3*F(elementary(4*h)[0]+200000, Q)
    resolution = PI1**2*3*(3*h+9*27+27**2)/(32*(TAGS+1)**2)
    assert resolution < F(1, 10**9)
    margin = raw-2-rounding-kernel-tail-resolution
    print('C=1, u =', u, 'h =', h, 'second moment =', RHO)
    print(n, 'bins by integer eigenvalue counts,', 7*TAGS, 'paths suffice')
    print('Lower bound on 10^12 times the finite score excess:', margin*10**12//1)
    return margin


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Run without -O')
    assert check() > F(58, 10**9)
    assert U2-U == F(5, 10**8)
    assert check(u=U2) > F(7, 10**9)
