#!/usr/bin/env python3
"""Certify the orientation gaps in rotations.tex, for every axis.

NumPy proposes vectors only. All acceptance tests use Python integers or
Fractions. The tail of the resolvent and interpolation between angles are
included. No files are read or written. Run with Python 3.10+ and NumPy.
"""
from fractions import Fraction as F
from functools import lru_cache
from math import comb, factorial, isqrt

import numpy as np


def require(condition, detail):
    if not condition:
        raise ArithmeticError(detail)


def zonals(c, p, degree, scale):
    """Integer part of scale * Z_lm(c), toward zero, ordered by m then l.

    For l<p a fixed axial vector is always forbidden. For l>=p use the
    Legendre derivative recurrence with (2*den)^(l-m) absorbed into it.
    """
    num, den = c.numerator, c.denominator
    fac = [factorial(i) for i in range(2 * degree + 1)]
    step = (2 * den)**2
    rows = []
    for m in range(degree + 1):
        previous, value = 0, fac[2*m] // (2**m * fac[m])
        top = scale**2 * (1 + (m > 0)) * (den**2 - num**2)**m
        bottom = den**(2*m)
        row = []
        for ell in range(m, degree + 1):
            if ell > m:
                a = 2*num*(2*ell-1)*value - (ell+m-1)*step*previous
                require(a % (ell-m) == 0, "Legendre recurrence")
                previous, value = value, a // (ell-m)
                bottom *= step
            entry = isqrt(value**2 * top * fac[ell-m] // (bottom * fac[ell+m]))
            if ell < p:
                row.append(scale if m == 0 else 0)
            else:
                row.append(entry if value >= 0 else -entry)
        rows.append(row)
    return rows


def lower(p, s, cosine, mixed=False):
    """Produce a finite trial, then charge for rounding and exact projection."""
    degree, scale = 65, 10**12
    size = degree + 1
    z = zonals(cosine, p, degree, scale)
    # Store only real cosine sectors. Entries outside m<=i,j and p<=i,j
    # are zero. Each integer truncation costs at most 1/scale per entry.
    blocks = np.zeros((size, size, size), dtype=np.int64)
    num = [(scale * s.denominator**(h+1))**2 for h in range(2*size)]
    den = [s.numerator**(2*h+2) for h in range(2*size)]
    for m in range(size):
        for i in range(max(p, m), size):
            for j in range(max(p, m), i+1):
                h = i+j
                t = isqrt(num[h] * comb(h, i-m) * comb(h, i+m) // den[h])
                blocks[m, i, j] = blocks[m, j, i] = t

    # Numerical search only. Start in the axial sector.
    b = blocks / scale
    w = np.zeros((size, size))
    for m, row in enumerate(z):
        w[m, m:] = np.array(row) / scale
    v = np.zeros_like(w)
    v[0, p:] = 1
    for _ in range(80):
        v = np.einsum("mij,mj->mi", b, v)
        if mixed:
            v = np.einsum("mij,mj->mi", b, v)
        v -= w * (w * v).sum(axis=0)
        v /= np.linalg.norm(v)

    # Convert to Python integers before any certificate products.
    trial = np.rint(v * scale).astype(np.int64).tolist()
    norm = residual = energy = 0
    for i in range(size):
        require(all(trial[m][i] == 0 for m in range(size)
                    if i < max(m, p)), "invalid trial support")
        residual += sum(z[m][i-m] * trial[m][i] for m in range(i+1))**2
    for row, matrix in zip(trial, blocks.tolist()):
        norm += sum(x*x for x in row)
        image = [sum(a*y for a, y in zip(line, row)) for line in matrix]
        energy += sum(x*y for x, y in zip(image if mixed else row, image))
    require(99*scale**2 < 100*norm < 101*scale**2, "trial normalization")
    require(residual * 10**18 < scale**4, "large forbidden component")
    quotient = F(energy, scale**(1+int(mixed)) * norm)
    # ||forbidden|| / ||trial|| < 1.02e-9, ||block error|| <= 66e-12.
    proven = quotient - F(3, 10**9)
    if mixed:
        require(proven > F(1, 2), "squared Rayleigh test")
    else:
        require(quotient > F("0.70710681") and 2*proven**2 > 1, "Rayleigh test")
    print(f"  lower s={float(s):.6f}, cos(theta)={cosine}, "
          f"trial quotient {float(quotient):.11f}")


def spectral_rows(u, lam, gamma, degree, level, sign):
    """Weighted first levels of the exact Möbius basis, restricted to l<=degree.

    A row in sector m and level n is sqrt(|d_n|) times the unit eigenvector,
    truncated toward zero on a 10^(-14) grid. For the minus sector all weights are negative.
    """
    a, b = u.numerator, u.denominator
    result = []
    for m in range(level+1):
        sector = []
        for n in range(m, level+1):
            d = 1 / (lam - sign*u**(2*n+1)) - gamma
            require(0 < abs(d) < 20 and (d < 0) == (sign == -1 or n == 0), "resolvent weight")
            weight = abs(d) * comb(n+m, 2*m) * (1-u*u)**(2*m+1)
            row = []
            for ell in range(m, degree+1):
                power = n+ell-2*m
                value = sum((-1)**j * comb(n-m, j) * comb(n+ell-j, ell-m-j)
                            * a**(power-2*j) * b**(2*j)
                            for j in range(min(n, ell)-m+1))
                top = (SCALE * value)**2 * weight.numerator
                bottom = b**(2*power) * comb(ell+m, 2*m) * weight.denominator
                t = isqrt(top // bottom)
                row.append(t if value >= 0 else -t)
            sector.append(row)
        result.append(sector)
    return result


SCALE = 10**14


def upper(p, u, endpoint, mixed=False):
    """Test the inverse on forbidden vectors, with both signs for the mixed case."""
    degree, level = 48, 25
    lam = F("0.70710678")
    s = u + 1/u
    require(s < endpoint and u**3 < lam < u and 2*lam**2 < 1, "upper endpoint")
    # High coefficients are shared. Each sign gets its own low degrees,
    # including nonaxial cosines, in the orthogonal sum/difference basis.
    high = degree+1-p
    dimension = high
    parts = []
    for sign in ((1, -1) if mixed else (1,)):
        gamma = 1/(lam-u**(2*level+3)) if sign == 1 else 1/lam
        gamma_up = F(gamma.numerator*SCALE // gamma.denominator + 1, SCALE)
        rows = spectral_rows(u, lam, gamma, degree, level, sign)
        sectors = []
        start = dimension
        for m, sector in enumerate(rows):
            low = max(0, p-m)
            indices = list(range(dimension, dimension+low)) + list(range(max(0, m-p), high))
            dimension += low
            # Floating point approximations are only used in propose().
            v = np.array(sector, dtype=float) / SCALE
            block = v.T @ v
            if sign == -1:
                block = -block
            elif m == 0:
                block -= 2*np.outer(v[0], v[0])
            sectors.append((m, low, indices, block, sector))
        parts.append((sign, gamma_up, slice(start, dimension), sectors))

    # Per sign there are 351 rows. Their norms are < 5 and the input
    # vector has unit norm after scaling. Errors are at most 7/SCALE.
    allowance = F(1, 10**6)
    require(351*10*6*F(7, SCALE) < allowance, "truncation allowance")

    @lru_cache(maxsize=32)
    def at(r):
        return zonals((1-r*r)/(1+r*r), p, degree, SCALE)

    def propose(r):
        h = np.zeros((dimension, dimension))
        for _, gamma, aux, sectors in parts:
            diagonal = list(range(high))+list(range(aux.start, aux.stop))
            h[diagonal, diagonal] += float(gamma)
            for m, low, indices, block, _ in sectors:
                w = np.array([SCALE]*low + at(r)[m][low:], dtype=float) / SCALE
                h[np.ix_(indices, indices)] += block * np.outer(w, w)
        vector = np.linalg.eigh(h)[1][:, 0]
        return [round(float(t) * 10**9) for t in vector]

    def correction(r, coeff):
        total = 0
        for sign, _, _, sectors in parts:
            for m, low, indices, _, sector in sectors:
                z = [SCALE]*low + at(r)[m][low:]
                f = [x*coeff[j] for x, j in zip(z, indices)]
                for n, row in enumerate(sector, start=m):
                    h = sum(x*y for x, y in zip(row, f))
                    total += -h*h if sign == -1 or n == 0 else h*h
        return F(total, SCALE**4)

    def certify(left, right, depth=0):
        mid = (left + right) / 2
        coeff = propose(mid)
        active = coeff[:high]
        main_norm = sum(x*x for x in active)
        first = sum(i**2 * x**2 for i, x in enumerate(active, p))
        second = sum(i**4 * x**2 for i, x in enumerate(active, p))
        norm, base = 0, F(0)
        for _, gamma, aux, _ in parts:
            size = main_norm + sum(x*x for x in coeff[aux])
            curvature = first + isqrt(size * second) + 1
            base += size*(gamma + allowance) + 20*curvature*(right-left)**2
            norm += size
        require(norm > 0, "empty forbidden vector")
        bound = base + max(correction(left, coeff), correction(right, coeff))
        if bound < 0:
            return 1, depth, bound/norm
        require(depth < 16, f"angle certificate failed near {mid}")
        a, b, c = certify(left, mid, depth+1)
        x, y, z = certify(mid, right, depth+1)
        return a+x, max(b, y), max(c, z)

    count, depth, worst = certify(F(0), F(1))
    print(f"  upper s={float(s):.10f}, {count} arcs through depth {depth}, "
          f"largest normalized bound {float(worst):.3g}")


def main():
    for p, left, cosine, u, right, mixed in (
        (1, "2.025834", F(0), F("0.851664"), "2.025836", False),
        (2, "2.020195", F(1, 4), F("0.867615"), "2.020200", False),
        (1, "2.029957", F(0), F("0.841244"), "2.029960", True),
        (2, "2.022340", F(27, 100), F("0.861276"), "2.022344", True),
    ):
        tag = "23" if mixed else "22"
        print(f"Centered orientations {tag}, p={p}")
        lower(p, F(left), cosine, mixed)
        upper(p, u, F(right), mixed)
        print(f"  certified {left} < s_{tag} < {right}")


if __name__ == "__main__":
    main()
