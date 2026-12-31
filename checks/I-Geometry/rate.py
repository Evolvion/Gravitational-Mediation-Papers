#!/usr/bin/env python3
"""Numerical diagnostics for rate.tex, with G_N = hbar = slab width = 1.

A planar spot delta/(2*pi*(delta**2+|r|**2)**1.5) has Fourier transform
exp(-delta*|k|). Thus the two-spot kernel is 1/hypot(2*delta+d, |x-y|).
These smooth positive spots have tails. Compact truncations approach all
finite Gram matrices by dominated convergence. The analytic sharpness proof
uses compact spots directly and does not rely on these diagnostics.
"""
from math import hypot, log, sqrt

import numpy as np


def integral(c, m, n):
    """Compare the formula with the negative trace of the frequency matrices."""
    a = hypot(1, c)
    b = log(a/c)
    x, w = np.polynomial.legendre.leggauss(48)
    x = (1+x)*b/2
    w *= b/2
    scalar = np.sqrt((c*(m*m-n*n))**2 + (2*a*m*n*np.exp(-x))**2)
    result = w @ (scalar - c*(m*m+n*n)) / 2
    # Integrate the matrix formula on both sides of the cutoff.
    def spectrum(t):
        k = (-c+1j)*m*n*np.exp(-t)
        return np.linalg.eigvalsh([[c*m*m, k], [k.conjugate(), c*n*n]])
    traces = np.maximum(0, -np.array([spectrum(t) for t in x])).sum(axis=1)
    np.testing.assert_allclose(w @ traces, result, rtol=2e-12)
    assert spectrum(b*1.001)[0] > 0
    if m == n:
        np.testing.assert_allclose(result, m*m*(a-c-c*b), rtol=2e-12)
    return result


def center(matrix):
    """Compression away from a uniform superposition on both sides."""
    return matrix - matrix.mean(0) - matrix.mean(1)[:, None] + matrix.mean()


def negative_trace(matrix):
    return np.maximum(0, -np.linalg.eigvalsh(matrix)).sum()


def direct(c, m, n):
    """Nine branches per site. Compare the full kernel derivative with its block."""
    axis = 10*np.arange(3)
    r = (axis[:, None] + 1j*axis).ravel()
    count = len(r)
    distance = abs(r[:, None] - r)
    local = 1/np.hypot(distance, 6)
    cross = m*n/np.hypot(distance, 7)
    aa, bb = m*m*local, n*n*local
    block = np.block([[c*center(aa), (-c+1j)*center(cross)],
                      [(-c-1j)*center(cross.T), c*center(bb)]]) / count
    slope = negative_trace(block)
    # Differentiate the original channel in the basis (i,j ; k,l).
    i, j, k, ell = np.ogrid[:count, :count, :count, :count]
    loss = (aa[i, i]+aa[k, k]-2*aa[i, k] + bb[j, j]+bb[ell, ell]-2*bb[j, ell]
            + 2*(cross[i, j]-cross[i, ell]-cross[k, j]+cross[k, ell]))
    derivative = (-c*loss/2 + 1j*(cross[i, j]-cross[k, ell])) / count**2
    pt = derivative.transpose(0, 3, 2, 1).reshape(count**2, count**2)
    full = center(pt)
    np.testing.assert_allclose(full, full.T.conj(), atol=1e-14)
    np.testing.assert_allclose(slope, negative_trace(full), atol=1e-13)
    # More than one eigenvalue contributes to the initial negativity.
    assert -np.linalg.eigvalsh(full)[0] < slope < integral(c, m, n)
    print(f"  C={c:g}, masses {m:g}, {n:g}: derivative {slope:.10f}")


def grid(side, pitch=1, delta=.25):
    """Finite Fourier test for equal masses at C=1, without a periodic force.

    On a side by side grid use the nonconstant discrete Fourier modes as
    test vectors. Each displacement has multiplicity (side-|i|)(side-|j|).
    Fold the weighted differences modulo side before the FFT. Only the test
    vectors are periodic. The two physical Gram matrices use true distances.
    """
    x = np.arange(side) / side
    folded = np.zeros((side, side))
    for i in (x, 1-x):
        for j in (x, 1-x):
            r = side*pitch*np.hypot(i[:, None], j)
            kernel = sqrt(2)/np.hypot(2*delta+1, r) - 1/np.hypot(2*delta, r)
            folded += (1-i)[:, None] * (1-j) * kernel
    test = np.fft.fft2(folded) / side**2
    assert np.abs(test.imag).max() < 1e-12
    return np.maximum(test.real.ravel()[1:], 0).sum()


def main():
    if not __debug__:
        raise SystemExit("Run without -O")
    bound = integral(1, 1, 1)
    np.testing.assert_allclose(bound, .06763997209312245, atol=1e-14, rtol=0)
    print(f"Slab rate coefficient at equal masses, C=1: {bound:.12f}")
    direct(1, 1, 1)
    direct(1.25, 1.5, .7)
    witnesses = [grid(side) for side in (64, 128, 256)]
    assert 0 < witnesses[0] < witnesses[1] < witnesses[2] < bound
    assert witnesses[-1] > .8*bound
    print("  Fourier tests on 64, 128, 256 centres per edge:",
          ", ".join(f"{r:.8f}" for r in witnesses))


if __name__ == "__main__":
    main()
