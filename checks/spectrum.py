"""Independent checks for the many-branch spectrum in Part I.

Only the first function is a rational proof (using certified input
brackets from I-Geometry/verify.py). Remaining checks use NumPy.
"""
from fractions import Fraction as Q
from math import comb, log, pi, sqrt, cos


def rational():
    # The upper and lower inequalities are squared without introducing roots.
    lo, hi = Q('.710327835'), Q('.710327845')
    if not ((1+2*Q('.00458666'))**2*(1-lo*lo) < lo*lo and
            (1+2*Q('.00458669'))**2*(1-hi*hi) > hi*hi):
        raise ArithmeticError('fixed-gap example')
    s = Q('2.035')
    # u+u^-1=s.  u < 89/100 implies u^6<1/2.
    r = Q(89, 100)
    if not (s > r + 1/r and 2*r**6 < 1):
        raise ArithmeticError('angular-mode count')
    k = Q(4, 5)
    n = 64
    bound = Q(4, 3)*(1-Q(n, 2)*k*Q(22, 7)/((1-k*k)*(n+1)**2))
    if (bound-1)/2 <= Q('.13'):
        raise ArithmeticError('sine grid estimate')
    print(f'Fixed-gap example certified, n=64 sine grid gives N > {int((bound-1)*5000000)/10000000:.7f} at k=.8.')


def require_close(x, y, tol=4e-11):
    error = np.max(abs(np.asarray(x)-np.asarray(y)))
    if error > tol:
        raise ArithmeticError(error)
    return error


def spectral():
    err = 0.
    # Direct Galerkin diagonalization without using the composition operator.
    for s in [2.035, 2.1, 2.5, 3.5]:
        u = 2/(s+sqrt(s*s-4))
        for m in range(5):
            n = 200
            ids = range(m, n+m)
            f = np.array([sqrt(comb(2*i, i+m)/comb(2*i, i)) for i in ids])
            A = np.array([[comb(i+j, i)/s**(i+j+1) for i in ids] for j in ids])
            e = np.linalg.eigvalsh(A*np.outer(f, f))[::-1]
            err = max(err, require_close(e[:4], [u**(2*i+1) for i in range(m, m+4)]))
            if s == 2.035 and m == 0:
                require_close(np.linalg.eigvalsh(A[1:, 1:])[-1], .71032784, 5.1e-9)
    print(f'20 angular blocks, first four eigenvalues, largest truncation error {err:.2e}')
    # Riemann sum before deletion of the low harmonics.
    eta = 1e-5
    x = (2*np.arange(18000)+1)*eta
    y = np.maximum(0., -.5*np.log2(np.expm1(2*x)))
    result = eta * (x@y)
    require_close(result, 1.202056903159594/(128*log(2)), 1.2e-10)
    print(f'Near contact: scaled full sum {result:.10f}, zeta(3)/(128 ln 2) = {1.202056903159594/(128*log(2)):.10f}')


def grid(k, C, n, sine):
    h = sqrt(2*pi/(n*k))
    v = np.ones(n)/sqrt(n)
    if sine:
        v = np.sin(pi*(1+np.arange(n))/(n+1))*sqrt(2/(n+1))
    correlations = np.correlate(v, v, 'full')
    m = np.arange(1-n, n)*h
    a, b = m[:, None], m[None, :]
    W = np.exp(-.5*C*(a*a+b*b-2*k*a*b))
    estimate = correlations @ W @ correlations/n
    cap = k/(C*sqrt(1-k*k))
    low = cap*max(0., 1-n*k*(1-cos(pi/(n+1)))/(pi*C*(1-k*k)))
    if (sine and estimate+1e-12 < low) or estimate > max(1., cap)+1e-12:
        raise ArithmeticError((estimate, cap, low))
    if n <= 10:
        x, y = np.meshgrid(h*np.arange(n), h*np.arange(n), indexing='ij')
        x, y = x.ravel(), y.ravel()
        dx, dy = x[:, None]-x, y[:, None]-y
        phase = np.subtract.outer(x*y, x*y)
        psi = np.kron(v, v)
        state = np.outer(psi, psi)*np.exp(-.5*C*(dx*dx+dy*dy+2*k*dx*dy)+1j*k*phase)
        pt = state.reshape(n, n, n, n).transpose(0, 3, 2, 1).reshape(n*n, n*n)
        unitary = np.exp(1j*k*(np.outer(x, y)-np.outer(y, x)))/n
        require_close(unitary @ unitary, np.eye(n*n))
        require_close(np.trace(unitary @ pt), estimate)
        norm = abs(np.linalg.eigvalsh(pt)).sum()
        if norm > max(1, cap)+1e-11 or norm+1e-11 < estimate:
            raise ArithmeticError((norm, estimate, cap))
    return estimate


def many():
    for k in [.55, .8, .97]:
        for C in [1., 1.4]:
            for n in [2, 3, 7, 10, 64, 256]:
                for sine in (True, False):
                    grid(k, C, n, sine)
    print('72 finite Fourier witnesses, including 48 direct partial-transpose matrices.')
    for n in (16, 64, 256):
        val = grid(.8, 1., n, True)
        print(f'  n={n}, k=.8, sine grid N >= {(val-1)/2:.8f}, supremum 1/6')


if __name__ == '__main__':
    import sys
    rational()
    if '--rational' not in sys.argv:
        import numpy as np
        spectral()
        many()
