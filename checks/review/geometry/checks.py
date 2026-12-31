"""Numerical stress tests for Paper I, using only the Python standard library.

These deterministic examples complement the proofs. They are NOT interval
certificates. Run separately from certificates.py, with assertions enabled.
"""
from cmath import exp as cexp
from itertools import product
from math import (cos, exp, expm1, factorial, fsum, hypot,
                  log, log2, pi, sin, sinh, sqrt)

if not __debug__:
    raise RuntimeError("Enable assertions.")


def add(*matrices):
    return [[sum(entries) for entries in zip(*rows)] for rows in zip(*matrices)]


def scale(c, matrix):
    return [[c*x for x in row] for row in matrix]


def dag(matrix):
    return [[x.conjugate() for x in row] for row in zip(*matrix)]


def mul(a, b):
    cols = list(zip(*b))
    return [[sum(x*y for x, y in zip(row, col)) for col in cols] for row in a]


def kron(a, b):
    return [[x*y for x in row for y in line] for row in a for line in b]


def matvec(a, v):
    return [sum(x*y for x, y in zip(row, v)) for row in a]


def outer(v, w):
    return [[x*y.conjugate() for y in w] for x in v]


def pt(matrix, db):
    return [[matrix[i-i%db+j%db][j-j%db+i%db] for j in range(len(matrix))]
            for i in range(len(matrix))]


def err(a, b):
    return max(abs(x-y) for r, s in zip(a, b) for x, y in zip(r, s))


def real_spectrum(a):
    """Cyclic two-sided Jacobi rotations on a real symmetric matrix."""
    a = [row[:] for row in a]
    n = len(a)
    for _ in range(60):
        largest = 0.
        for i in range(n):
            for j in range(i):
                w = a[i][j]
                largest = max(largest, abs(w))
                if abs(w) < 1e-16:
                    continue
                tau = (a[j][j]-a[i][i])/(2*w)
                t = (1 if tau >= 0 else -1)/(abs(tau)+hypot(1, tau))
                c = 1/hypot(1, t)
                s = t*c
                for m in range(n):
                    if m != i and m != j:
                        x, y = a[i][m], a[j][m]
                        a[i][m] = a[m][i] = c*x-s*y
                        a[j][m] = a[m][j] = s*x+c*y
                a[i][i] -= t*w
                a[j][j] += t*w
                a[i][j] = a[j][i] = 0.
        if largest < 1e-14:
            return sorted((a[i][i] for i in range(n)), reverse=True)
    raise ArithmeticError("Jacobi iteration did not converge")


def spectrum(a):
    assert err(a, dag(a)) < 1e-11
    re = [[z.real for z in row] for row in a]
    im = [[z.imag for z in row] for row in a]
    values = real_spectrum([x+y for x, y in zip(re+im, scale(-1, im)+re)])
    assert max(abs(x-y) for x, y in zip(values[::2], values[1::2])) < 1e-11
    return values[::2]


I = [[1, 0], [0, 1]]
X = [[0, 1], [1, 0]]
Y = [[0, -1j], [1j, 0]]
Z = [[1, 0], [0, -1]]
A, B = (X, Y), (Y, Z)


def generator(rho, a, b, c, h):
    """P=Q=I, C=-c sigma_z, H=h sigma_x. Use direct commutators."""
    def bracket(u, v):
        return add(mul(u, v), scale(-1, mul(v, u)))
    terms = [scale(-.5, bracket(f, bracket(f, rho))) for f in (*a, *b)]
    for i in (0, 1):
        terms.append(scale(c*(-1)**i, bracket(a[i], bracket(b[i], rho))))
        terms.append(scale(1j*h, bracket(mul(a[i], b[1-i]), rho)))
    return add(*terms)


def choi_test():
    # Order is Alice-system, Alice-reference, Bob-system, Bob-reference.
    ia = kron(I, I)
    a = [kron(kron(f, I), ia) for f in A]
    b = [kron(ia, kron(f, I)) for f in B]
    omega = [0.5 if i in (0, 3, 12, 15) else 0 for i in range(16)]
    rho = outer(omega, omega)
    v = [matvec(f, omega) for f in a+[list(zip(*g)) for g in b]]
    for h in (.35, .4, .65):
        drho = pt(generator(rho, a, b, .6, h), 4)
        matrix = mul(mul(dag(list(zip(*v))), drho), list(zip(*v)))
        values = spectrum(matrix)
        expected = sorted([1-.6-h, 1+.6+h, 1-.6+h, 1+.6-h], reverse=True)
        assert max(abs(x-y) for x, y in zip(values, expected)) < 1e-12
        assert abs(matrix[0][3]-1j*h) < 1e-12 and abs(matrix[0][2]-.6) < 1e-12
        print(f"  Imaginary Bob operator, h={h:.2f}, least compressed slope {values[-1]:.6g}")


def finite_locc_test():
    c, h = .6, .35
    z = add(scale(c, Z), scale(1j*h, X))
    d1, d2 = sqrt(1-(c+h)**2), sqrt(1-(c-h)**2)
    root = add(scale((d1+d2)/2, I), scale((d1-d2)/2, Y))
    assert err(mul(root, root), add(I, scale(-1, mul(z, dag(z))))) < 1e-14
    records = []
    for r in product((-1, 1), repeat=8):
        x, y, w, v = r[:2], r[2:4], r[4:6], r[6:]
        a = [1j*(t+u+j)/sqrt(2) for t, u, j in zip(x, matvec(z, y), matvec(root, w))]
        b = [-1j*(t+u+j)/sqrt(2) for t, u, j in zip(y, matvec(z, x), matvec(root, v))]
        records.append((a, b))
    size = len(records)
    # Here each local real vector is in a pair of anticommuting Pauli axes.
    variance = [sum(sum(t.real**2 for t in pair[i]) for pair in records)/size for i in (0, 1)]

    def local(record, observables, variance, step):
        r = add(*(scale(t.real, op) for t, op in zip(record, observables)))
        s = add(*(scale(t.imag, op) for t, op in zip(record, observables)))
        norm = sqrt(sum(t.imag**2 for t in record))
        u = add(scale(cos(sqrt(step)*norm), I), scale(1j*sin(sqrt(step)*norm)/norm, s))
        return scale(1/sqrt(1+step*variance), mul(u, add(I, scale(sqrt(step), r))))

    initial = [1, .5j, -1+1j, -.3j]
    initial = [t/sqrt(sum(abs(z)**2 for z in initial)) for t in initial]
    rho = outer(initial, initial)
    expected = generator(rho, [kron(t, I) for t in A], [kron(I, t) for t in B], c, h)
    for dt in (1e-3, 1e-4, 1e-5):
        outs = []
        completeness = []
        for a, b in records:
            k = kron(local(a, A, variance[0], dt), local(b, B, variance[1], dt))
            completeness.append(mul(dag(k), k))
            v = matvec(k, initial)
            outs.append(outer(v, v))
        assert err(scale(1/size, add(*completeness)), kron(I, I)) < 1e-13
        derivative = scale(1/dt, add(scale(1/size, add(*outs)), scale(-1, rho)))
        e = err(derivative, expected)
        assert e < 12*dt
        print(f"  Finite LOCC generator error {e:.3g} at step {dt:g}")


def legendre(l, m, x):
    f = 1.
    for j in range(m):
        f *= -(2*j+1)*sqrt(1-x*x)
    prev = 0.
    for j in range(m, l):
        prev, f = f, ((2*j+1)*x*f - (j+m)*prev)/(j-m+1)
    return f


def quadrature(n):
    for i in range(n):
        t = cos(pi*(i+.75)/(n+.5))
        for _ in range(9):
            deriv = n*(legendre(n-1, 0, t)-t*legendre(n, 0, t))/(1-t*t)
            t -= legendre(n, 0, t)/deriv
        yield t, 2/((1-t*t)*deriv*deriv)


def block(i, j, m, s):
    return factorial(i+j)*s**(-i-j-1)/sqrt(
        factorial(i-m)*factorial(i+m)*factorial(j-m)*factorial(j+m))


def angular_test():
    # Direct Coulomb integral on the two facing spheres, reducing the common
    # azimuth by rotational symmetry. The remaining azimuth is periodic.
    s = 3.1
    max_error = 0.
    nodes = list(quadrature(22))
    for i, j, m in [(0, 0, 0), (1, 2, 0), (2, 3, 1), (2, 2, 2), (3, 4, 3)]:
        def density(l, t):
            return ((2*l+1)/2 * sqrt(factorial(l-m)/factorial(l+m)) * legendre(l,m,t))
        angles = [(cos(2*pi*q/72), cos(2*pi*m*q/72)) for q in range(72)]
        total = 0.
        for x, w in nodes:
            for y, v in nodes:
                a = (s-x-y)**2 + 2-x*x-y*y
                b = 2*sqrt((1-x*x)*(1-y*y))
                az = fsum(c/sqrt(a-b*t) for t,c in angles)/len(angles)
                total += density(i, x)*density(j, y)*w*v*az
        max_error = max(max_error, abs(total-block(i,j,m,s)))
    assert max_error < 2e-12
    print(f"  Direct Coulomb quadrature max error {max_error:.3g}")
    s = 2.8
    u = (s-sqrt(s*s-4))/2
    for m in range(5):
        vals = real_spectrum([[block(i,j,m,s) for i in range(m,m+29)]
                             for j in range(m,m+29)])
        for n in range(3):
            assert abs(vals[n]-u**(2*m+2*n+1)) < 1e-10
    print("  First three eigenvalues in sectors m=0 through m=4 agree.")


def grid_test():
    for k, C, n in [(.6, 1, 4), (.8, 1, 4), (.96, 1.25, 5)]:
        h = sqrt(2*pi/(n*k))
        v = [sqrt(2/(n+1))*sin(pi*(j+1)/(n+1)) for j in range(n)]
        xy = list(product(range(n), repeat=2))
        def output(i,j,r,q):
            x, y = (i-r)*h, (j-q)*h
            return v[i]*v[j]*v[r]*v[q]*cexp(1j*k*h*h*(i*j-r*q)-C*(x*x+y*y+2*k*x*y)/2)
        rho = [[output(i,j,r,q) for r,q in xy] for i,j in xy]
        t = pt(rho,n)
        alpha = k/(C*sqrt(1-k*k))
        witness = sum(t[i*n+j][r*n+q]*cexp(-2j*pi*(i*q-j*r)/n)/n
                      for i,j in xy for r,q in xy)
        norm = sum(abs(x) for x in spectrum(t))
        lower = alpha*max(0, 1-n*k*(1-cos(pi/(n+1)))/(pi*C*(1-k*k)))
        assert lower-1e-12 <= witness.real <= norm+1e-12 <= max(1,alpha)+2e-12
        print(f"  k={k:g}, C={C:g}, n={n}: witness {witness.real:.6f}, "
              f"trace norm {norm:.6f}, cost {max(1,alpha):.6f}")
    # Larger finite lower bound using direct shift autocorrelation, no eigensolver.
    n, k = 64, .8
    v = [sqrt(2/(n+1))*sin(pi*(j+1)/(n+1)) for j in range(n)]
    corr = [sum(v[j]*v[j+r] for j in range(n-r)) for r in range(n)]
    test = fsum(corr[abs(i)]*corr[abs(j)]*exp(-pi*(i*i+j*j-2*k*i*j)/(n*k))
                for i in range(1-n,n) for j in range(1-n,n))/n
    bound = (k/sqrt(1-k*k))*(1-n*k*(1-cos(pi/(n+1)))/(pi*(1-k*k)))
    assert 1.26 < bound < test < 4/3
    print(f"  n=64 lower bound {bound:.8f}, direct witness {test:.8f}")


def contact_test():
    target = fsum(1/n**3 for n in range(1, 100000))/(128*log(2))
    for eta in (.01, .001, .0001):
        gap = 4*sinh(eta/2)**2
        total = 0.
        n = 1
        while 2*n*eta < log(2):
            total -= .5*n*log2(expm1(2*n*eta))
            n += 2
        ceiling = gap*total
        floor = ceiling + 2*gap*log2(expm1(2*eta))  # p=2 loses at most four modes
        print(f"  eta={eta:g}: scaled p=2 enclosure (floating) [{floor:.10f}, {ceiling:.10f}]")
    assert floor < target < ceiling < target + 1e-8
    print(f"  Contact coefficient {target:.10f}")


if __name__ == "__main__":
    choi_test()
    finite_locc_test()
    angular_test()
    grid_test()
    contact_test()
