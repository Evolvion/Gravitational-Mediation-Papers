"""Exact integer/rational certificates for the geometry review.

Run with ordinary Python 3.10+ and assertions enabled. No third-party
packages, generated inputs or code from the papers. Only the displayed
decimal approximations use float. Read README.md for the bounds.
"""
from fractions import Fraction as Q
from math import factorial, isqrt

if not __debug__:
    raise RuntimeError("Run without -O so the certificate assertions are checked.")


def down(x):
    return x.numerator // x.denominator


def up(x):
    return -down(-x)


def pascal_bounds(s, p, last, steps):
    """Residual certificate, without the scalar resolvent.

    Enclose every entry of B K by an integer lower bound and a common
    error using K_ij = comb(i+j,i) 2^(-i-j-1) (2/s)^(i+j+1).
    """
    s = Q(s)
    B = 10**31
    error = 2*last + 5
    scale = [B]
    for _ in range(2*last + 2):
        scale.append((2*s.denominator * scale[-1]) // s.numerator)
    matrix = []
    for i in range(p, last+2):
        row = []
        choose = 1
        for j in range(last+1):
            if j >= p:
                power = i+j+1
                row.append((choose*scale[power]) >> power)
            choose = choose*(i+j+1)//(j+1)
        matrix.append(row)

    def multiply(vector, rows):
        return [sum(a*b for a, b in zip(row, vector)) for row in rows]

    x = [B] * (last-p+1)
    for _ in range(steps):
        y = multiply(x, matrix[:-1])
        cap = max(y)
        x = [B*a//cap for a in y]
    y = multiply(x, matrix)
    xx = sum(a*a for a in x)
    xy = sum(a*b for a, b in zip(x, y))
    residual = error*sum(x)
    lower = Q(xy, B*xx)
    upper = lower + Q(residual*sum(x), B*xx)
    head = sum((abs(b*xx-a*xy) + residual*xx)**2 for a, b in zip(x, y))
    var = Q(head, B**2*xx**3)
    # First omitted row and the geometric majorant K_(i+1),j <= (2/s) K_i,j.
    var += Q((y[-1]+residual)**2, B**2*xx)/(1-4/s**2)
    # Two independent upper bounds on the second eigenvalue.
    # u < 2/(s + sqrt(s^2-4)) rounded upwards.
    root = isqrt(down((s*s-4)*B**2))
    umax = 2/(s + Q(root, B))
    trace_max = sum(Q(matrix[j][j]+error, B) for j in range(last-p+1))
    trace_max += (4/s**2)**(last+1)/(s*(1-4/s**2))
    second = min(umax**3, trace_max-lower)
    assert 0 < second < lower
    return lower, upper + var/(lower-second)


def direct_certificates():
    print("Direct Pascal residual certificates for the DP crossings")
    for p, left in [(1, "2.035824329861"), (2, "2.025418034295")]:
        right = Q(left) + Q(1, 10**12)
        al, _ = pascal_bounds(left, p, 148, 68)
        _, br = pascal_bounds(right, p, 148, 68)
        assert 2*al**2 > 1 > 2*br**2
        print(f"  p={p} lower margin ~ {float(2*al**2-1):.6g}, "
              f"upper margin ~ {float(1-2*br**2):.6g} (approx. margins)")
    # Independent enclosures of the printed table.
    table = [
        ("2.035", "0.71032784", "0.65679582"),
        ("2.036", "0.70642625", "0.65205653"),
        ("2.040", "0.69145615", "0.63388800"),
        ("2.100", "0.53642584", "0.44896051"),
        ("3.500", "0.05751073", "0.01479582"),
    ]
    half = Q(1, 2*10**8)
    for s, *samples in table:
        for p, value in enumerate(samples, 1):
            a, b = pascal_bounds(s, p, 85 if Q(s)<3 else 32, 54)
            assert Q(value)-half < a <= b < Q(value)+half
    print("  All 10 table entries round correctly.")


def secular(gap, target, p, high, nmax):
    """Bound the *minimum weighted squared error*, not three signed sums.

    For p=1 the constraint variable c is fixed at 0. For p=2 minimize
    sum w_n (1-cn)^2 over real c. The minimum is monotone in each
    weight. For the upper tail evaluate at the finite minimizer, which
    lies in [0,1], and majorize (1-cn)^2 by n^2.
    """
    B = 1 << 220
    s = Q(2)+Q(gap)
    root = isqrt(down((s*s-4)*B**2))
    umin, umax = (s-Q(root+1, B))/2, (s-Q(root, B))/2
    z = Q(target)
    assert umax**3 < z < umin
    U, Z = (up(umax*B), down(z*B)) if high else (down(umin*B), up(z*B))
    assert 0 < U < B and U > Z and U**3 < Z*B**2
    # q/B bounds the power u^(2n) in the chosen direction.
    def div(a, b):
        return (a + (b-1 if high else 0))//b
    q = B
    a = b = c = 0
    for n in range(1, nmax+1):
        q = div(q*U**2, B**2)
        assert Z*B > U*q
        w = div((U-Z)*q*B, Z*B-U*q)
        a += w
        if p == 2:
            b += n*w
            c += n*n*w
    value = Q(a, B) if p == 1 else Q(a*c-b*b, c*B)
    if high:
        q = div(q*U**2, B**2)
        first = Q((U-Z)*q, Z*B-U*q)
        m = nmax+1
        r = Q(U, B)**2
        value += first*(m*m/(1-r) + 2*m*r/(1-r)**2 + r*(1+r)/(1-r)**3)
    return value


def high_overlap():
    print("High overlap thresholds in (D-2R)/R")
    for target, p, lo, hi, nmax in [
        ("0.999",   1, "6.162141631e-7", "6.162141633e-7", 40000),
        ("0.999",   2, "5.741200694e-7", "5.741200697e-7", 40000),
        ("0.99975", 1, "4.11441721e-8",  "4.11441722e-8", 140000),
        ("0.99975", 2, "3.90297680e-8",  "3.90297682e-8", 140000),
    ]:
        left = secular(lo, target, p, False, nmax)
        right = secular(hi, target, p, True, nmax)
        assert left > 1 > right
        print(f"  k={target} p={p} ({lo}, {hi})   R/d ~ {float(1/Q(hi)):.6f}")
    # Non-axial m=1 threshold u^3=k. Compare s^3-3s = k + 1/k.
    k = Q("0.999")
    a, b = Q("2.0000001112223251"), Q("2.0000001112223253")
    assert a**3-3*a < k+1/k < b**3-3*b
    print("  k=.999 |m|=1 gap in (1.112223251e-7, 1.112223253e-7)")


def clock_counterexample():
    """The upper bound needs simultaneous diagonality of surplus noise."""
    a, b = pascal_bounds("2.016", 1, 150, 100)
    assert Q(".8") < a < b < Q(".81")
    # s > 0.885 + 1/0.885 implies u^3 < 0.885^3 < 1/sqrt(2).
    assert Q("2.016") > Q(".885")+1/Q(".885") and 2*Q(".885")**6 < 1
    assert Q(".81")**2 < Q("1.39")**2*(1-Q(".81")**2)
    n, k = 64, Q(".8")
    pi_max = Q(22,7)
    lower_norm = Q(4,3)*(1 - n*k*pi_max/(2*(n+1)**2*(1-k*k)))
    assert lower_norm > Q("1.26")
    # Bounds are detailed in the report. N is finite, deliberately loose.
    N = 10**20
    width2_max = (n-1)**2*2*pi_max/(n*k)
    assert (1+3*k)*width2_max < 1700
    # ln(2) > 2/3 by the positive atanh(1/3) series.
    assert 4**2*32 < 34**2*Q(2,3)**2
    witness_error = Q(n*n*1700*34, isqrt(N))
    assert Q("1.26")**2 - witness_error > Q("1.56")
    print("  Enlarged noncommuting model: trace norm > 1.56 versus commuting cap < 1.39.")


def atan_series_lower(d, terms):
    """Even number of alternating terms gives a rational lower bound."""
    assert terms % 2 == 0
    return sum(Q((-1)**i, (2*i+1)*d**(2*i+1)) for i in range(terms))


def slab_bounds():
    # Machin's identity, including an explicit upper term for atan(1/239).
    pi_lower = Q("3.14159")
    assert 16*atan_series_lower(5, 6)-Q(4,239) > pi_lower
    k = Q("0.999")
    halfphase = pi_lower*Q(81, 2)
    print("Certified duration factors multiplying hbar/(G*m_A*m_B)")
    for n, z, factor, bound, all_c in [
        (1, Q("0.00200134"), Q(1,3), 21212, 20900),
        (3, Q("0.00133405"), Q(3), 160900000000, 158000000000),
    ]:
        # F_n(z) <= 1 - n z/(n+1) + n z^2/[2(n+2)].
        assert 1-n*z/(n+1)+n*z*z/(2*(n+2)) < k
        assert halfphase*factor/(k*z**n) > bound
        assert 40*pi_lower*factor/z**n > all_c
        print(f"  n={n}: > {bound} at C=1, > {all_c} C^{2*n+1} uniformly for C>=1")
    # Gaussian cut at 8 sigma and d0 >= 32 sigma, equal masses.
    # Prove P <= sqrt(2/pi)*(8+1/8)*exp(-32) < 8.3e-14.
    tail = Q("8.3e-14")
    exp32_lower = sum(Q(32**j, factorial(j)) for j in range(90))
    assert 2*Q(65,8)**2 < pi_lower*(tail*exp32_lower)**2
    for n, tau, z, e in [
        (1, 10000, Q(".0021"), Q("3e-12")),
        (3, 40000000000, Q(".001336"), Q("6e-9")),
    ]:
        # The cutoff is d0/4 (>=8 sigma). The residual effective slab is d0/2.
        assert 16*tail**2*tau < 40*pi_lower*e**2
        f = Q(1,6) if n==1 else Q(3,4)
        assert z**n < f*(1-e)**2*halfphase/tau
        assert 1-n*z/(n+1)+n*z*z/(2*(n+2)) < k-4*e
        print(f"  Gaussian d0>=32 sigma, n={n}: dimensionless time > {tau}")


if __name__ == "__main__":
    direct_certificates()
    clock_counterexample()
    high_overlap()
    slab_bounds()
